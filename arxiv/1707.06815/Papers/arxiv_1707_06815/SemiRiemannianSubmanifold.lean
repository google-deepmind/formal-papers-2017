module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyamal Kumar Hui, Rajendra Prasad, Tanumoy
   Pal, "Ricci Solitons on submanifolds of $(LCS)_n$-Manifolds", arXiv:1707.06815v1,
   https://arxiv.org/abs/1707.06815. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.Riemannian.PullbackConnection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Semi-Riemannian Submanifolds, Orthogonal Projections, and Induced Connections

Formalizes semi-Riemannian submanifolds `ι : M → M'` of arbitrary metric signature in Lean with
standard axioms: smooth tangential and normal orthogonal projections, perturbation of pullback
connections by endomorphism-valued one-forms, the induced connection and normal-valued second
fundamental form of an arbitrary ambient connection, and general Gauss decomposition. (The
submanifold Levi-Civita theorem, Gauss and Weingarten equations, mean curvature vector, and
extrinsic submanifold classes live in `Papers.arxiv_1707_06815.GaussWeingarten`.)

## Main declarations

- `Papers.arxiv_1707_06815.SemiRiemannianSubmanifold`: smooth semi-Riemannian submanifold
  predicate bundling smoothness of `ι`, metric pullback compatibility, and `dim M < dim M'`, with
  `smoothMap` and injectivity of the differential `injective_mfderiv`.
- `SemiRiemannianSubmanifold.tangentSubspace`, `normalSubspace`, `tanProj`, `normProj`,
  `pushforward`: tangential and normal subbundles, continuous linear orthogonal projections,
  direct-sum decomposition uniqueness (`eq_of_tangent_add_normal`), and `C^∞` / `MDiffAt`
  regularity.
- `SemiRiemannianSubmanifold.pullback_addOneForm_apply`, `ambientCovDeriv`, `inducedConnection`,
  `secondFundFormOf`, `ambientCovDeriv_eq_inducedConnection_add_secondFundFormOf`: pullback
  perturbation law, induced connection, normal-valued second fundamental form tensor, `C^∞`
  smoothness of `inducedConnection`, and general Gauss decomposition.

## Source correspondence

- `arXiv:1707.06815v1`, Section 2 (lines 276–295): submanifold decomposition, tangential/normal
  projections, and second fundamental form.
- `arXiv:1707.06815v1`, Section 4, Eqs. (4.2) and (4.3) (lines 450–457): Gauss decomposition for
  perturbed connections.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1707_06815

/-! ### 1. Semi-Riemannian Submanifold Carrier -/

section SubmanifoldCarrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-- A **semi-Riemannian submanifold** `ι : M → M'` of strictly smaller dimension whose smooth
nondegenerate metric `gM` is the pullback of the ambient smooth nondegenerate metric `g` along
`ι`. No positivity or signature restriction is imposed on either metric. -/
structure SemiRiemannianSubmanifold
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I') (M := M'))
    (gM : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : M → M') : Prop where
  /-- The immersion map `ι : M → M'` is smooth. -/
  contMDiff_ι : ContMDiff I I' ∞ ι
  /-- The submanifold metric `gM` is the pullback of the ambient metric `g` along `ι`. -/
  metric_pullback : ∀ (x : M) (u v : TangentSpace I x),
    gM x u v = g (ι x) (mfderiv I I' ι x u) (mfderiv I I' ι x v)
  /-- The submanifold has strictly smaller dimension than the ambient manifold. -/
  dim_lt : Module.finrank ℝ E < Module.finrank ℝ E'

/-- Unfolding characterization of `SemiRiemannianSubmanifold`. -/
theorem semiRiemannianSubmanifold_def
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I') (M := M'))
    (gM : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (ι : M → M') :
    SemiRiemannianSubmanifold g gM ι ↔
      ContMDiff I I' ∞ ι ∧
        (∀ (x : M) (u v : TangentSpace I x),
          gM x u v = g (ι x) (mfderiv I I' ι x u) (mfderiv I I' ι x v)) ∧
        Module.finrank ℝ E < Module.finrank ℝ E' :=
  ⟨fun h ↦ ⟨h.contMDiff_ι, h.metric_pullback, h.dim_lt⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

@[grind =]
theorem semiRiemannianSubmanifold_iff
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I') (M := M'))
    (gM : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (ι : M → M') :
    SemiRiemannianSubmanifold g gM ι ↔
      ContMDiff I I' ∞ ι ∧
        (∀ (x : M) (u v : TangentSpace I x),
          gM x u v = g (ι x) (mfderiv I I' ι x u) (mfderiv I I' ι x v)) ∧
        Module.finrank ℝ E < Module.finrank ℝ E' :=
  semiRiemannianSubmanifold_def g gM ι

namespace SemiRiemannianSubmanifold

variable {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I') (M := M')}
  {gM : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
  {ι : M → M'}

/-- The underlying bundled `C^∞` map `M → M'` of a semi-Riemannian submanifold. -/
@[expose] def smoothMap (S : SemiRiemannianSubmanifold g gM ι) : C^∞⟮I, M; I', M'⟯ :=
  ⟨ι, S.contMDiff_ι⟩

theorem smoothMap_def (S : SemiRiemannianSubmanifold g gM ι) :
    S.smoothMap = ⟨ι, S.contMDiff_ι⟩ := rfl
theorem coe_smoothMap (S : SemiRiemannianSubmanifold g gM ι) : (S.smoothMap : M → M') = ι := rfl
@[simp, grind =] theorem smoothMap_apply (S : SemiRiemannianSubmanifold g gM ι) (x : M) :
    S.smoothMap x = ι x := rfl

/-- The immersion `ι` is differentiable everywhere. -/
theorem mdifferentiable (S : SemiRiemannianSubmanifold g gM ι) : MDifferentiable I I' ι :=
  S.contMDiff_ι.mdifferentiable (by simp)

/-- The immersion `ι` is differentiable at every point `x : M`. -/
theorem mdifferentiableAt (S : SemiRiemannianSubmanifold g gM ι) (x : M) :
    MDifferentiableAt I I' ι x := S.mdifferentiable x

/-- Nondegeneracy of the induced metric `gM` forces the differential `mfderiv I I' ι x` to be
injective at every point `x : M` (so `ι` is automatically an immersion). -/
theorem injective_mfderiv (S : SemiRiemannianSubmanifold g gM ι) (x : M) :
    Function.Injective (mfderiv I I' ι x) := by
  intro u₁ u₂ h
  have h0 : mfderiv I I' ι x (u₁ - u₂) = 0 := by rw [map_sub, h, sub_self]
  rw [← sub_eq_zero]
  refine (gM.nondegenerate x).1 (u₁ - u₂) fun v ↦ ?_
  change gM x (u₁ - u₂) v = 0
  rw [S.metric_pullback, h0, map_zero, zero_apply]

/-! ### 2. Tangential and Normal Subspaces and Smooth Orthogonal Projections -/

/-- The **pushed-forward tangent subspace** $d\iota_x(T_x M) \subseteq T_{\iota(x)} \widetilde{M}$
at `x : M`. -/
@[expose] def tangentSubspace (_S : SemiRiemannianSubmanifold g gM ι) (x : M) :
    Submodule ℝ (TangentSpace I' (ι x)) :=
  LinearMap.range (mfderiv I I' ι x).toLinearMap

theorem tangentSubspace_def (S : SemiRiemannianSubmanifold g gM ι) (x : M) :
    S.tangentSubspace x = LinearMap.range (mfderiv I I' ι x).toLinearMap := by rfl
@[simp, grind =] theorem mem_tangentSubspace_iff (S : SemiRiemannianSubmanifold g gM ι) {x : M}
    {w : TangentSpace I' (ι x)} :
    w ∈ S.tangentSubspace x ↔ ∃ u : TangentSpace I x, mfderiv I I' ι x u = w :=
  LinearMap.mem_range
theorem mfderiv_mem_tangentSubspace (S : SemiRiemannianSubmanifold g gM ι) (x : M)
    (u : TangentSpace I x) : mfderiv I I' ι x u ∈ S.tangentSubspace x := ⟨u, rfl⟩

/-- The **normal subspace** $T_x^\perp M \subseteq T_{\iota(x)} \widetilde{M}$ of ambient tangent
vectors `g`-orthogonal to $d\iota_x(T_x M)$. -/
@[expose] def normalSubspace (_S : SemiRiemannianSubmanifold g gM ι) (x : M) :
    Submodule ℝ (TangentSpace I' (ι x)) where
  carrier := { w | ∀ v : TangentSpace I x, g (ι x) (mfderiv I I' ι x v) w = 0 }
  zero_mem' v := by simp
  add_mem' {w₁ w₂} hw₁ hw₂ v := by simp [map_add, hw₁ v, hw₂ v]
  smul_mem' c {w} hw v := by simp [map_smul, hw v]

theorem normalSubspace_def (S : SemiRiemannianSubmanifold g gM ι) (x : M) :
    (S.normalSubspace x : Set (TangentSpace I' (ι x))) =
      { w | ∀ v : TangentSpace I x, g (ι x) (mfderiv I I' ι x v) w = 0 } := by rfl
@[simp, grind =] theorem mem_normalSubspace_iff (S : SemiRiemannianSubmanifold g gM ι) {x : M}
    {w : TangentSpace I' (ι x)} :
    w ∈ S.normalSubspace x ↔ ∀ v : TangentSpace I x, g (ι x) (mfderiv I I' ι x v) w = 0 := Iff.rfl
theorem metric_eq_zero_of_mem_normalSubspace (S : SemiRiemannianSubmanifold g gM ι) {x : M}
    {w : TangentSpace I' (ι x)} (hw : w ∈ S.normalSubspace x) (v : TangentSpace I x) :
    g (ι x) w (mfderiv I I' ι x v) = 0 := by rw [g.apply_comm, hw v]

section Projections

/-- The **tangential projection** `T_{ι x} M' →L[ℝ] T_x M`, characterized via nondegeneracy of `gM`
by `gM x (S.tanProj x w) v = g (ι x) w (mfderiv I I' ι x v)`. -/
def tanProj (_S : SemiRiemannianSubmanifold g gM ι) (x : M) :
    TangentSpace I' (ι x) →L[ℝ] TangentSpace I x :=
  (gM x).inverse.comp ((ContinuousLinearMap.precomp ℝ (mfderiv I I' ι x)).comp (g (ι x)))

theorem tanProj_def (S : SemiRiemannianSubmanifold g gM ι) (x : M) :
    S.tanProj x =
      (gM x).inverse.comp ((ContinuousLinearMap.precomp ℝ (mfderiv I I' ι x)).comp (g (ι x))) := by
  rfl

/-- Defining metric adjointness of `tanProj`:
`gM x (S.tanProj x w) v = g (ι x) w (mfderiv I I' ι x v)`. -/
theorem metric_tanProj [FiniteDimensional ℝ E] (S : SemiRiemannianSubmanifold g gM ι) (x : M)
    (w : TangentSpace I' (ι x)) (v : TangentSpace I x) :
    gM x (S.tanProj x w) v = g (ι x) w (mfderiv I I' ι x v) := by
  rw [tanProj_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    gM.inverse_apply, gM.apply_sharp_apply]; rfl

theorem metric_tanProj_left [FiniteDimensional ℝ E] (S : SemiRiemannianSubmanifold g gM ι) (x : M)
    (v : TangentSpace I x) (w : TangentSpace I' (ι x)) :
    gM x v (S.tanProj x w) = g (ι x) (mfderiv I I' ι x v) w := by
  rw [gM.apply_comm, S.metric_tanProj, g.apply_comm]

/-- Ambient metric orthogonality of `mfderiv I I' ι x (S.tanProj x w)` against pushed-forward
tangent vectors. -/
theorem metric_mfderiv_tanProj [FiniteDimensional ℝ E] (S : SemiRiemannianSubmanifold g gM ι)
    (x : M) (w : TangentSpace I' (ι x)) (v : TangentSpace I x) :
    g (ι x) (mfderiv I I' ι x (S.tanProj x w)) (mfderiv I I' ι x v) =
      g (ι x) w (mfderiv I I' ι x v) := by
  rw [← S.metric_pullback, S.metric_tanProj]

/-- `tanProj` is a left inverse to `mfderiv I I' ι x`. -/
@[simp, grind =]
theorem tanProj_mfderiv [FiniteDimensional ℝ E] (S : SemiRiemannianSubmanifold g gM ι) (x : M)
    (u : TangentSpace I x) : S.tanProj x (mfderiv I I' ι x u) = u := by
  rw [← sub_eq_zero]
  refine (gM.nondegenerate x).1 (S.tanProj x (mfderiv I I' ι x u) - u) fun v ↦ ?_
  change gM x (S.tanProj x (mfderiv I I' ι x u) - u) v = 0
  rw [map_sub, sub_apply, S.metric_tanProj, ← S.metric_pullback, sub_self]

/-- The **normal projection** `T_{ι x} M' →L[ℝ] T_{ι x} M'` onto `S.normalSubspace x`, sending
`w` to `w - dι_x(S.tanProj x w)`. -/
def normProj (S : SemiRiemannianSubmanifold g gM ι) (x : M) :
    TangentSpace I' (ι x) →L[ℝ] TangentSpace I' (ι x) :=
  ContinuousLinearMap.id ℝ (TangentSpace I' (ι x)) - (mfderiv I I' ι x).comp (S.tanProj x)

theorem normProj_def (S : SemiRiemannianSubmanifold g gM ι) (x : M) :
    S.normProj x =
      ContinuousLinearMap.id ℝ (TangentSpace I' (ι x)) - (mfderiv I I' ι x).comp (S.tanProj x) := by
  rfl
theorem normProj_apply (S : SemiRiemannianSubmanifold g gM ι) (x : M)
    (w : TangentSpace I' (ι x)) :
    S.normProj x w = w - mfderiv I I' ι x (S.tanProj x w) := by rfl

/-- `normProj` vanishes on pushed-forward tangent vectors. -/
@[simp, grind =]
theorem normProj_mfderiv [FiniteDimensional ℝ E] (S : SemiRiemannianSubmanifold g gM ι) (x : M)
    (u : TangentSpace I x) : S.normProj x (mfderiv I I' ι x u) = 0 := by
  rw [S.normProj_apply, S.tanProj_mfderiv, sub_self]

/-- Every image of `normProj` lies in `S.normalSubspace x`. -/
theorem normProj_mem_normalSubspace [FiniteDimensional ℝ E] (S : SemiRiemannianSubmanifold g gM ι)
    (x : M) (w : TangentSpace I' (ι x)) : S.normProj x w ∈ S.normalSubspace x := by
  rw [S.mem_normalSubspace_iff]; intro v
  rw [S.normProj_apply, map_sub, g.apply_comm (ι x) _ w,
    g.apply_comm (ι x) _ (mfderiv I I' ι x (S.tanProj x w)), S.metric_mfderiv_tanProj, sub_self]

/-- `tanProj` vanishes on `S.normalSubspace x`. -/
theorem tanProj_eq_zero_of_mem_normalSubspace [FiniteDimensional ℝ E]
    (S : SemiRiemannianSubmanifold g gM ι) {x : M} {w : TangentSpace I' (ι x)}
    (hw : w ∈ S.normalSubspace x) : S.tanProj x w = 0 := by
  refine (gM.nondegenerate x).1 (S.tanProj x w) fun v ↦ ?_
  change gM x (S.tanProj x w) v = 0
  rw [S.metric_tanProj, S.metric_eq_zero_of_mem_normalSubspace hw]

/-- `normProj` fixes every vector in `S.normalSubspace x`. -/
theorem normProj_eq_self_of_mem_normalSubspace [FiniteDimensional ℝ E]
    (S : SemiRiemannianSubmanifold g gM ι) {x : M} {w : TangentSpace I' (ι x)}
    (hw : w ∈ S.normalSubspace x) : S.normProj x w = w := by
  rw [S.normProj_apply, S.tanProj_eq_zero_of_mem_normalSubspace hw, map_zero, sub_zero]

@[simp] theorem tanProj_normProj [FiniteDimensional ℝ E] (S : SemiRiemannianSubmanifold g gM ι)
    (x : M) (w : TangentSpace I' (ι x)) : S.tanProj x (S.normProj x w) = 0 :=
  S.tanProj_eq_zero_of_mem_normalSubspace (S.normProj_mem_normalSubspace x w)

@[simp] theorem normProj_normProj [FiniteDimensional ℝ E] (S : SemiRiemannianSubmanifold g gM ι)
    (x : M) (w : TangentSpace I' (ι x)) : S.normProj x (S.normProj x w) = S.normProj x w :=
  S.normProj_eq_self_of_mem_normalSubspace (S.normProj_mem_normalSubspace x w)

/-- Pointwise orthogonal decomposition of $T_{\iota(x)} \widetilde{M}$ into tangential and normal
parts: `dι_x(S.tanProj x w) + S.normProj x w = w`. -/
theorem mfderiv_tanProj_add_normProj (S : SemiRiemannianSubmanifold g gM ι) (x : M)
    (w : TangentSpace I' (ι x)) :
    mfderiv I I' ι x (S.tanProj x w) + S.normProj x w = w := by
  rw [S.normProj_apply, add_sub_cancel]

/-- **Uniqueness of the tangential–normal decomposition**: if `dι_x u₁ + n₁ = dι_x u₂ + n₂` with
`n₁, n₂ ∈ S.normalSubspace x`, then `u₁ = u₂` and `n₁ = n₂`. -/
theorem eq_of_tangent_add_normal [FiniteDimensional ℝ E] (S : SemiRiemannianSubmanifold g gM ι)
    {x : M} {u₁ u₂ : TangentSpace I x} {n₁ n₂ : TangentSpace I' (ι x)}
    (hn₁ : n₁ ∈ S.normalSubspace x) (hn₂ : n₂ ∈ S.normalSubspace x)
    (h : mfderiv I I' ι x u₁ + n₁ = mfderiv I I' ι x u₂ + n₂) :
    u₁ = u₂ ∧ n₁ = n₂ := by
  have hu : u₁ = u₂ := by
    simpa only [map_add, S.tanProj_mfderiv, S.tanProj_eq_zero_of_mem_normalSubspace hn₁,
      S.tanProj_eq_zero_of_mem_normalSubspace hn₂, add_zero] using congrArg (S.tanProj x) h
  subst hu; exact ⟨rfl, add_left_cancel h⟩

/-- Nondegeneracy of the induced metric implies $d\iota_x(T_x M) \cap T_x^\perp M = \{0\}$. -/
theorem tangentSubspace_inf_normalSubspace_eq_bot [FiniteDimensional ℝ E]
    (S : SemiRiemannianSubmanifold g gM ι) (x : M) :
    S.tangentSubspace x ⊓ S.normalSubspace x = ⊥ := by
  rw [eq_bot_iff]; rintro w ⟨⟨u, rfl⟩, hw⟩; rw [Submodule.mem_bot]
  have hu : u = 0 := by
    have h0 : S.tanProj x (mfderiv I I' ι x u) = 0 :=
      S.tanProj_eq_zero_of_mem_normalSubspace hw
    simpa only [S.tanProj_mfderiv] using h0
  rw [hu, map_zero]

/-- The **pushed-forward vector field** `x ↦ dι_x(Y x)` along `ι`, viewed as a section of the
pullback tangent bundle `S.smoothMap *ᵖ TangentSpace I'`. -/
@[expose] def pushforward (S : SemiRiemannianSubmanifold g gM ι) (Y : Π x : M, TangentSpace I x) :
    Π x : M, ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) x :=
  fun x ↦ mfderiv I I' ι x (Y x)

theorem pushforward_def (S : SemiRiemannianSubmanifold g gM ι) (Y : Π x : M, TangentSpace I x) :
    S.pushforward Y = fun x ↦ mfderiv I I' ι x (Y x) := by rfl
@[simp, grind =] theorem pushforward_apply (S : SemiRiemannianSubmanifold g gM ι)
    (Y : Π x : M, TangentSpace I x) (x : M) :
    (S.pushforward Y x : TangentSpace I' (ι x)) = mfderiv I I' ι x (Y x) := by rfl

/-! #### Smoothness and differentiability of `mfderiv`, `pushforward`, `tanProj`, and `normProj` -/

/-- The differential `x ↦ mfderiv I I' ι x` is a smooth section of the bundle of continuous linear
maps from `TangentSpace I` to `S.smoothMap *ᵖ TangentSpace I'`. -/
theorem contMDiff_mfderiv [FiniteDimensional ℝ E] (S : SemiRiemannianSubmanifold g gM ι) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E')) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E')
        (E := fun y : M ↦
          TangentSpace I y →L[ℝ] ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) y)
        x (mfderiv I I' ι x)) := by
  let V' := (S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)
  let φ : ∀ y : M, TangentSpace I y →L[ℝ] V' y := fun y ↦ mfderiv I I' ι y
  change ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E')) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E') (E := fun y : M ↦ TangentSpace I y →L[ℝ] V' y) x (φ x))
  rw [TauCeti.contMDiff_hom_bundle_iff]
  rw [Bundle.Pullback.contMDiff_iff S.smoothMap S.contMDiff_ι]
  exact ⟨contMDiff_proj (TangentSpace I), S.contMDiff_ι.contMDiff_tangentMap (m := ∞) (by simp)⟩

/-- If `Y` is a smooth vector field on `M`, then `S.pushforward Y` is a smooth section of
`S.smoothMap *ᵖ TangentSpace I'`. -/
theorem contMDiff_pushforward [FiniteDimensional ℝ E] (S : SemiRiemannianSubmanifold g gM ι)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) :
    ContMDiff I (I.prod 𝓘(ℝ, E')) ∞
      (fun x ↦ TotalSpace.mk' E'
        (E := (S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _))
        x (S.pushforward Y x)) :=
  ContMDiff.clm_bundle_apply
    (E₂ := ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _))) S.contMDiff_mfderiv hY

/-- If `Y` is differentiable at `x : M`, then `S.pushforward Y` is differentiable at `x` as a
section of `S.smoothMap *ᵖ TangentSpace I'`. -/
theorem mdifferentiableAt_pushforward [FiniteDimensional ℝ E] (S : SemiRiemannianSubmanifold g gM ι)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
      (fun y ↦ TotalSpace.mk' E'
        (E := (S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _))
        y (S.pushforward Y y)) x :=
  MDifferentiableAt.clm_bundle_apply
    (E₂ := ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)))
    (S.contMDiff_mfderiv.mdifferentiable (by simp) x) hY

private theorem contMDiff_covectorPullback [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι) :
    ContMDiff I (I.prod 𝓘(ℝ, E' →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E' →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦
          ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) y →L[ℝ]
            (TangentSpace I y →L[ℝ] ℝ))
        x ((ContinuousLinearMap.precomp ℝ (mfderiv I I' ι x)).comp (g (ι x)))) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : IsManifold I' (∞ + 1) M' := by simpa using ‹IsManifold I' ∞ M'›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle ∞ E' (TangentSpace I' : M' → Type _) I' :=
    TangentBundle.contMDiffVectorBundle
  intro x₀
  let V' := (S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)
  let eM := trivializationAt E (TangentSpace I : M → Type _) x₀
  let eN := trivializationAt E' (TangentSpace I' : M' → Type _) (ι x₀)
  let eV := eN.pullback S.smoothMap
  let eCot := trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀
  let U : Set M := eM.baseSet ∩ eV.baseSet
  have hU_open : IsOpen U := eM.open_baseSet.inter eV.open_baseSet
  have hx₀U : x₀ ∈ U := ⟨FiberBundle.mem_baseSet_trivializationAt' x₀,
    FiberBundle.mem_baseSet_trivializationAt E' (TangentSpace I') (ι x₀)⟩
  have hCot_eq : eCot.baseSet = eM.baseSet := by
    simp [eCot, eM, hom_trivializationAt_baseSet, Trivial.eq_trivialization]
  let b := Module.finBasis ℝ E; let b' := Module.finBasis ℝ E'
  let A : ∀ y : M, V' y →L[ℝ] (TangentSpace I y →L[ℝ] ℝ) :=
    fun y ↦ (ContinuousLinearMap.precomp ℝ (mfderiv I I' ι y)).comp (g (ι y))
  have hhom : ContMDiffOn I (I.prod 𝓘(ℝ, E' →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E' →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z : M ↦ V' z →L[ℝ] (TangentSpace I z →L[ℝ] ℝ)) y (A y)) U := by
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (e := eV) (e' := eCot) b'
      (f := id) (u := U) contMDiffOn_id
      (fun y hy ↦ ⟨hy.2, by rw [hCot_eq]; exact hy.1⟩) fun i ↦ ?_
    let Bi : ∀ y : M, TangentSpace I y →L[ℝ] Bundle.Trivial M ℝ y :=
      fun y ↦ A y (eV.localFrame b' i y)
    change ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] Bundle.Trivial M ℝ z) y (Bi y)) U
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (e := eM)
      (e' := trivializationAt ℝ (Bundle.Trivial M ℝ) x₀) b (f := id) (u := U) contMDiffOn_id
      (fun y hy ↦ ⟨hy.1, by simp [Trivial.eq_trivialization]⟩) fun j ↦ ?_
    have hV_sec : ContMDiffOn I (I.prod 𝓘(ℝ, E')) ∞
        (fun y ↦ TotalSpace.mk' E' (E := V') y (eV.localFrame b' i y)) U :=
      (eV.contMDiffOn_localFrame_baseSet ∞ b' i).mono inter_subset_right
    have hV_lift := (Bundle.Pullback.contMDiff_lift S.smoothMap S.contMDiff_ι).comp_contMDiffOn
      hV_sec
    have hM_sec : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) y (eM.localFrame b j y)) U :=
      (eM.contMDiffOn_localFrame_baseSet ∞ b j).mono inter_subset_left
    have hM_push := (S.contMDiff_ι.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn hM_sec
    have hg_comp : ContMDiffOn I (I'.prod 𝓘(ℝ, E' →L[ℝ] E' →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E' →L[ℝ] E' →L[ℝ] ℝ)
          (E := fun z : M' ↦ TangentSpace I' z →L[ℝ] TangentSpace I' z →L[ℝ] ℝ)
          (ι y) (g (ι y))) U := (g.contMDiff.comp S.contMDiff_ι).contMDiffOn
    have hpair := ContMDiffOn.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M' ℝ)
      (b := ι) hg_comp hV_lift hM_push
    intro y hy; rw [contMDiffWithinAt_totalSpace_iff]
    refine ⟨contMDiffWithinAt_id, ?_⟩
    change ContMDiffWithinAt I 𝓘(ℝ, ℝ) ∞
      (fun z ↦ (g (ι z) (eV.localFrame b' i z)) (mfderiv I I' ι z (eM.localFrame b j z))) U y
    simpa [Bundle.Trivial.eq_trivialization] using
      (contMDiffWithinAt_totalSpace_iff.mp (hpair y hy)).2
  exact hhom.contMDiffAt (hU_open.mem_nhds hx₀U)

/-- The tangential projection `x ↦ S.tanProj x` is a smooth section of the bundle of continuous
linear maps from `S.smoothMap *ᵖ TangentSpace I'` to `TangentSpace I`. -/
theorem contMDiff_tanProj [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι) :
    ContMDiff I (I.prod 𝓘(ℝ, E' →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E' →L[ℝ] E)
        (E := fun y : M ↦
          ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) y →L[ℝ] TangentSpace I y)
        x (S.tanProj x)) :=
  ContMDiff.clm_bundle_comp
    (V₁ := ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)))
    (V₃ := TangentSpace I) gM.contMDiff_inverse S.contMDiff_covectorPullback

/-- The normal projection `x ↦ S.normProj x` is a smooth endomorphism section of
`S.smoothMap *ᵖ TangentSpace I'`. -/
theorem contMDiff_normProj [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι) :
    ContMDiff I (I.prod 𝓘(ℝ, E' →L[ℝ] E')) ∞
      (fun x ↦ TotalSpace.mk' (E' →L[ℝ] E')
        (E := fun y : M ↦
          ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) y →L[ℝ]
            ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) y)
        x (S.normProj x)) := by
  have : IsManifold I' (∞ + 1) M' := by simpa using ‹IsManifold I' ∞ M'›
  have : ContMDiffVectorBundle ∞ E' (TangentSpace I' : M' → Type _) I' :=
    TangentBundle.contMDiffVectorBundle
  let V' := (S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)
  have hid : ContMDiff I (I.prod 𝓘(ℝ, E' →L[ℝ] E')) ∞
      (fun x ↦ TotalSpace.mk' (E' →L[ℝ] E') (E := fun y : M ↦ V' y →L[ℝ] V' y)
        x (ContinuousLinearMap.id ℝ (V' x))) :=
    (TauCeti.contMDiff_hom_bundle_iff _).2 contMDiff_id
  have hcomp : ContMDiff I (I.prod 𝓘(ℝ, E' →L[ℝ] E')) ∞
      (fun x ↦ TotalSpace.mk' (E' →L[ℝ] E') (E := fun y : M ↦ V' y →L[ℝ] V' y)
        x ((mfderiv I I' ι x).comp (S.tanProj x))) :=
    ContMDiff.clm_bundle_comp (V₁ := V') (V₂ := TangentSpace I) (V₃ := V')
      S.contMDiff_mfderiv S.contMDiff_tanProj
  exact hid.sub_section hcomp

/-- Smoothness of `x ↦ S.tanProj x (σ x)` for a smooth section `σ` of
`S.smoothMap *ᵖ TangentSpace I'`. -/
theorem contMDiff_tanProj_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    {σ : Π x : M, ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) x}
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, E')) ∞
      (fun x ↦ TotalSpace.mk' E'
        (E := (S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) x (σ x))) :
    CMDiff ∞ (T% (fun x ↦ S.tanProj x (σ x))) :=
  ContMDiff.clm_bundle_apply
    (E₁ := ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)))
    (E₂ := TangentSpace I) S.contMDiff_tanProj hσ

/-- Differentiability of `x ↦ S.tanProj x (σ x)` at `x` for a section `σ` of
`S.smoothMap *ᵖ TangentSpace I'` differentiable at `x`. -/
theorem mdifferentiableAt_tanProj_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    {σ : Π y : M, ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) y} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
      (fun y ↦ TotalSpace.mk' E'
        (E := (S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) y (σ y)) x) :
    MDiffAt (T% (fun y ↦ S.tanProj y (σ y))) x :=
  MDifferentiableAt.clm_bundle_apply
    (E₁ := ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)))
    (E₂ := TangentSpace I) (S.contMDiff_tanProj.mdifferentiable (by simp) x) hσ

/-- Smoothness of `x ↦ S.normProj x (σ x)` for a smooth section `σ` of
`S.smoothMap *ᵖ TangentSpace I'`. -/
theorem contMDiff_normProj_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    {σ : Π x : M, ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) x}
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, E')) ∞
      (fun x ↦ TotalSpace.mk' E'
        (E := (S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) x (σ x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E')) ∞
      (fun x ↦ TotalSpace.mk' E'
        (E := (S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _))
        x (S.normProj x (σ x))) :=
  ContMDiff.clm_bundle_apply
    (E₁ := ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)))
    (E₂ := ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _))) S.contMDiff_normProj hσ

/-- Differentiability of `x ↦ S.normProj x (σ x)` at `x` for a section `σ` of
`S.smoothMap *ᵖ TangentSpace I'` differentiable at `x`. -/
theorem mdifferentiableAt_normProj_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    {σ : Π y : M, ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) y} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
      (fun y ↦ TotalSpace.mk' E'
        (E := (S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) y (σ y)) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
      (fun y ↦ TotalSpace.mk' E'
        (E := (S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _))
        y (S.normProj y (σ y))) x :=
  MDifferentiableAt.clm_bundle_apply
    (E₁ := ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)))
    (E₂ := ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)))
    (S.contMDiff_normProj.mdifferentiable (by simp) x) hσ

/-! ### 3. Pullback Connection, Induced Connection, and Gauss–Weingarten Formulae -/

/-- **Pullback perturbation formula**: pulling back a connection perturbed by an endomorphism
one-form `cov'.addOneForm A` along `S.smoothMap` shifts `cov'.pullback I S.smoothMap` by the
pulled-back one-form `A (ι x) (s x) (mfderiv I I' ι x u)`. -/
theorem pullback_addOneForm_apply [FiniteDimensional ℝ E'] (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _))
    (A : Π z : M', TangentSpace I' z →L[ℝ] TangentSpace I' z →L[ℝ] TangentSpace I' z)
    {s : Π y : M, ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) y} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
      (fun y ↦ TotalSpace.mk' E'
        (E := (S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) y (s y)) x)
    (u : TangentSpace I x) :
    ((cov'.addOneForm A).pullback I S.smoothMap) s x u - (cov'.pullback I S.smoothMap) s x u =
      A (ι x) (s x) (mfderiv I I' ι x u) := by
  have : IsManifold I' (1 + 1) M' := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E' (TangentSpace I' : M' → Type _) I' :=
    TangentBundle.contMDiffVectorBundle
  let V' := (S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)
  let Apb : Π y : M, V' y →L[ℝ] TangentSpace I y →L[ℝ] V' y := fun y ↦
    (ContinuousLinearMap.precomp (V' y) (mfderiv I I' ι y)).comp (A (ι y))
  let covPb : CovariantDerivative I E' V' := (cov'.pullback I S.smoothMap).addOneForm Apb
  have heq : covPb s x = ((cov'.addOneForm A).pullback I S.smoothMap) s x := by
    refine CovariantDerivative.eq_pullback_of_comp_eq (cov'.addOneForm A) S.smoothMap
      (S.mdifferentiableAt x) (fun σ hσ ↦ ?_) hs
    ext w
    have h2 : (((cov'.addOneForm A) σ (ι x)).comp (mfderiv I I' ι x) w : TangentSpace I' (ι x)) =
        cov' σ (ι x) (mfderiv I I' ι x w) + A (ι x) (σ (ι x)) (mfderiv I I' ι x w) := rfl
    have hp : ((cov'.pullback I S.smoothMap) (fun y ↦ σ (S.smoothMap y)) x w :
        TangentSpace I' (ι x)) = cov' σ (ι x) (mfderiv I I' ι x w) :=
      CovariantDerivative.pullback_comp_apply cov' S.smoothMap (S.mdifferentiableAt x) hσ w
    change (((cov'.pullback I S.smoothMap) (fun y ↦ σ (S.smoothMap y)) x w : V' x) +
        (Apb x (σ (ι x)) w : V' x) : TangentSpace I' (ι x)) =
      (((cov'.addOneForm A) σ (ι x)).comp (mfderiv I I' ι x) w : TangentSpace I' (ι x))
    rw [h2]; exact congrArg (· + A (ι x) (σ (ι x)) (mfderiv I I' ι x w)) hp
  have heq_u := congrArg (fun L ↦ L u) heq
  change ((cov'.pullback I S.smoothMap) s x u : V' x) + (Apb x (s x) u : V' x) =
    ((cov'.addOneForm A).pullback I S.smoothMap) s x u at heq_u
  rw [← heq_u, add_sub_cancel_left]; rfl

/-- The **ambient covariant derivative** `(ι^* cov')(dι(Y))` of a submanifold vector field `Y`
with respect to an arbitrary ambient connection `cov'`. -/
@[expose] def ambientCovDeriv [FiniteDimensional ℝ E'] (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _))
    (Y : Π y : M, TangentSpace I y) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I' (ι x) :=
  (cov'.pullback I S.smoothMap) (S.pushforward Y) x

theorem ambientCovDeriv_def [FiniteDimensional ℝ E'] (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _))
    (Y : Π y : M, TangentSpace I y) (x : M) :
    S.ambientCovDeriv cov' Y x = (cov'.pullback I S.smoothMap) (S.pushforward Y) x := by rfl

theorem ambientCovDeriv_add [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _))
    {Y Y' : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (hY' : MDiffAt (T% Y') x) :
    S.ambientCovDeriv cov' (Y + Y') x =
      S.ambientCovDeriv cov' Y x + S.ambientCovDeriv cov' Y' x := by
  have hpush : S.pushforward (Y + Y') = S.pushforward Y + S.pushforward Y' :=
    funext fun y ↦ map_add (mfderiv I I' ι y) (Y y) (Y' y)
  rw [ambientCovDeriv_def, hpush]
  exact (cov'.pullback I S.smoothMap).isCovariantDerivativeOnUniv.add
    (S.mdifferentiableAt_pushforward hY) (S.mdifferentiableAt_pushforward hY')

theorem ambientCovDeriv_smul [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _))
    {Y : Π y : M, TangentSpace I y} {f : M → ℝ} {x : M}
    (hY : MDiffAt (T% Y) x) (hf : MDiffAt f x) :
    S.ambientCovDeriv cov' (f • Y) x =
      f x • S.ambientCovDeriv cov' Y x + (d% f x).smulRight (mfderiv I I' ι x (Y x)) := by
  have hpush : S.pushforward (f • Y) = f • S.pushforward Y :=
    funext fun y ↦ map_smul (mfderiv I I' ι y) (f y) (Y y)
  rw [ambientCovDeriv_def, hpush]
  exact (cov'.pullback I S.smoothMap).isCovariantDerivativeOnUniv.leibniz
    (S.mdifferentiableAt_pushforward hY) hf

/-- The **induced connection** on `TM` from an ambient connection `cov'`, obtained by tangential
projection of `S.ambientCovDeriv cov'`. -/
def inducedConnection [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _)) :
    CovariantDerivative I E (fun x : M ↦ TangentSpace I x) where
  toFun Y x := (S.tanProj x).comp (S.ambientCovDeriv cov' Y x)
  isCovariantDerivativeOnUniv :=
    { add := fun {_ _ x} hY hY' _ ↦ by
        rw [S.ambientCovDeriv_add cov' hY hY', ContinuousLinearMap.comp_add]
      leibniz := fun {Y f x} hY hf _ ↦ by
        ext u
        simp only [S.ambientCovDeriv_smul cov' hY hf, ContinuousLinearMap.comp_apply,
          add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
        rw [map_add, map_smul, map_smul, S.tanProj_mfderiv] }

theorem inducedConnection_def [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _))
    (Y : Π y : M, TangentSpace I y) (x : M) :
    S.inducedConnection cov' Y x = (S.tanProj x).comp (S.ambientCovDeriv cov' Y x) := by rfl

@[simp, grind =]
theorem inducedConnection_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _))
    (Y : Π y : M, TangentSpace I y) (x : M) (u : TangentSpace I x) :
    S.inducedConnection cov' Y x u = S.tanProj x (S.ambientCovDeriv cov' Y x u) := by rfl

private theorem contMDiffCovariantDerivative_inducedConnection_of_pullback
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _))
    [hpb : ContMDiffCovariantDerivative (cov'.pullback I S.smoothMap) ∞] :
    ContMDiffCovariantDerivative (S.inducedConnection cov') ∞ where
  contMDiff := ⟨fun {Y} hY ↦ by
    have hY_glob : CMDiff ∞ (T% Y) :=
      contMDiffOn_univ.mp (by simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using hY)
    have hpush : ContMDiffOn I (I.prod 𝓘(ℝ, E')) (∞ + 1)
        (fun y ↦ TotalSpace.mk' E'
          (E := (S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _))
          y (S.pushforward Y y)) Set.univ := by
      simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using
        (S.contMDiff_pushforward hY_glob).contMDiffOn
    have hamb := contMDiffOn_univ.mp (hpb.contMDiff.contMDiff hpush)
    exact (ContMDiff.clm_bundle_comp
      (V₁ := TangentSpace I)
      (V₂ := ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)))
      (V₃ := TangentSpace I) S.contMDiff_tanProj hamb).contMDiffOn⟩

/-- When `cov'` is a smooth connection on a Hausdorff ambient manifold `M'`, the induced connection
`S.inducedConnection cov'` on `M` is smooth (`C^∞`). -/
theorem contMDiffCovariantDerivative_inducedConnection [T2Space M']
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _))
    [ContMDiffCovariantDerivative cov' ∞] :
    ContMDiffCovariantDerivative (S.inducedConnection cov') ∞ := by
  have : IsManifold I' (∞ + 1) M' := by simpa using ‹IsManifold I' ∞ M'›
  have : ContMDiffVectorBundle ∞ E' (TangentSpace I' : M' → Type _) I' :=
    TangentBundle.contMDiffVectorBundle
  exact S.contMDiffCovariantDerivative_inducedConnection_of_pullback cov'

/-- Typeclass instance registering `C^∞` smoothness of `S.inducedConnection cov'` for any smooth
ambient connection on a Hausdorff ambient manifold `M'`. -/
instance instContMDiffCovariantDerivativeInducedConnection [T2Space M']
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _))
    [ContMDiffCovariantDerivative cov' ∞] :
    ContMDiffCovariantDerivative (S.inducedConnection cov') ∞ :=
  S.contMDiffCovariantDerivative_inducedConnection cov'

/-- Smoothness (`C^∞`) of `S.inducedConnection cov'` on a submanifold `M` from local smoothness of
`cov'` on ambient trivialization base sets. -/
theorem contMDiffCovariantDerivative_inducedConnection_of_local
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _))
    (hloc : ∀ y : M',
      ContMDiffCovariantDerivativeOn E' ∞ cov'.toFun
        (trivializationAt E' (TangentSpace I') y).baseSet) :
    ContMDiffCovariantDerivative (S.inducedConnection cov') ∞ := by
  have : IsManifold I' (∞ + 1) M' := by simpa using ‹IsManifold I' ∞ M'›
  have : ContMDiffVectorBundle ∞ E' (TangentSpace I' : M' → Type _) I' :=
    TangentBundle.contMDiffVectorBundle
  let _ := CovariantDerivative.contMDiffCovariantDerivative_pullback_of_trivializationAt
    cov' S.smoothMap S.contMDiff_ι hloc
  exact S.contMDiffCovariantDerivative_inducedConnection_of_pullback cov'

/-- Smoothness of the pullback of the ambient Levi-Civita connection `g.leviCivitaConnection`
along `S.smoothMap` (requiring no Hausdorff assumption on either manifold). -/
theorem contMDiffCovariantDerivative_pullback_leviCivita
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (S : SemiRiemannianSubmanifold g gM ι) :
    ContMDiffCovariantDerivative (g.leviCivitaConnection.pullback I S.smoothMap) ∞ := by
  have : IsManifold I' (∞ + 1) M' := by simpa using ‹IsManifold I' ∞ M'›
  have : ContMDiffVectorBundle ∞ E' (TangentSpace I' : M' → Type _) I' :=
    TangentBundle.contMDiffVectorBundle
  exact CovariantDerivative.contMDiffCovariantDerivative_pullback_of_trivializationAt
    g.leviCivitaConnection S.smoothMap S.contMDiff_ι fun y ↦
      ⟨fun {σ} hσ ↦ g.isLeviCivitaConnection_leviCivitaConnection.contMDiffOn le_rfl
        (trivializationAt E' (TangentSpace I') y).open_baseSet hσ⟩

/-- Smoothness (`C^∞`) of the connection induced from `g.leviCivitaConnection` (requiring no
Hausdorff assumption on either manifold). -/
theorem contMDiffCovariantDerivative_inducedConnection_leviCivita
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (S : SemiRiemannianSubmanifold g gM ι) :
    ContMDiffCovariantDerivative (S.inducedConnection g.leviCivitaConnection) ∞ := by
  let _ := S.contMDiffCovariantDerivative_pullback_leviCivita
  exact S.contMDiffCovariantDerivative_inducedConnection_of_pullback g.leviCivitaConnection

theorem tensorialAt_normProj_ambientCovDeriv_left [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _)) (x : M)
    (Y : Π y : M, TangentSpace I y) :
    TensorialAt I E (fun X : Π y : M, TangentSpace I y ↦
      S.normProj x (S.ambientCovDeriv cov' Y x (X x))) x where
  smul {f X} _ _ := by
    change S.normProj x (S.ambientCovDeriv cov' Y x (f x • X x)) =
      f x • S.normProj x (S.ambientCovDeriv cov' Y x (X x))
    rw [map_smul, map_smul]
  add {X₁ X₂} _ _ := by
    change S.normProj x (S.ambientCovDeriv cov' Y x (X₁ x + X₂ x)) =
      S.normProj x (S.ambientCovDeriv cov' Y x (X₁ x)) +
        S.normProj x (S.ambientCovDeriv cov' Y x (X₂ x))
    rw [map_add, map_add]

theorem tensorialAt_normProj_ambientCovDeriv_right [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _)) (x : M)
    (u : TangentSpace I x) :
    TensorialAt I E (fun Y : Π y : M, TangentSpace I y ↦
      S.normProj x (S.ambientCovDeriv cov' Y x u)) x where
  smul {f Y} hf hY := by
    simp only [S.ambientCovDeriv_smul cov' hY hf, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, S.normProj_mfderiv, smul_zero,
      add_zero]
  add {Y₁ Y₂} hY₁ hY₂ := by
    simp only [S.ambientCovDeriv_add cov' hY₁ hY₂, add_apply, map_add]

/-- The **normal-valued second fundamental form tensor** of an ambient connection `cov'` at `x : M`,
sending `(u, v)` to `S.normProj x (S.ambientCovDeriv cov' (FiberBundle.extend E v) x u)`. -/
def secondFundFormOf [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I' (ι x) :=
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  TensorialAt.mkHom₂
    (fun X Y : Π y : M, TangentSpace I y ↦ S.normProj x (S.ambientCovDeriv cov' Y x (X x))) x
    (fun Y _ ↦ S.tensorialAt_normProj_ambientCovDeriv_left cov' x Y)
    (fun X _ ↦ S.tensorialAt_normProj_ambientCovDeriv_right cov' x (X x))

theorem secondFundFormOf_apply_eq_extend [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _)) (x : M)
    (u v : TangentSpace I x) :
    S.secondFundFormOf cov' x u v =
      S.normProj x (S.ambientCovDeriv cov' (FiberBundle.extend E v) x u) := by
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have h := TensorialAt.mkHom₂_apply_eq_extend
    (fun Y _ ↦ S.tensorialAt_normProj_ambientCovDeriv_left cov' x Y)
    (fun X _ ↦ S.tensorialAt_normProj_ambientCovDeriv_right cov' x (X x)) u v
  change S.secondFundFormOf cov' x u v =
    S.normProj x (S.ambientCovDeriv cov' (FiberBundle.extend E v) x (FiberBundle.extend E u x))
    at h
  rwa [FiberBundle.extend_apply_self] at h

/-- Tensoriality of the normal component of `S.ambientCovDeriv cov'`: for any vector field `Y`
differentiable at `x`,
`S.normProj x (S.ambientCovDeriv cov' Y x u) = S.secondFundFormOf cov' x u (Y x)`. -/
theorem normProj_ambientCovDeriv_eq_secondFundFormOf [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _))
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    S.normProj x (S.ambientCovDeriv cov' Y x u) = S.secondFundFormOf cov' x u (Y x) := by
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have h := TensorialAt.mkHom₂_apply
    (fun Y' _ ↦ S.tensorialAt_normProj_ambientCovDeriv_left cov' x Y')
    (fun X' _ ↦ S.tensorialAt_normProj_ambientCovDeriv_right cov' x (X' x))
    (FiberBundle.mdifferentiableAt_extend I E u) hY
  change S.secondFundFormOf cov' x (FiberBundle.extend E u x) (Y x) =
    S.normProj x (S.ambientCovDeriv cov' Y x (FiberBundle.extend E u x)) at h
  rw [FiberBundle.extend_apply_self] at h; exact h.symm

/-- **General Gauss decomposition** for any ambient connection `cov'`: for `Y` differentiable at
`x`,
`S.ambientCovDeriv cov' Y x u = dι_x(S.inducedConnection cov' Y x u) +
  S.secondFundFormOf cov' x u (Y x)`. -/
theorem ambientCovDeriv_eq_inducedConnection_add_secondFundFormOf
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _))
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    S.ambientCovDeriv cov' Y x u =
      mfderiv I I' ι x (S.inducedConnection cov' Y x u) + S.secondFundFormOf cov' x u (Y x) := by
  rw [← S.normProj_ambientCovDeriv_eq_secondFundFormOf cov' hY u, S.inducedConnection_apply]
  exact (S.mfderiv_tanProj_add_normProj x (S.ambientCovDeriv cov' Y x u)).symm

/-- `S.secondFundFormOf cov'` takes values in `S.normalSubspace x`. -/
theorem secondFundFormOf_mem_normalSubspace [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _))
    (x : M) (u v : TangentSpace I x) :
    S.secondFundFormOf cov' x u v ∈ S.normalSubspace x := by
  rw [S.secondFundFormOf_apply_eq_extend]; exact S.normProj_mem_normalSubspace x _

/-- Function-linearity (`C^∞`-linearity) of `secondFundFormOf` in its first slot. -/
theorem secondFundFormOf_smul_left [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _))
    (f : M → ℝ) (X Y : Π y : M, TangentSpace I y) (x : M) :
    S.secondFundFormOf cov' x ((f • X) x) (Y x) =
      f x • S.secondFundFormOf cov' x (X x) (Y x) := by
  change S.secondFundFormOf cov' x (f x • X x) (Y x) = _
  rw [map_smul, smul_apply]

/-- Function-linearity (`C^∞`-linearity) of `secondFundFormOf` in its second slot. -/
theorem secondFundFormOf_smul_right [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _))
    (f : M → ℝ) (X Y : Π y : M, TangentSpace I y) (x : M) :
    S.secondFundFormOf cov' x (X x) ((f • Y) x) =
      f x • S.secondFundFormOf cov' x (X x) (Y x) := by
  change S.secondFundFormOf cov' x (X x) (f x • Y x) = _
  rw [map_smul]

/-- Perturbation of `S.ambientCovDeriv` under `cov'.addOneForm A`. -/
theorem ambientCovDeriv_addOneForm_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _))
    (A : Π z : M', TangentSpace I' z →L[ℝ] TangentSpace I' z →L[ℝ] TangentSpace I' z)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    S.ambientCovDeriv (cov'.addOneForm A) Y x u =
      S.ambientCovDeriv cov' Y x u +
        A (ι x) (mfderiv I I' ι x (Y x)) (mfderiv I I' ι x u) := by
  have h' : S.ambientCovDeriv (cov'.addOneForm A) Y x u - S.ambientCovDeriv cov' Y x u =
      A (ι x) (mfderiv I I' ι x (Y x)) (mfderiv I I' ι x u) :=
    S.pullback_addOneForm_apply cov' A (S.mdifferentiableAt_pushforward hY) u
  rw [sub_eq_iff_eq_add, add_comm] at h'; exact h'

/-- Perturbation of `S.inducedConnection` under `cov'.addOneForm A`. -/
theorem inducedConnection_addOneForm_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _))
    (A : Π z : M', TangentSpace I' z →L[ℝ] TangentSpace I' z →L[ℝ] TangentSpace I' z)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    S.inducedConnection (cov'.addOneForm A) Y x u =
      S.inducedConnection cov' Y x u +
        S.tanProj x (A (ι x) (mfderiv I I' ι x (Y x)) (mfderiv I I' ι x u)) := by
  rw [S.inducedConnection_apply, S.ambientCovDeriv_addOneForm_apply cov' A hY u, map_add,
    S.inducedConnection_apply]

/-- Perturbation of `S.secondFundFormOf` under `cov'.addOneForm A`. -/
theorem secondFundFormOf_addOneForm_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _))
    (A : Π z : M', TangentSpace I' z →L[ℝ] TangentSpace I' z →L[ℝ] TangentSpace I' z)
    (x : M) (u v : TangentSpace I x) :
    S.secondFundFormOf (cov'.addOneForm A) x u v =
      S.secondFundFormOf cov' x u v +
        S.normProj x (A (ι x) (mfderiv I I' ι x v) (mfderiv I I' ι x u)) := by
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hv : MDiffAt (T% (FiberBundle.extend E v)) x := mdifferentiableAt_extend I E v
  rw [S.secondFundFormOf_apply_eq_extend, S.ambientCovDeriv_addOneForm_apply cov' A hv u,
    map_add, S.secondFundFormOf_apply_eq_extend, FiberBundle.extend_apply_self]

/-- **Comparison of Gauss decompositions** for `cov'.addOneForm A` and `cov'`. -/
theorem gauss_addOneForm_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    (cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _))
    (A : Π z : M', TangentSpace I' z →L[ℝ] TangentSpace I' z →L[ℝ] TangentSpace I' z)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    mfderiv I I' ι x (S.inducedConnection (cov'.addOneForm A) Y x u) +
        S.secondFundFormOf (cov'.addOneForm A) x u (Y x) =
      mfderiv I I' ι x (S.inducedConnection cov' Y x u) +
        S.secondFundFormOf cov' x u (Y x) +
        A (ι x) (mfderiv I I' ι x (Y x)) (mfderiv I I' ι x u) := by
  rw [← S.ambientCovDeriv_eq_inducedConnection_add_secondFundFormOf (cov'.addOneForm A) hY u,
    ← S.ambientCovDeriv_eq_inducedConnection_add_secondFundFormOf cov' hY u,
    S.ambientCovDeriv_addOneForm_apply cov' A hY u]

end Projections

end SemiRiemannianSubmanifold

end SubmanifoldCarrier

end Papers.arxiv_1707_06815
