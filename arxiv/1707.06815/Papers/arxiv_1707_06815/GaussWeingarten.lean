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

public import Papers.arxiv_1707_06815.SemiRiemannianSubmanifold

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Gauss–Weingarten Equations, Mean Curvature, and Extrinsic Submanifold Classes

Formalizes the Levi-Civita submanifold theorem, Gauss and Weingarten equations, shape operator
duality, mean curvature vector, extrinsic submanifold classes (`IsTotallyUmbilical`,
`IsTotallyGeodesic`, `IsMinimal`), and a concrete 2D Lorentzian submanifold witness in 3D
Minkowski space under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1707_06815.SemiRiemannianSubmanifold.mvfderiv_metric_pullback_eq`,
  `isMetricCompatible_inducedConnection`, `ambientCovDeriv_sub_comm_of_torsion_eq_zero`,
  `torsion_inducedConnection_eq_zero_of_torsion_eq_zero`,
  `secondFundFormOf_comm_of_torsion_eq_zero`: pullback metric product rule, metric compatibility,
  and torsion-freeness of the induced connection.
- `SemiRiemannianSubmanifold.secondFundForm`, `isLeviCivitaConnection_inducedConnection`,
  `inducedConnection_leviCivita_apply`, `gauss_formula`, `secondFundForm_comm`: fundamental
  submanifold Levi-Civita theorem, Gauss formula, and symmetry of the second fundamental form.
- `SemiRiemannianSubmanifold.shapeOp`, `normalCovDeriv`, `weingarten_formula`,
  `metric_secondFundForm_eq_shapeOp`, `metric_shapeOp_comm`: shape operator, normal connection,
  Weingarten formula, and shape-operator duality.
- `SemiRiemannianSubmanifold.meanCurvatureVec`, `meanCurvatureVec_eq_sum_pseudoOrthonormal`,
  `IsTotallyUmbilical`, `IsTotallyGeodesic`, `IsMinimal`,
  `isTotallyGeodesic_iff_isTotallyUmbilical_and_isMinimal`,
  `exists_lorentzian_semiRiemannianSubmanifold_witness`: mean curvature vector, extrinsic
  submanifold classes, and a 2D Lorentzian submanifold witness in 3D Minkowski space.

## Source correspondence

- `arXiv:1707.06815v1`, Section 2 (lines 276–318): Eqs. (2.17) (Gauss formula), (2.18) (Weingarten
  formula), (2.19) (shape-operator duality), (2.20) ($C^\infty$-linearity of $h$), and (2.21)
  (mean curvature vector, totally umbilical, totally geodesic, and minimal submanifolds).

## Formalization notes

- Section 2, line 310 (`arXiv:1707.06815v1`): the inline formula for the mean curvature vector
  prints $H = \frac{1}{m}\sum_{i=1}^m g(e_i, e_i)$ (omitting the factor $h(e_i, e_i)$), whereas
  Eq. (2.21) ($h(X, Y) = g(X, Y) H$) and Section 3 use the standard normal-valued
  semi-Riemannian mean curvature vector $H = \frac{1}{m}\sum_{i=1}^m g(e_i, e_i)\, h(e_i, e_i) =
  \frac{1}{m}\mathrm{tr}_{g_M}(h)$, formalized here as `SemiRiemannianSubmanifold.meanCurvatureVec`
  and `SemiRiemannianSubmanifold.meanCurvatureVec_eq_sum_pseudoOrthonormal`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1707_06815

section GaussWeingarten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

namespace SemiRiemannianSubmanifold

variable {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I') (M := M')}
variable {gM : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
variable {ι : M → M'}

private theorem mdifferentiableAt_metric_pullback_sections (S : SemiRiemannianSubmanifold g gM ι)
    {s t : Π y : M, ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) y} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
      (fun y ↦ TotalSpace.mk' E'
        (E := (S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) y (s y)) x)
    (ht : MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
      (fun y ↦ TotalSpace.mk' E'
        (E := (S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) y (t y)) x) :
    MDiffAt (fun y ↦ g (ι y) (s y) (t y)) x := by
  have hs_lift := ((Bundle.Pullback.contMDiff_lift S.smoothMap S.contMDiff_ι).mdifferentiable
    (by simp) ⟨x, s x⟩).comp x hs
  have ht_lift := ((Bundle.Pullback.contMDiff_lift S.smoothMap S.contMDiff_ι).mdifferentiable
    (by simp) ⟨x, t x⟩).comp x ht
  have hg_comp : MDifferentiableAt I (I'.prod 𝓘(ℝ, E' →L[ℝ] E' →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E' →L[ℝ] E' →L[ℝ] ℝ)
        (E := fun z : M' ↦ TangentSpace I' z →L[ℝ] TangentSpace I' z →L[ℝ] ℝ)
        (ι y) (g (ι y))) x :=
    (g.contMDiff.comp S.contMDiff_ι).mdifferentiable (by simp) x
  have hpair := MDifferentiableAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M' ℝ)
    (b := ι) hg_comp hs_lift ht_lift
  exact ((mdifferentiableAt_totalSpace I' _).mp hpair).2

/-- **Pullback metric product rule** for sections of `S.smoothMap *ᵖ TangentSpace I'` under any
`g`-compatible ambient connection `cov'`. -/
theorem mvfderiv_metric_pullback_eq [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    {cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _)}
    (hcov' : g.IsMetricCompatible cov')
    {s t : Π y : M, ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) y} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
      (fun y ↦ TotalSpace.mk' E'
        (E := (S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) y (s y)) x)
    (ht : MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
      (fun y ↦ TotalSpace.mk' E'
        (E := (S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) y (t y)) x)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ g (ι y) (s y) (t y)) x u =
      g (ι x) ((cov'.pullback I S.smoothMap) s x u) (t x) +
        g (ι x) (s x) ((cov'.pullback I S.smoothMap) t x u) := by
  have : IsManifold I' (1 + 1) M' := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E' (TangentSpace I' : M' → Type _) I' :=
    TangentBundle.contMDiffVectorBundle
  let V' := (S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)
  let pb := cov'.pullback I S.smoothMap
  let Δ : (Π y : M, V' y) → (Π y : M, V' y) → ℝ := fun a b ↦
    mvfderiv I (fun y ↦ g (ι y) (a y) (b y)) x u -
      g (ι x) (pb a x u) (b x) - g (ι x) (a x) (pb b x u)
  have hΔ_symm (a b : Π y : M, V' y) : Δ a b = Δ b a := by
    have hfun : (fun y ↦ g (ι y) (a y) (b y)) = fun y ↦ g (ι y) (b y) (a y) :=
      funext fun y ↦ g.apply_comm (ι y) (a y) (b y)
    dsimp only [Δ]
    rw [hfun, g.apply_comm (ι x) (pb a x u) (b x), g.apply_comm (ι x) (a x) (pb b x u)]; ring
  have hΔ_tens₁ : ∀ b : Π y : M, V' y,
      MDifferentiableAt I (I.prod 𝓘(ℝ, E')) (fun y ↦ TotalSpace.mk' E' (E := V') y (b y)) x →
      TensorialAt I E' (Δ · b) x := fun b hb ↦
    { smul := fun {f a} hf ha ↦ by
        have hgab := S.mdifferentiableAt_metric_pullback_sections ha hb
        have hfun : (fun y ↦ g (ι y) ((f • a) y) (b y)) = f • fun y ↦ g (ι y) (a y) (b y) :=
          funext fun y ↦ by
            let ay : TangentSpace I' (ι y) := a y; let by_ : TangentSpace I' (ι y) := b y
            change (g (ι y)) (f y • ay) by_ = f y * (g (ι y)) ay by_
            rw [map_smul, smul_apply, smul_eq_mul]
        dsimp only [Δ]
        rw [hfun, mvfderiv_smul hf hgab, pb.isCovariantDerivativeOnUniv.leibniz ha hf]
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
        let pbx : TangentSpace I' (ι x) := pb a x u
        let ax : TangentSpace I' (ι x) := a x
        let bx : TangentSpace I' (ι x) := b x
        let pbbx : TangentSpace I' (ι x) := pb b x u
        change f x * mvfderiv I (fun y ↦ g (ι y) (a y) (b y)) x u +
            (d% f x) u * g (ι x) ax bx -
          (g (ι x)) (f x • pbx + (d% f x) u • ax) bx - (g (ι x)) (f x • ax) pbbx = _
        rw [map_add, add_apply, map_smul, map_smul, map_smul, smul_apply, smul_apply, smul_apply,
          smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring
      add := fun {a₁ a₂} ha₁ ha₂ ↦ by
        have hg₁ := S.mdifferentiableAt_metric_pullback_sections ha₁ hb
        have hg₂ := S.mdifferentiableAt_metric_pullback_sections ha₂ hb
        have hfun : (fun y ↦ g (ι y) ((a₁ + a₂) y) (b y)) =
            (fun y ↦ g (ι y) (a₁ y) (b y)) + fun y ↦ g (ι y) (a₂ y) (b y) :=
          funext fun y ↦ by
            let a1y : TangentSpace I' (ι y) := a₁ y
            let a2y : TangentSpace I' (ι y) := a₂ y
            let by_ : TangentSpace I' (ι y) := b y
            change (g (ι y)) (a1y + a2y) by_ = (g (ι y)) a1y by_ + (g (ι y)) a2y by_
            rw [map_add, add_apply]
        dsimp only [Δ]
        rw [hfun, mvfderiv_add hg₁ hg₂, pb.isCovariantDerivativeOnUniv.add ha₁ ha₂]
        simp only [add_apply, Pi.add_apply]
        let p1 : TangentSpace I' (ι x) := pb a₁ x u
        let p2 : TangentSpace I' (ι x) := pb a₂ x u
        let x1 : TangentSpace I' (ι x) := a₁ x
        let x2 : TangentSpace I' (ι x) := a₂ x
        let bx : TangentSpace I' (ι x) := b x
        let pbb : TangentSpace I' (ι x) := pb b x u
        change mvfderiv I (fun y ↦ g (ι y) (a₁ y) (b y)) x u +
            mvfderiv I (fun y ↦ g (ι y) (a₂ y) (b y)) x u -
          (g (ι x)) (p1 + p2) bx - (g (ι x)) (x1 + x2) pbb = _
        rw [map_add, add_apply, map_add, add_apply]; ring }
  have hΔ_tens₂ : ∀ a : Π y : M, V' y,
      MDifferentiableAt I (I.prod 𝓘(ℝ, E')) (fun y ↦ TotalSpace.mk' E' (E := V') y (a y)) x →
      TensorialAt I E' (Δ a ·) x := fun a ha ↦
    { smul := fun {f b} hf hb ↦ by rw [hΔ_symm a (f • b), (hΔ_tens₁ a ha).smul hf hb, hΔ_symm a b]
      add := fun {b₁ b₂} hb₁ hb₂ ↦ by
        rw [hΔ_symm a (b₁ + b₂), (hΔ_tens₁ a ha).add hb₁ hb₂, hΔ_symm a b₁, hΔ_symm a b₂] }
  let σ : Π z : M', TangentSpace I' z := FiberBundle.extend E' (s x : TangentSpace I' (ι x))
  let τ : Π z : M', TangentSpace I' z := FiberBundle.extend E' (t x : TangentSpace I' (ι x))
  have hσ : MDiffAt (T% σ) (ι x) := FiberBundle.mdifferentiableAt_extend I' E' _
  have hτ : MDiffAt (T% τ) (ι x) := FiberBundle.mdifferentiableAt_extend I' E' _
  let σ_pb : Π y : M, V' y := fun y ↦ σ (S.smoothMap y)
  let τ_pb : Π y : M, V' y := fun y ↦ τ (S.smoothMap y)
  have hσ_pb : MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
      (fun y ↦ TotalSpace.mk' E' (E := V') y (σ_pb y)) x := by
    rw [mdifferentiableAt_section]
    exact ((mdifferentiableAt_section (IB := I') (F := E') (s := σ)).mp hσ).comp x
      (S.mdifferentiableAt x)
  have hτ_pb : MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
      (fun y ↦ TotalSpace.mk' E' (E := V') y (τ_pb y)) x := by
    rw [mdifferentiableAt_section]
    exact ((mdifferentiableAt_section (IB := I') (F := E') (s := τ)).mp hτ).comp x
      (S.mdifferentiableAt x)
  have hs_eq : s x = σ_pb x :=
    (FiberBundle.extend_apply_self (B := M') (E := TangentSpace I') E'
      (s x : TangentSpace I' (ι x))).symm
  have ht_eq : t x = τ_pb x :=
    (FiberBundle.extend_apply_self (B := M') (E := TangentSpace I') E'
      (t x : TangentSpace I' (ι x))).symm
  have hpt : Δ s t = Δ σ_pb τ_pb :=
    TensorialAt.pointwise₂ hΔ_tens₁ hΔ_tens₂ hs hσ_pb ht hτ_pb hs_eq ht_eq
  have hzero : Δ σ_pb τ_pb = 0 := by
    dsimp only [Δ, pb, σ_pb, τ_pb]
    have hcomp : mvfderiv I (fun y ↦ g (ι y) (σ (ι y)) (τ (ι y))) x u =
        mvfderiv I' (fun z ↦ g z (σ z) (τ z)) (ι x) (mfderiv I I' ι x u) :=
      mvfderiv_comp_apply x (g.mdifferentiableAt_apply hσ hτ) (S.mdifferentiableAt x) u
    have hc1 : ((cov'.pullback I S.smoothMap) (fun y ↦ σ (S.smoothMap y)) x u :
        TangentSpace I' (ι x)) = cov' σ (ι x) (mfderiv I I' ι x u) :=
      CovariantDerivative.pullback_comp_apply cov' S.smoothMap (S.mdifferentiableAt x) hσ u
    have hc2 : ((cov'.pullback I S.smoothMap) (fun y ↦ τ (S.smoothMap y)) x u :
        TangentSpace I' (ι x)) = cov' τ (ι x) (mfderiv I I' ι x u) :=
      CovariantDerivative.pullback_comp_apply cov' S.smoothMap (S.mdifferentiableAt x) hτ u
    change mvfderiv I (fun y ↦ g (ι y) (σ (ι y)) (τ (ι y))) x u -
        g (ι x) ((cov'.pullback I S.smoothMap) (fun y ↦ σ (S.smoothMap y)) x u) (τ (ι x)) -
        g (ι x) (σ (ι x)) ((cov'.pullback I S.smoothMap) (fun y ↦ τ (S.smoothMap y)) x u) = 0
    rw [hcomp, hc1, hc2, hcov'.mvfderiv_eq hσ hτ (mfderiv I I' ι x u)]; ring
  rw [hzero] at hpt; dsimp only [Δ, pb] at hpt; linarith

/-- Any `g`-compatible ambient connection `cov'` induces a `gM`-compatible connection on `M`
(applying both to Levi-Civita and quarter-symmetric metric connections). -/
theorem isMetricCompatible_inducedConnection [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    {cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _)}
    (hcov' : g.IsMetricCompatible cov') :
    gM.IsMetricCompatible (S.inducedConnection cov') := by
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.isMetricCompatible_def]
  intro x Y Z hY hZ u
  have hfun : (fun y ↦ gM y (Y y) (Z y)) =
      fun y ↦ g (ι y) (S.pushforward Y y) (S.pushforward Z y) :=
    funext fun y ↦ S.metric_pullback y (Y y) (Z y)
  rw [hfun, S.mvfderiv_metric_pullback_eq hcov'
    (S.mdifferentiableAt_pushforward hY) (S.mdifferentiableAt_pushforward hZ) u]
  change g (ι x) (S.ambientCovDeriv cov' Y x u) (mfderiv I I' ι x (Z x)) +
      g (ι x) (mfderiv I I' ι x (Y x)) (S.ambientCovDeriv cov' Z x u) = _
  rw [← S.metric_tanProj, ← S.metric_tanProj_left, S.inducedConnection_apply,
    S.inducedConnection_apply]

/-- For a torsion-free ambient connection `cov'`, the antisymmetrized ambient covariant derivative
of pushed-forward vector fields equals the pushed-forward manifold Lie bracket:
`S.ambientCovDeriv cov' Y x (X x) - S.ambientCovDeriv cov' X x (Y x) = dι_x([X, Y]_x)`. -/
theorem ambientCovDeriv_sub_comm_of_torsion_eq_zero
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (S : SemiRiemannianSubmanifold g gM ι)
    {cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _)}
    (hcov' : cov'.torsion = 0) {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    S.ambientCovDeriv cov' Y x (X x) - S.ambientCovDeriv cov' X x (Y x) =
      mfderiv I I' ι x (mlieBracket I X Y x) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I' (minSmoothness ℝ 2) M' := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I' 1 M' := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I' (1 + 1) M' := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E' (TangentSpace I' : M' → Type _) I' :=
    TangentBundle.contMDiffVectorBundle
  set eN := trivializationAt E' (TangentSpace I') (ι x)
  have hmem_chart : ι x ∈ (chartAt H' (ι x)).source := mem_chart_source H' (ι x)
  have hmem_base : ι x ∈ eN.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E' (TangentSpace I') (ι x)
  have hmem_ext : ι x ∈ (extChartAt I' (ι x)).source := by rwa [extChartAt_source]
  let ψ : M → E' := extChartAt I' (ι x) ∘ S.smoothMap
  have hψ : ContMDiffAt I 𝓘(ℝ, E') 2 ψ x :=
    (contMDiffAt_extChartAt' (I := I') (n := 2) hmem_chart).comp x
      ((S.contMDiff_ι.of_le (by simp)).contMDiffAt)
  have h_eq : ∀ᶠ y in 𝓝 x, ∀ w : TangentSpace I y,
      eN.continuousLinearMapAt ℝ (S.smoothMap y) (mfderiv I I' S.smoothMap y w) =
        mvfderiv I ψ y w := by
    filter_upwards [(S.contMDiff_ι.continuous.continuousAt).preimage_mem_nhds
      ((chartAt H' (ι x)).open_source.mem_nhds hmem_chart)] with y hy w
    change (trivializationAt E' (TangentSpace I') (ι x)).continuousLinearMapAt ℝ (ι y)
      (mfderiv I I' ι y w) = mvfderiv I ψ y w
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hy]
    exact (mfderiv_comp_apply y (mdifferentiableAt_extChartAt hy) (S.mdifferentiableAt y) w).symm
  have h_evY : (fun y ↦ eN.continuousLinearMapAt ℝ (S.smoothMap y) (S.pushforward Y y)) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv I ψ y (Y y) := h_eq.mono fun y hy ↦ hy (Y y)
  have h_evX : (fun y ↦ eN.continuousLinearMapAt ℝ (S.smoothMap y) (S.pushforward X y)) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv I ψ y (X y) := h_eq.mono fun y hy ↦ hy (X y)
  have hlie := mvfderiv_mlieBracket hψ (by simp) hX hY
  have htor : cov'.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov').2 hcov'
  have hcomm := TauCeti.Manifold.christoffelMap_comm htor (Module.finBasis ℝ E')
    (x := S.smoothMap x) (ι x) hmem_ext (mvfderiv I ψ x (Y x)) (mvfderiv I ψ x (X x))
  apply (eN.continuousLinearEquivAt ℝ (ι x) hmem_base).injective
  let a : TangentSpace I' (ι x) := S.ambientCovDeriv cov' Y x (X x)
  let b : TangentSpace I' (ι x) := S.ambientCovDeriv cov' X x (Y x)
  change eN.continuousLinearEquivAt ℝ (ι x) hmem_base (a - b) =
    eN.continuousLinearEquivAt ℝ (ι x) hmem_base (mfderiv I I' ι x (mlieBracket I X Y x))
  rw [map_sub]
  simp only [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hmem_base]
  have hYpb := CovariantDerivative.continuousLinearMapAt_pullback_tangentSpace_apply cov'
    S.smoothMap eN hmem_base (S.mdifferentiableAt x) (S.mdifferentiableAt_pushforward hY) (X x)
  have hXpb := CovariantDerivative.continuousLinearMapAt_pullback_tangentSpace_apply cov'
    S.smoothMap eN hmem_base (S.mdifferentiableAt x) (S.mdifferentiableAt_pushforward hX) (Y x)
  have h_a : eN.continuousLinearMapAt ℝ (ι x) a =
      eN.continuousLinearMapAt ℝ (S.smoothMap x)
        ((cov'.pullback I S.smoothMap) (S.pushforward Y) x (X x)) := rfl
  have h_b : eN.continuousLinearMapAt ℝ (ι x) b =
      eN.continuousLinearMapAt ℝ (S.smoothMap x)
        ((cov'.pullback I S.smoothMap) (S.pushforward X) x (Y x)) := rfl
  rw [h_a, h_b, hYpb, hXpb, h_evY.mvfderiv_eq, h_evX.mvfderiv_eq,
    show eN.continuousLinearMapAt ℝ (S.smoothMap x) (S.pushforward Y x) = mvfderiv I ψ x (Y x) from
      h_eq.self_of_nhds (Y x),
    show eN.continuousLinearMapAt ℝ (S.smoothMap x) (S.pushforward X x) = mvfderiv I ψ x (X x) from
      h_eq.self_of_nhds (X x),
    show eN.continuousLinearMapAt ℝ (S.smoothMap x) (mfderiv I I' S.smoothMap x (X x)) =
      mvfderiv I ψ x (X x) from h_eq.self_of_nhds (X x),
    show eN.continuousLinearMapAt ℝ (S.smoothMap x) (mfderiv I I' S.smoothMap x (Y x)) =
      mvfderiv I ψ x (Y x) from h_eq.self_of_nhds (Y x),
    show eN.continuousLinearMapAt ℝ (ι x) (mfderiv I I' ι x (mlieBracket I X Y x)) =
      mvfderiv I ψ x (mlieBracket I X Y x) from h_eq.self_of_nhds (mlieBracket I X Y x),
    hcomm, hlie]
  abel

/-- If `cov'` is torsion-free, then `S.inducedConnection cov'` is torsion-free. -/
theorem torsion_inducedConnection_eq_zero_of_torsion_eq_zero
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (S : SemiRiemannianSubmanifold g gM ι)
    {cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _)}
    (hcov' : cov'.torsion = 0) :
    (S.inducedConnection cov').torsion = 0 := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  rw [CovariantDerivative.torsion_eq_zero_iff]
  intro X Y x hX hY
  have h := congrArg (S.tanProj x) (S.ambientCovDeriv_sub_comm_of_torsion_eq_zero hcov' hX hY)
  simpa only [map_sub, S.tanProj_mfderiv, S.inducedConnection_apply] using h

/-- If `cov'` is torsion-free, then `S.secondFundFormOf cov'` is symmetric in its two tangent
arguments. -/
theorem secondFundFormOf_comm_of_torsion_eq_zero
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (S : SemiRiemannianSubmanifold g gM ι)
    {cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _)}
    (hcov' : cov'.torsion = 0) (x : M) (u v : TangentSpace I x) :
    S.secondFundFormOf cov' x u v = S.secondFundFormOf cov' x v u := by
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let X := FiberBundle.extend E u; let Y := FiberBundle.extend E v
  have hX : MDiffAt (T% X) x := FiberBundle.mdifferentiableAt_extend I E u
  have hY : MDiffAt (T% Y) x := FiberBundle.mdifferentiableAt_extend I E v
  have h := congrArg (S.normProj x) (S.ambientCovDeriv_sub_comm_of_torsion_eq_zero hcov' hX hY)
  rw [map_sub, S.normProj_mfderiv, S.normProj_ambientCovDeriv_eq_secondFundFormOf cov' hY (X x),
    S.normProj_ambientCovDeriv_eq_secondFundFormOf cov' hX (Y x), sub_eq_zero] at h
  have hXx : X x = u := FiberBundle.extend_apply_self E u
  have hYx : Y x = v := FiberBundle.extend_apply_self E v
  rwa [hXx, hYx] at h

/-- **The second fundamental form** $h$ of the semi-Riemannian submanifold with respect to the
ambient Levi-Civita connection `g.leviCivitaConnection`. -/
def secondFundForm [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I' (ι x) :=
  S.secondFundFormOf g.leviCivitaConnection x

theorem secondFundForm_def [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι) (x : M) :
    S.secondFundForm x = S.secondFundFormOf g.leviCivitaConnection x := by rfl

theorem secondFundForm_mem_normalSubspace [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι) (x : M) (u v : TangentSpace I x) :
    S.secondFundForm x u v ∈ S.normalSubspace x :=
  S.secondFundFormOf_mem_normalSubspace g.leviCivitaConnection x u v

/-- **Fundamental Submanifold Levi-Civita Theorem**: the tangential projection of the ambient
Levi-Civita connection `g.leviCivitaConnection` is a Levi-Civita connection for `gM`. -/
theorem isLeviCivitaConnection_inducedConnection [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι) :
    gM.IsLeviCivitaConnection (S.inducedConnection g.leviCivitaConnection) where
  isMetricCompatible :=
    S.isMetricCompatible_inducedConnection
      g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  torsion :=
    S.torsion_inducedConnection_eq_zero_of_torsion_eq_zero
      g.isLeviCivitaConnection_leviCivitaConnection.torsion

/-- Identification of `S.inducedConnection g.leviCivitaConnection` with
`gM.leviCivitaConnection`. -/
theorem inducedConnection_leviCivita_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    S.inducedConnection g.leviCivitaConnection Y x u = gM.leviCivitaConnection Y x u :=
  S.isLeviCivitaConnection_inducedConnection.uniqueness
    gM.isLeviCivitaConnection_leviCivitaConnection hY u

/-- **Gauss formula** for semi-Riemannian submanifolds: for any vector field `Y` differentiable at
`x` and `u : TangentSpace I x`, `S.ambientCovDeriv g.leviCivitaConnection Y x u` decomposes as
`mfderiv I I' ι x (gM.leviCivitaConnection Y x u) + S.secondFundForm x u (Y x)`. -/
theorem gauss_formula [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    S.ambientCovDeriv g.leviCivitaConnection Y x u =
      mfderiv I I' ι x (gM.leviCivitaConnection Y x u) + S.secondFundForm x u (Y x) := by
  rw [S.ambientCovDeriv_eq_inducedConnection_add_secondFundFormOf g.leviCivitaConnection hY u,
    S.inducedConnection_leviCivita_apply hY u, S.secondFundForm_def]

/-- **Symmetry of the second fundamental form** $h(u, v) = h(v, u)$. -/
theorem secondFundForm_comm [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι) (x : M) (u v : TangentSpace I x) :
    S.secondFundForm x u v = S.secondFundForm x v u :=
  S.secondFundFormOf_comm_of_torsion_eq_zero
    g.isLeviCivitaConnection_leviCivitaConnection.torsion x u v

theorem secondFundForm_smul_left [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    (f : M → ℝ) (X Y : Π y : M, TangentSpace I y) (x : M) :
    S.secondFundForm x ((f • X) x) (Y x) = f x • S.secondFundForm x (X x) (Y x) :=
  S.secondFundFormOf_smul_left g.leviCivitaConnection f X Y x

theorem secondFundForm_smul_right [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    (f : M → ℝ) (X Y : Π y : M, TangentSpace I y) (x : M) :
    S.secondFundForm x (X x) ((f • Y) x) = f x • S.secondFundForm x (X x) (Y x) :=
  S.secondFundFormOf_smul_right g.leviCivitaConnection f X Y x

/-! #### Shape operator $A_V$, normal connection $\nabla^\perp$, and Weingarten formula -/

/-- The **shape operator** $A_V$ associated with a section `V` of `S.smoothMap *ᵖ TangentSpace I'`,
defined as the negative tangential projection of
`(g.leviCivitaConnection.pullback I S.smoothMap) V`. -/
def shapeOp [FiniteDimensional ℝ E'] (S : SemiRiemannianSubmanifold g gM ι)
    (V : Π x : M, ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  -((S.tanProj x).comp ((g.leviCivitaConnection.pullback I S.smoothMap) V x))

theorem shapeOp_def [FiniteDimensional ℝ E'] (S : SemiRiemannianSubmanifold g gM ι)
    (V : Π x : M, ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) x) (x : M) :
    S.shapeOp V x =
      -((S.tanProj x).comp ((g.leviCivitaConnection.pullback I S.smoothMap) V x)) := by
  rfl

@[simp, grind =]
theorem shapeOp_apply [FiniteDimensional ℝ E'] (S : SemiRiemannianSubmanifold g gM ι)
    (V : Π x : M, ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) x)
    (x : M) (u : TangentSpace I x) :
    S.shapeOp V x u =
      -(S.tanProj x ((g.leviCivitaConnection.pullback I S.smoothMap) V x u)) := by rfl

/-- The **normal covariant derivative** $\nabla^\perp_u V$ of a section `V` along `ι`. -/
def normalCovDeriv [FiniteDimensional ℝ E'] (S : SemiRiemannianSubmanifold g gM ι)
    (V : Π x : M, ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I' (ι x) :=
  (S.normProj x).comp ((g.leviCivitaConnection.pullback I S.smoothMap) V x)

theorem normalCovDeriv_def [FiniteDimensional ℝ E'] (S : SemiRiemannianSubmanifold g gM ι)
    (V : Π x : M, ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) x) (x : M) :
    S.normalCovDeriv V x =
      (S.normProj x).comp ((g.leviCivitaConnection.pullback I S.smoothMap) V x) := by rfl

@[simp, grind =]
theorem normalCovDeriv_apply [FiniteDimensional ℝ E'] (S : SemiRiemannianSubmanifold g gM ι)
    (V : Π x : M, ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) x)
    (x : M) (u : TangentSpace I x) :
    S.normalCovDeriv V x u =
      S.normProj x ((g.leviCivitaConnection.pullback I S.smoothMap) V x u) := by rfl

theorem normalCovDeriv_mem_normalSubspace [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    (V : Π x : M, ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) x)
    (x : M) (u : TangentSpace I x) :
    S.normalCovDeriv V x u ∈ S.normalSubspace x :=
  S.normProj_mem_normalSubspace x _

/-- **Weingarten formula**: for any section `V` of `S.smoothMap *ᵖ TangentSpace I'`,
`(g.leviCivitaConnection.pullback I S.smoothMap) V x u = -dι_x(A_V u) + ∇^\perp_u V`. -/
theorem weingarten_formula [FiniteDimensional ℝ E'] (S : SemiRiemannianSubmanifold g gM ι)
    (V : Π x : M, ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) x)
    (x : M) (u : TangentSpace I x) :
    (g.leviCivitaConnection.pullback I S.smoothMap) V x u =
      -mfderiv I I' ι x (S.shapeOp V x u) + S.normalCovDeriv V x u := by
  rw [S.shapeOp_apply, S.normalCovDeriv_apply, map_neg, neg_neg]
  exact (S.mfderiv_tanProj_add_normProj x
    ((g.leviCivitaConnection.pullback I S.smoothMap) V x u)).symm

/-- **Shape-operator duality**: for a normal vector field `V` along `ι` differentiable at `x`,
`g (ι x) (h(u, v)) (V x) = gM x (A_V u) v`. -/
theorem metric_secondFundForm_eq_shapeOp [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    {V : Π y : M, ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) y} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
      (fun y ↦ TotalSpace.mk' E'
        (E := (S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) y (V y)) x)
    (hVn : ∀ y, V y ∈ S.normalSubspace y) (u v : TangentSpace I x) :
    g (ι x) (S.secondFundForm x u v) (V x) = gM x (S.shapeOp V x u) v := by
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let Y := FiberBundle.extend E v
  have hY : MDiffAt (T% Y) x := FiberBundle.mdifferentiableAt_extend I E v
  have hzero_fun : (fun y ↦ g (ι y) (S.pushforward Y y) (V y)) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ hVn y (Y y)
  have hprod := S.mvfderiv_metric_pullback_eq
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    (S.mdifferentiableAt_pushforward hY) hV u
  rw [hzero_fun, mvfderiv_const, zero_apply] at hprod
  have hYx : Y x = v := FiberBundle.extend_apply_self E v
  let vx : TangentSpace I' (ι x) := V x
  let pbvx : TangentSpace I' (ι x) := (g.leviCivitaConnection.pullback I S.smoothMap) V x u
  have h0 : 0 = g (ι x) (S.ambientCovDeriv g.leviCivitaConnection Y x u) vx +
      g (ι x) (mfderiv I I' ι x (Y x)) pbvx := hprod
  rw [S.gauss_formula hY u, hYx, map_add, add_apply] at h0
  have htan0 : (g (ι x)) (mfderiv I I' ι x (gM.leviCivitaConnection Y x u)) vx = 0 :=
    hVn x (gM.leviCivitaConnection Y x u)
  rw [htan0, zero_add] at h0
  have htp : g (ι x) (mfderiv I I' ι x v) pbvx = gM x v (S.tanProj x pbvx) :=
    (S.metric_tanProj_left x v pbvx).symm
  rw [htp, gM.apply_comm x v] at h0
  change g (ι x) (S.secondFundForm x u v) vx = gM x (S.shapeOp V x u) v
  rw [S.shapeOp_apply, map_neg, neg_apply]
  change g (ι x) (S.secondFundForm x u v) vx = -(gM x (S.tanProj x pbvx) v)
  linarith

/-- Self-adjointness of `S.shapeOp V x` with respect to `gM x` for a differentiable normal field
`V`. -/
theorem metric_shapeOp_comm [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι)
    {V : Π y : M, ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) y} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
      (fun y ↦ TotalSpace.mk' E'
        (E := (S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) y (V y)) x)
    (hVn : ∀ y, V y ∈ S.normalSubspace y) (u v : TangentSpace I x) :
    gM x (S.shapeOp V x u) v = gM x u (S.shapeOp V x v) := by
  rw [← S.metric_secondFundForm_eq_shapeOp hV hVn u v, gM.apply_comm x u,
    ← S.metric_secondFundForm_eq_shapeOp hV hVn v u, S.secondFundForm_comm]

/-! ### 2. Mean Curvature Vector and Extrinsic Submanifold Classes -/

/-- The **mean curvature vector** $H = \frac{1}{m}\mathrm{tr}_{g_M}(h)$ at `x : M`, defined
basis-freely via `LinearMap.BilinForm.metricContract`. -/
def meanCurvatureVec [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι) (x : M) :
    TangentSpace I' (ι x) :=
  ((Module.finrank ℝ E : ℝ))⁻¹ •
    (gM x).toBilinForm.metricContract (gM.nondegenerate x) (S.secondFundForm x).toLinearMap₁₂

theorem meanCurvatureVec_def [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι) (x : M) :
    S.meanCurvatureVec x =
      ((Module.finrank ℝ E : ℝ))⁻¹ •
        (gM x).toBilinForm.metricContract (gM.nondegenerate x)
          (S.secondFundForm x).toLinearMap₁₂ := by rfl

/-- The mean curvature vector lies in `S.normalSubspace x` at every point `x : M`. -/
theorem meanCurvatureVec_mem_normalSubspace [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι) (x : M) :
    S.meanCurvatureVec x ∈ S.normalSubspace x := by
  rw [S.meanCurvatureVec_def,
    LinearMap.BilinForm.metricContract_eq_sum_dualBasis _ (gM.nondegenerate x) _
      (Module.finBasis ℝ (TangentSpace I x))]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
    S.secondFundForm_mem_normalSubspace x _ _)

/-- **Pseudo-orthonormal frame formula for the mean curvature vector**: in any pseudo-orthonormal
basis `b` of `TangentSpace I x` (`gM x (b i) (b j) = if i = j then ε i else 0`, `ε i ^ 2 = 1`),
`S.meanCurvatureVec x` equals
`(finrank ℝ E)⁻¹ • ∑ i, gM x (b i) (b i) • S.secondFundForm x (b i) (b i)`. -/
theorem meanCurvatureVec_eq_sum_pseudoOrthonormal [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι) {ι_b : Type*} [Fintype ι_b] [DecidableEq ι_b] (x : M)
    (b : Module.Basis ι_b ℝ (TangentSpace I x)) (ε : ι_b → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, gM x (b i) (b j) = if i = j then ε i else 0) :
    S.meanCurvatureVec x =
      ((Module.finrank ℝ E : ℝ))⁻¹ •
        ∑ i, gM x (b i) (b i) • S.secondFundForm x (b i) (b i) := by
  rw [S.meanCurvatureVec_def,
    LinearMap.BilinForm.metricContract_eq_sum_pseudoOrthonormal (gM x).toBilinForm
      (gM.nondegenerate x) (S.secondFundForm x).toLinearMap₁₂ b ε hε
      (fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j)]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiag : gM x (b i) (b i) = ε i := by simpa using hb i i
  rw [hdiag]; rfl

/-- A semi-Riemannian submanifold is **totally umbilical** if $h(u, v) = g_M(u, v)\, H$ for all
`x : M` and `u, v : TangentSpace I x`. -/
@[expose] def IsTotallyUmbilical [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), S.secondFundForm x u v = gM x u v • S.meanCurvatureVec x

theorem isTotallyUmbilical_def [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι) :
    S.IsTotallyUmbilical ↔
      ∀ (x : M) (u v : TangentSpace I x),
        S.secondFundForm x u v = gM x u v • S.meanCurvatureVec x := Iff.rfl
@[simp, grind =] theorem isTotallyUmbilical_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι) :
    S.IsTotallyUmbilical ↔
      ∀ (x : M) (u v : TangentSpace I x),
        S.secondFundForm x u v = gM x u v • S.meanCurvatureVec x := Iff.rfl

/-- A semi-Riemannian submanifold is **totally geodesic** if its second fundamental form $h$
vanishes identically. -/
@[expose] def IsTotallyGeodesic [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), S.secondFundForm x u v = 0

theorem isTotallyGeodesic_def [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι) :
    S.IsTotallyGeodesic ↔ ∀ (x : M) (u v : TangentSpace I x), S.secondFundForm x u v = 0 :=
  Iff.rfl
@[simp, grind =] theorem isTotallyGeodesic_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι) :
    S.IsTotallyGeodesic ↔ ∀ (x : M) (u v : TangentSpace I x), S.secondFundForm x u v = 0 :=
  Iff.rfl

/-- A semi-Riemannian submanifold is **minimal** if its mean curvature vector $H$ vanishes
identically. -/
@[expose] def IsMinimal [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι) : Prop :=
  ∀ x : M, S.meanCurvatureVec x = 0

theorem isMinimal_def [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι) :
    S.IsMinimal ↔ ∀ x : M, S.meanCurvatureVec x = 0 := Iff.rfl
@[simp, grind =] theorem isMinimal_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (S : SemiRiemannianSubmanifold g gM ι) :
    S.IsMinimal ↔ ∀ x : M, S.meanCurvatureVec x = 0 := Iff.rfl

/-- Every totally geodesic semi-Riemannian submanifold is minimal. -/
theorem IsTotallyGeodesic.isMinimal [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {S : SemiRiemannianSubmanifold g gM ι} (h : S.IsTotallyGeodesic) : S.IsMinimal := by
  intro x
  rw [S.meanCurvatureVec_def,
    LinearMap.BilinForm.metricContract_eq_sum_dualBasis _ (gM.nondegenerate x) _
      (Module.finBasis ℝ (TangentSpace I x))]
  simp [ContinuousLinearMap.toLinearMap₁₂_apply, h x]

/-- Every totally geodesic semi-Riemannian submanifold is totally umbilical. -/
theorem IsTotallyGeodesic.isTotallyUmbilical [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {S : SemiRiemannianSubmanifold g gM ι} (h : S.IsTotallyGeodesic) : S.IsTotallyUmbilical := by
  intro x u v; rw [h x u v, h.isMinimal x, smul_zero]

/-- A semi-Riemannian submanifold is totally geodesic if and only if it is both totally umbilical
and minimal. -/
theorem isTotallyGeodesic_iff_isTotallyUmbilical_and_isMinimal
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (S : SemiRiemannianSubmanifold g gM ι) :
    S.IsTotallyGeodesic ↔ S.IsTotallyUmbilical ∧ S.IsMinimal := by
  refine ⟨fun h ↦ ⟨h.isTotallyUmbilical, h.isMinimal⟩, fun ⟨hu, hm⟩ x u v ↦ ?_⟩
  rw [hu x u v, hm x, smul_zero]

end SemiRiemannianSubmanifold

end GaussWeingarten

/-! ### 3. Lorentzian Submanifold Non-Vacuity Witness in 3D Minkowski Space -/

section LorentzianWitness

private def projE2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i

private def minkowskiPlaneMap : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (projE2 0).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ 0) +
    (projE2 1).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ 2)

private lemma minkowskiPlaneMap_apply (p : EuclideanSpace ℝ (Fin 2)) :
    minkowskiPlaneMap p = p 0 • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
      p 1 • EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
  simp only [minkowskiPlaneMap, add_apply, ContinuousLinearMap.smulRight_apply, projE2,
    EuclideanSpace.proj]; rfl

private def minkowskiBilin2CLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (projE2 0).smulRight (projE2 0) - (projE2 1).smulRight (projE2 1)

private lemma minkowskiBilin2CLM_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    minkowskiBilin2CLM u v = u 0 * v 0 - u 1 * v 1 := by
  simp only [minkowskiBilin2CLM, sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul, projE2, EuclideanSpace.proj]; rfl

private lemma minkowskiBilin2_nondegenerate : minkowskiBilin2CLM.toBilinForm.Nondegenerate := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hsep : ∀ u : EuclideanSpace ℝ (Fin 2), (∀ v, minkowskiBilin2CLM u v = 0) → u = 0 := by
    intro u hu; ext i; have hi := hu (b i)
    fin_cases i
    · simpa [b, minkowskiBilin2CLM_apply] using hi
    · have h1 : -(u 1) = 0 := by simpa [b, minkowskiBilin2CLM_apply] using hi
      have : u 1 = 0 := by linarith
      simpa using this
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply] at hv
    have hcomm : minkowskiBilin2CLM v u = minkowskiBilin2CLM u v := by
      simp only [minkowskiBilin2CLM_apply]; ring
    rw [hcomm]; exact hv u⟩

private def minkowskiMetric2 :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := EuclideanSpace ℝ (Fin 2)) where
  toContMDiffSection :=
    ⟨fun _ ↦ minkowskiBilin2CLM, by
      refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
        (F₁ := EuclideanSpace ℝ (Fin 2)) (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (F₂ := EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (W := fun x ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ)
        (c := fun _ ↦ minkowskiBilin2CLM) fun a x _ hx₂ ↦ ?_
      ext u v
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space]
      let u' : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x := u
      let L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ := minkowskiBilin2CLM u'
      change ((trivializationAt (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (fun y ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y →L[ℝ] ℝ) a).continuousLinearMapAt
        ℝ x L) v = _
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
      dsimp only; rw [hom_trivializationAt_apply]
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]; rfl⟩
  symm _ := ⟨fun u v ↦ by
    let u' : EuclideanSpace ℝ (Fin 2) := u; let v' : EuclideanSpace ℝ (Fin 2) := v
    change minkowskiBilin2CLM u' v' = minkowskiBilin2CLM v' u'
    simp only [minkowskiBilin2CLM_apply]; ring⟩
  nondegenerate _ := minkowskiBilin2_nondegenerate

private lemma minkowskiMetric2_apply (x : EuclideanSpace ℝ (Fin 2))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    minkowskiMetric2 x u v = minkowskiBilin2CLM u v := rfl

/-- Concrete indefinite-signature benchmark witness: the Lorentzian timelike plane
`(x, t) ↦ (x, 0, t)` in 3-dimensional Minkowski space (`minkowskiMetric3`, signature `(+, +, -)`)
with its induced Lorentzian metric of signature `(+, -)` forms a totally geodesic, totally
umbilical, minimal `SemiRiemannianSubmanifold` with non-trivial spacelike and timelike tangent
vectors and 1-dimensional spacelike normal subspace. -/
theorem exists_lorentzian_semiRiemannianSubmanifold_witness :
    ∃ (gM : TauCeti.Manifold.ContMDiffNondegenerateMetric
          (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := EuclideanSpace ℝ (Fin 2)))
      (ι : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
      (S : SemiRiemannianSubmanifold TauCeti.Manifold.minkowskiMetric3 gM ι),
      (∃ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0, gM 0 u u > 0) ∧
      (∃ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0, gM 0 v v < 0) ∧
      (∃ n : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (ι 0),
        n ≠ 0 ∧ n ∈ S.normalSubspace 0) ∧
      S.IsTotallyGeodesic ∧ S.IsTotallyUmbilical ∧ S.IsMinimal := by
  let ι : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := minkowskiPlaneMap
  have hmf (x : EuclideanSpace ℝ (Fin 2)) :
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι x =
        minkowskiPlaneMap := by rw [mfderiv_eq_fderiv]; exact minkowskiPlaneMap.fderiv
  have hS : SemiRiemannianSubmanifold TauCeti.Manifold.minkowskiMetric3 minkowskiMetric2 ι :=
    { contMDiff_ι := minkowskiPlaneMap.contDiff.contMDiff
      metric_pullback := fun x u v ↦ by
        rw [minkowskiMetric2_apply, TauCeti.Manifold.minkowskiMetric3_apply, hmf x]
        let u' : EuclideanSpace ℝ (Fin 2) := u; let v' : EuclideanSpace ℝ (Fin 2) := v
        change minkowskiBilin2CLM u' v' =
          TauCeti.Manifold.minkowskiBilin3CLM (minkowskiPlaneMap u') (minkowskiPlaneMap v')
        simp only [minkowskiBilin2CLM_apply, minkowskiPlaneMap_apply,
          TauCeti.Manifold.minkowskiBilin3CLM_apply]
        simp [sub_eq_add_neg]
      dim_lt := by norm_num [finrank_euclideanSpace] }
  refine ⟨minkowskiMetric2, ι, hS, ?_, ?_, ?_, ?_⟩
  · let u0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.basisFun (Fin 2) ℝ 0
    refine ⟨u0, ?_⟩
    change minkowskiBilin2CLM (EuclideanSpace.basisFun (Fin 2) ℝ 0)
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) > 0
    simp [minkowskiBilin2CLM_apply]
  · let v1 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.basisFun (Fin 2) ℝ 1
    refine ⟨v1, ?_⟩
    change minkowskiBilin2CLM (EuclideanSpace.basisFun (Fin 2) ℝ 1)
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) < 0
    simp [minkowskiBilin2CLM_apply]
  · let n0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (ι 0) :=
      EuclideanSpace.basisFun (Fin 3) ℝ 1
    refine ⟨n0, fun hn ↦ ?_, fun v ↦ ?_⟩
    · have h1 : (EuclideanSpace.basisFun (Fin 3) ℝ 1 : EuclideanSpace ℝ (Fin 3)) 1 = 0 :=
        congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hn
      simp at h1
    · rw [TauCeti.Manifold.minkowskiMetric3_apply, hmf 0]
      let v' : EuclideanSpace ℝ (Fin 2) := v
      change TauCeti.Manifold.minkowskiBilin3CLM (minkowskiPlaneMap v')
        (EuclideanSpace.basisFun (Fin 3) ℝ 1) = 0
      simp [minkowskiPlaneMap_apply, TauCeti.Manifold.minkowskiBilin3CLM_apply]
  · have hgeo : SemiRiemannianSubmanifold.IsTotallyGeodesic hS := by
      intro x u v
      let V : Π y : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y :=
        fun _ ↦ v
      have hV : MDiffAt (T% V) x :=
        ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mdifferentiableAt (by simp)
      let σ : Π z : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) z :=
        fun _ ↦ minkowskiPlaneMap v
      have hσ : MDiffAt (T% σ) (ι x) :=
        ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mdifferentiableAt (by simp)
      have hpush : hS.pushforward V = fun y ↦ σ (hS.smoothMap y) := funext fun y ↦ by
        change (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι y) (V y) =
          σ (ι y)
        rw [hmf y]; rfl
      let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))
      have hcompat : TauCeti.Manifold.minkowskiMetric3.IsMetricCompatible cov0 := by
        rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.isMetricCompatible_def]
        intro p Y Z hY hZ w
        have hfY := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
        have hfZ := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hZ
        have hd := (TauCeti.Manifold.minkowskiBilin3CLM.isBoundedBilinearMap.hasFDerivAt
          (p := (Y p, Z p))).comp p (hfY.hasFDerivAt.prodMk hfZ.hasFDerivAt)
        let w' : EuclideanSpace ℝ (Fin 3) := w
        have hY' := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space (x := p) hfY
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p w)
        have hZ' := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space (x := p) hfZ
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p w)
        simp only [ContinuousLinearEquiv.symm_apply_apply] at hY' hZ'
        have hfun : (fun y ↦ TauCeti.Manifold.minkowskiMetric3 y (Y y) (Z y)) =
            (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
              TauCeti.Manifold.minkowskiBilin3CLM q.1 q.2) ∘ fun y ↦ (Y y, Z y) := by
          funext y; exact TauCeti.Manifold.minkowskiMetric3_apply y (Y y) (Z y)
        rw [mvfderiv_eq_fderiv, hfun, hd.fderiv]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          IsBoundedBilinearMap.deriv_apply, TauCeti.Manifold.minkowskiMetric3_apply]
        have hcovY : (cov0 Y p w : EuclideanSpace ℝ (Fin 3)) = fderiv ℝ Y p w' := hY'
        have hcovZ : (cov0 Z p w : EuclideanSpace ℝ (Fin 3)) = fderiv ℝ Z p w' := hZ'
        change TauCeti.Manifold.minkowskiBilin3CLM (Y p) (fderiv ℝ Z p w') +
            TauCeti.Manifold.minkowskiBilin3CLM (fderiv ℝ Y p w') (Z p) =
          TauCeti.Manifold.minkowskiBilin3CLM (cov0 Y p w : EuclideanSpace ℝ (Fin 3)) (Z p) +
            TauCeti.Manifold.minkowskiBilin3CLM (Y p) (cov0 Z p w : EuclideanSpace ℝ (Fin 3))
        rw [hcovY, hcovZ, add_comm]
      have hcov_const : TauCeti.Manifold.minkowskiMetric3.leviCivitaConnection σ (ι x) = 0 := by
        ext w
        rw [TauCeti.Manifold.minkowskiMetric3.isLeviCivitaConnection_leviCivitaConnection.uniqueness
          ⟨hcompat, torsion_leviCivitaConnection_eq_zero _⟩ hσ w]
        have hc : cov0 σ (ι x) w = 0 := by
          have h := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space (x := ι x)
            (differentiableAt_const (c := minkowskiPlaneMap v))
            (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (ι x) w)
          have h' : (cov0 σ (ι x) w : EuclideanSpace ℝ (Fin 3)) = 0 := by
            simpa [cov0, σ] using h
          exact h'
        exact congrArg (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (ι x)) hc
      change hS.secondFundForm x u (V x) = 0
      rw [SemiRiemannianSubmanifold.secondFundForm_def hS x,
        ← hS.normProj_ambientCovDeriv_eq_secondFundFormOf _ hV u]
      change hS.normProj x
        ((TauCeti.Manifold.minkowskiMetric3.leviCivitaConnection.pullback _ hS.smoothMap)
          (hS.pushforward V) x u) = 0
      rw [hpush,
        CovariantDerivative.pullback_comp_apply _ hS.smoothMap (hS.mdifferentiableAt x) hσ u]
      have h0 : (TauCeti.Manifold.minkowskiMetric3.leviCivitaConnection σ (ι x))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            hS.smoothMap x u) = 0 := by rw [hcov_const]; rfl
      change hS.normProj x
        ((TauCeti.Manifold.minkowskiMetric3.leviCivitaConnection σ (ι x))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            hS.smoothMap x u)) = 0
      rw [h0, map_zero]
    exact ⟨hgeo, SemiRiemannianSubmanifold.IsTotallyGeodesic.isTotallyUmbilical hgeo,
      SemiRiemannianSubmanifold.IsTotallyGeodesic.isMinimal hgeo⟩

end LorentzianWitness

end Papers.arxiv_1707_06815
