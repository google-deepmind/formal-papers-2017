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

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Lorentzian Concircular Structure Manifolds and Quarter-Symmetric Metric Connections

This module formalizes the differential-geometric foundations of Lorentzian concircular structure
manifolds ($(LCS)_n$-manifolds) and their canonical quarter-symmetric metric connection under
standard Lean axioms:

* **Yano concircular vector fields**: covariant derivatives of $1$-forms (`covDerivOneForm`),
  closed $1$-forms (`IsClosedOneForm`), metric-dual $1$-forms (`dualOneForm`), and concircular
  vector fields (`IsConcircularFieldWith`), together with the equivalence between the covector and
  tangent-vector covariant derivative equations.
* **Lorentzian concircular structures**: dimension-independent `LCSBaseStructure` (packaging the
  unit timelike characteristic vector field $\xi$, non-vanishing scalar function $\alpha$, and
  their Levi-Civita differential laws so that invariant submanifolds of arbitrary dimension inherit
  the full tensor calculus without duplicating proofs) and ambient `LCSStructure` (adding Lorentzian
  signature $(n - 1, 1)$ and $n > 2$), together with the LP-Sasakian specialization
  (`LCSBaseStructure.IsLPSasakian`), associated $1$-form $\eta$, scalar invariants $\rho$ and
  $\beta$, $(1, 1)$ structure endomorphism $\phi$, metric Lie derivative $\mathcal{L}_\xi g$,
  covariant derivative $\nabla \phi$, Levi-Civita curvature identities along $\xi$, and Ricci
  contraction along $\xi$.
* **Quarter-symmetric metric connection**: general quarter-symmetric
  (`IsQuarterSymmetricConnection`) and quarter-symmetric metric
  (`IsQuarterSymmetricMetricConnection`) predicates, the canonical
  perturbation tensor (`LCSBaseStructure.qsmcForm`) and connection
  (`LCSBaseStructure.qsmcConnection`), smoothness, torsion, metric compatibility, Hayden
  uniqueness, Lie derivative along $\xi$, and the full curvature and Ricci contraction formulas.

## Main declarations

* `covDerivOneForm`, `IsClosedOneForm`, `dualOneForm`, `IsConcircularFieldWith`,
  `covDerivOneForm_dualOneForm_eq_iff`
* `LCSBaseStructure`, `LCSStructure`, `LCSBaseStructure.η`, `LCSBaseStructure.ρ`,
  `LCSBaseStructure.β`, `LCSBaseStructure.φ`, `LCSBaseStructure.IsLPSasakian`
* `LCSBaseStructure.trace_φ`, `LCSBaseStructure.isConcircularFieldWith_ξ`,
  `LCSBaseStructure.lieDerivMetric_ξ`, `LCSBaseStructure.mvfderiv_ρ_eq`,
  `LCSBaseStructure.covDeriv_φ`, `LCSBaseStructure.curvatureTensor_ξ_right`,
  `LCSBaseStructure.curvatureTensor_ξ_left`, `LCSBaseStructure.ricciTensor_ξ_right`,
  `LCSBaseStructure.curvatureTensor_decomp`
* `IsQuarterSymmetricConnection`, `IsQuarterSymmetricMetricConnection`,
  `LCSBaseStructure.qsmcForm`, `LCSBaseStructure.qsmcConnection`,
  `LCSBaseStructure.eq_qsmcConnection_of_isQuarterSymmetricMetricConnection`,
  `LCSBaseStructure.lieDerivMetric_qsmcConnection_ξ`,
  `LCSBaseStructure.curvatureTensor_qsmcConnection`,
  `LCSBaseStructure.ricciTensor_qsmcConnection`,
  `LCSBaseStructure.ricciTensor_qsmcConnection_expanded`

## Source correspondence

* Section 1, Eqs. (1.2)–(1.3): `IsQuarterSymmetricConnection`,
  `IsQuarterSymmetricMetricConnection`, `LCSBaseStructure.qsmcConnection_torsion`.
* Section 2, Definition 2.1: `covDerivOneForm`, `IsClosedOneForm`, `dualOneForm`,
  `IsConcircularFieldWith`, `covDerivOneForm_dualOneForm_eq_iff`.
* Section 2, Eqs. (2.1)–(2.10): `LCSBaseStructure`, `LCSStructure`, `LCSBaseStructure.η`,
  `LCSBaseStructure.ρ`, `LCSBaseStructure.φ`, `LCSBaseStructure.IsLPSasakian`,
  `LCSBaseStructure.φ_apply`, `LCSBaseStructure.metric_φ_comm`, `LCSBaseStructure.metric_φ_left`,
  `LCSBaseStructure.η_ξ`, `LCSBaseStructure.φ_ξ`, `LCSBaseStructure.η_φ`,
  `LCSBaseStructure.metric_φ_φ`, `LCSBaseStructure.φ_φ`, `LCSBaseStructure.φ_idem`,
  `LCSBaseStructure.trace_φ`.
* Section 2, Eqs. (2.11)–(2.16) & Section 3, Eqs. (3.4), (3.6):
  `LCSBaseStructure.ricciTensor_ξ_right`, `LCSBaseStructure.curvatureTensor_ξ_right`,
  `LCSBaseStructure.curvatureTensor_ξ_left`, `LCSBaseStructure.covDeriv_φ`,
  `LCSBaseStructure.mvfderiv_ρ_eq`, `LCSBaseStructure.curvatureTensor_decomp`,
  `LCSBaseStructure.lieDerivMetric_ξ`.
* Section 2, Eqs. (2.22)–(2.29) & Section 4, Eqs. (4.5)–(4.7):
  `LCSBaseStructure.qsmcForm`, `LCSBaseStructure.qsmcConnection`,
  `LCSBaseStructure.eq_qsmcConnection_of_isQuarterSymmetricMetricConnection`,
  `LCSBaseStructure.qsmcConnection_ξ`, `LCSBaseStructure.lieDerivMetric_qsmcConnection_ξ`,
  `LCSBaseStructure.curvatureTensor_qsmcConnection`, `LCSBaseStructure.ricciTensor_qsmcConnection`,
  `LCSBaseStructure.ricciTensor_qsmcConnection_expanded`.

## Formalization notes

* Section 2, Eq. (2.16) in `arXiv:1707.06815v1` writes
  $\widetilde{R}(X, Y) Z = \phi \widetilde{R}(X, Y) Z +
  (\alpha^2 - \rho)\{g(Y, Z)\eta(X) - g(X, Z)\eta(Y)\}\xi$; since $Z - \phi Z = -\eta(Z)\xi$ and
  $-\eta(\widetilde{R}(X, Y) Z) = g(Z, \widetilde{R}(X, Y)\xi) =
  (\alpha^2 - \rho)(\eta(Y)g(X, Z) - \eta(X)g(Y, Z))$, the sign of the $\xi$-component is
  reversed: `LCSBaseStructure.curvatureTensor_decomp` proves the sharp identity with
  $(\alpha^2 - \rho)(g(X, Z)\eta(Y) - g(Y, Z)\eta(X))\xi$.
* Section 4, Eq. (4.7) in `arXiv:1707.06815v1` omits $-1$ in the coefficient of $g(Y, Z)$ when
  substituting $g(\phi Y, Z) = g(Y, Z) + \eta(Y)\eta(Z)$ into Eq. (2.29): expanding
  $(\alpha - 1) - (2\alpha - 1)a = \alpha(1 - 2a) + a - 1$, proved in
  `LCSBaseStructure.ricciTensor_qsmcConnection_expanded`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1707_06815

/-! ### 1. Yano Concircular Vector Fields -/

section Concircular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smoothness instance for the Levi-Civita connection of a smooth nondegenerate metric `g`. -/
instance instContMDiffCovariantDerivativeLeviCivita
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

omit [FiniteDimensional ℝ E] in
/-- The pointwise covariant derivative $(\nabla_u \theta)(v) = u(\theta(\tilde{v})) -
\theta(\nabla_u \tilde{v})$ of a $1$-form $\theta$ with respect to a tangent-bundle connection
`cov`, defined via the local section extension `FiberBundle.extend` and agreeing on all vector
fields differentiable at $x$ whenever $\theta$ pairs differentiable vector fields to differentiable
functions. -/
def covDerivOneForm (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (θ : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) (u v : TangentSpace I x) : ℝ :=
  mvfderiv I (fun y ↦ θ y (extend E v y)) x u - θ x (cov (extend E v) x u)

omit [FiniteDimensional ℝ E] in
/-- Unfolding lemma for `covDerivOneForm`. -/
theorem covDerivOneForm_def (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (θ : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) (u v : TangentSpace I x) :
    covDerivOneForm cov θ x u v =
      mvfderiv I (fun y ↦ θ y (extend E v y)) x u - θ x (cov (extend E v) x u) := by
  unfold covDerivOneForm; rfl

omit [FiniteDimensional ℝ E] in
private def covDerivOneFormAux (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (θ : (x : M) → TangentSpace I x →L[ℝ] ℝ) (Y : Π y : M, TangentSpace I y) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  mvfderiv I (fun y ↦ θ y (Y y)) x - (θ x).comp (cov Y x)

omit [FiniteDimensional ℝ E] in
private theorem tensorialAt_covDerivOneFormAux
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {θ : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hθ : ∀ ⦃Y : Π y : M, TangentSpace I y⦄, MDiffAt (T% Y) x → MDiffAt (fun y ↦ θ y (Y y)) x) :
    TensorialAt I E (fun Y ↦ covDerivOneFormAux cov θ Y x) x where
  smul {f Y} hf hY := by
    ext u
    have hfY : (fun y ↦ θ y ((f • Y) y)) = fun y ↦ f y * θ y (Y y) := funext fun y ↦ by simp
    simp only [covDerivOneFormAux, hfY, mvfderiv_fun_mul hf (hθ hY),
      cov.isCovariantDerivativeOnUniv.leibniz hY hf]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul]
    ring
  add {Y₁ Y₂} hY₁ hY₂ := by
    ext u
    have hsum : (fun y ↦ θ y ((Y₁ + Y₂) y)) = fun y ↦ θ y (Y₁ y) + θ y (Y₂ y) :=
      funext fun y ↦ by simp
    simp only [covDerivOneFormAux, hsum, mvfderiv_fun_add (hθ hY₁) (hθ hY₂),
      cov.isCovariantDerivativeOnUniv.add hY₁ hY₂]
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_add]
    ring

/-- Evaluation of `covDerivOneForm` on any vector field `Y` differentiable at `x` when `θ` pairs
differentiable vector fields to functions differentiable at `x`. -/
theorem covDerivOneForm_apply (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {θ : (x : M) → TangentSpace I x →L[ℝ] ℝ} {Y : Π y : M, TangentSpace I y} {x : M}
    (hθ : ∀ ⦃Z : Π y : M, TangentSpace I y⦄, MDiffAt (T% Z) x → MDiffAt (fun y ↦ θ y (Z y)) x)
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    covDerivOneForm cov θ x u (Y x) =
      mvfderiv I (fun y ↦ θ y (Y y)) x u - θ x (cov Y x u) := by
  have : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  have hmk := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u)
    (TensorialAt.mkHom_apply (tensorialAt_covDerivOneFormAux cov hθ) hY)
  have hext := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u)
    (TensorialAt.mkHom_apply (tensorialAt_covDerivOneFormAux cov hθ)
      (mdifferentiableAt_extend I E (Y x)))
  simp only [extend_apply_self] at hext
  exact hext.symm.trans hmk

omit [FiniteDimensional ℝ E] in
/-- A $1$-form $\theta$ is **closed** with respect to a connection `cov` if its covariant
derivative is symmetric: $(\nabla_u \theta)(v) = (\nabla_v \theta)(u)$ for all $x, u, v$. -/
def IsClosedOneForm (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (θ : (x : M) → TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), covDerivOneForm cov θ x u v = covDerivOneForm cov θ x v u

omit [FiniteDimensional ℝ E] in
/-- Unfolding lemma for `IsClosedOneForm`. -/
theorem isClosedOneForm_def (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (θ : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsClosedOneForm cov θ ↔
      ∀ (x : M) (u v : TangentSpace I x),
        covDerivOneForm cov θ x u v = covDerivOneForm cov θ x v u := by
  unfold IsClosedOneForm; rfl

omit [FiniteDimensional ℝ E] in
/-- Simp characterization of `IsClosedOneForm`. -/
@[simp, grind =]
theorem isClosedOneForm_iff (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (θ : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsClosedOneForm cov θ ↔
      ∀ (x : M) (u v : TangentSpace I x),
        covDerivOneForm cov θ x u v = covDerivOneForm cov θ x v u :=
  isClosedOneForm_def cov θ

/-- For a torsion-free connection, a differentiable $1$-form $\theta$ satisfies
$(\nabla_X \theta)(Y) - (\nabla_Y \theta)(X) = X(\theta(Y)) - Y(\theta(X)) - \theta([X, Y])$. -/
theorem covDerivOneForm_sub_swap_of_torsion_eq_zero
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} (ht : cov.torsion = 0)
    {θ : (x : M) → TangentSpace I x →L[ℝ] ℝ} {X Y : Π y : M, TangentSpace I y} {x : M}
    (hθ : ∀ ⦃Z : Π y : M, TangentSpace I y⦄, MDiffAt (T% Z) x → MDiffAt (fun y ↦ θ y (Z y)) x)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    covDerivOneForm cov θ x (X x) (Y x) - covDerivOneForm cov θ x (Y x) (X x) =
      mvfderiv I (fun y ↦ θ y (Y y)) x (X x) - mvfderiv I (fun y ↦ θ y (X y)) x (Y x) -
        θ x (mlieBracket I X Y x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have htor := (cov.torsion_eq_zero_iff.1 ht) hX hY
  rw [covDerivOneForm_apply cov hθ hY (X x), covDerivOneForm_apply cov hθ hX (Y x), ← htor,
    map_sub]
  ring

omit [FiniteDimensional ℝ E] in
/-- The metric-dual $1$-form $A_x(v) = g_x(v, P_x)$ of a vector field $P$ with respect to a smooth
nondegenerate metric $g$. -/
def dualOneForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (P : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  have := (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).isNormableSpace
  (g x).flip (P x)

omit [FiniteDimensional ℝ E] in
/-- Unfolding lemma for `dualOneForm`. -/
theorem dualOneForm_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (P : Π x : M, TangentSpace I x) (x : M) :
    dualOneForm g P x =
      (have := (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).isNormableSpace
       (g x).flip (P x)) := by
  unfold dualOneForm; rfl

omit [FiniteDimensional ℝ E] in
/-- Pointwise evaluation of `dualOneForm`: `dualOneForm g P x v = g x v (P x)`. -/
@[simp, grind =]
theorem dualOneForm_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (P : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    dualOneForm g P x v = g x v (P x) := by
  let _ := (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).isNormableSpace
  simp only [dualOneForm, ContinuousLinearMap.flip_apply]

omit [FiniteDimensional ℝ E] in
/-- Smoothness of `dualOneForm g P` evaluated on a smooth vector field `Y` when `P` is smooth. -/
theorem contMDiff_dualOneForm_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {P Y : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P)) (hY : CMDiff ∞ (T% Y)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ dualOneForm g P x (Y x)) := by
  have heq : (fun x ↦ dualOneForm g P x (Y x)) = fun x ↦ g x (Y x) (P x) :=
    funext fun x ↦ dualOneForm_apply g P x (Y x)
  rw [heq]
  intro x
  have h := ContMDiffAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : M ↦ ℝ)
    (g.contMDiff x) (hY x) (hP x)
  exact (contMDiffAt_totalSpace_iff.mp h).2

omit [FiniteDimensional ℝ E] in
/-- For any connection `cov` compatible with `g` and vector field `P` differentiable at `x`, the
covariant derivative of the dual $1$-form $A(v) = g(v, P)$ satisfies
$(\nabla_u A)(v) = g(\nabla_u P, v)$. -/
theorem covDerivOneForm_dualOneForm_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : g.IsMetricCompatible cov) {P : Π x : M, TangentSpace I x} {x : M}
    (hP : MDiffAt (T% P) x) (u v : TangentSpace I x) :
    covDerivOneForm cov (dualOneForm g P) x u v = g x (cov P x u) v := by
  rw [covDerivOneForm_def]
  have hprod := hcov.mvfderiv_eq (mdifferentiableAt_extend I E v) hP u
  simp only [dualOneForm_apply]
  rw [hprod, extend_apply_self, g.apply_comm x v (cov P x u)]
  ring

/-- **Covector/vector equivalence for Yano concircular fields**: for a vector field `P`
differentiable at `x`, the dual $1$-form $A = g(\cdot, P)$ satisfies
$(\nabla_u A)(v) = \alpha(x)(g(u, v) + \theta(u) A(v))$ for all $v$ if and only if
$\nabla_u P = \alpha(x) \cdot (u + \theta(u) \cdot P_x)$. -/
theorem covDerivOneForm_dualOneForm_eq_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {P : Π x : M, TangentSpace I x} {α : M → ℝ}
    {θ : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M} (hP : MDiffAt (T% P) x)
    (u : TangentSpace I x) :
    (∀ v : TangentSpace I x,
      covDerivOneForm g.leviCivitaConnection (dualOneForm g P) x u v =
        α x * (g x u v + θ x u * dualOneForm g P x v)) ↔
      g.leviCivitaConnection P x u = α x • (u + θ x u • P x) := by
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  constructor
  · intro h
    rw [← sub_eq_zero]
    refine (g.nondegenerate x).1 _ fun v ↦ ?_
    have hv := h v
    rw [covDerivOneForm_dualOneForm_eq hmc hP u v, dualOneForm_apply] at hv
    change g x (g.leviCivitaConnection P x u - α x • (u + θ x u • P x)) v = 0
    simp only [map_sub, map_smul, map_add, sub_apply, smul_apply, add_apply, smul_eq_mul,
      g.apply_comm x (P x) v]
    linarith
  · intro h v
    rw [covDerivOneForm_dualOneForm_eq hmc hP u v, h, dualOneForm_apply]
    simp only [map_smul, map_add, smul_apply, add_apply, smul_eq_mul, g.apply_comm x (P x) v]

/-- A smooth vector field $P$ on $(M, g)$ is a **concircular vector field** in the sense of Yano
with scalar factor $\alpha$ and generative $1$-form $\theta$ if $\alpha$ is smooth and nowhere
vanishing, $\theta$ is smooth and closed for the Levi-Civita connection, and the dual $1$-form
$A(X) = g(X, P)$ satisfies $(\nabla_X A)(Y) = \alpha (g(X, Y) + \theta(X) A(Y))$. -/
def IsConcircularFieldWith (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (P : Π x : M, TangentSpace I x) (α : M → ℝ)
    (θ : (x : M) → TangentSpace I x →L[ℝ] ℝ) : Prop :=
  CMDiff ∞ (T% P) ∧
    ContMDiff I 𝓘(ℝ) ∞ α ∧
    (∀ x : M, α x ≠ 0) ∧
    (∀ ⦃Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% Y) →
      ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ θ x (Y x))) ∧
    IsClosedOneForm g.leviCivitaConnection θ ∧
    ∀ (x : M) (u v : TangentSpace I x),
      covDerivOneForm g.leviCivitaConnection (dualOneForm g P) x u v =
        α x * (g x u v + θ x u * dualOneForm g P x v)

/-- Unfolding lemma for `IsConcircularFieldWith`. -/
theorem isConcircularFieldWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (P : Π x : M, TangentSpace I x) (α : M → ℝ)
    (θ : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsConcircularFieldWith g P α θ ↔
      CMDiff ∞ (T% P) ∧
        ContMDiff I 𝓘(ℝ) ∞ α ∧
        (∀ x : M, α x ≠ 0) ∧
        (∀ ⦃Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% Y) →
          ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ θ x (Y x))) ∧
        IsClosedOneForm g.leviCivitaConnection θ ∧
        ∀ (x : M) (u v : TangentSpace I x),
          covDerivOneForm g.leviCivitaConnection (dualOneForm g P) x u v =
            α x * (g x u v + θ x u * dualOneForm g P x v) := by
  unfold IsConcircularFieldWith; rfl

/-- Simp characterization of `IsConcircularFieldWith`. -/
@[simp, grind =]
theorem isConcircularFieldWith_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (P : Π x : M, TangentSpace I x) (α : M → ℝ)
    (θ : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsConcircularFieldWith g P α θ ↔
      CMDiff ∞ (T% P) ∧
        ContMDiff I 𝓘(ℝ) ∞ α ∧
        (∀ x : M, α x ≠ 0) ∧
        (∀ ⦃Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% Y) →
          ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ θ x (Y x))) ∧
        IsClosedOneForm g.leviCivitaConnection θ ∧
        ∀ (x : M) (u v : TangentSpace I x),
          covDerivOneForm g.leviCivitaConnection (dualOneForm g P) x u v =
            α x * (g x u v + θ x u * dualOneForm g P x v) :=
  isConcircularFieldWith_def g P α θ

/-- Vector-form characterization of `IsConcircularFieldWith` via
$\nabla_u P = \alpha(x)(u + \theta(u) P_x)$. -/
theorem isConcircularFieldWith_iff_covDeriv (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (P : Π x : M, TangentSpace I x) (α : M → ℝ)
    (θ : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsConcircularFieldWith g P α θ ↔
      CMDiff ∞ (T% P) ∧
        ContMDiff I 𝓘(ℝ) ∞ α ∧
        (∀ x : M, α x ≠ 0) ∧
        (∀ ⦃Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% Y) →
          ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ θ x (Y x))) ∧
        IsClosedOneForm g.leviCivitaConnection θ ∧
        ∀ (x : M) (u : TangentSpace I x),
          g.leviCivitaConnection P x u = α x • (u + θ x u • P x) := by
  rw [isConcircularFieldWith_def]
  refine and_congr_right fun hP ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact forall_congr' fun x ↦ forall_congr' fun u ↦
    covDerivOneForm_dualOneForm_eq_iff ((hP x).mdifferentiableAt (by simp)) u

end Concircular

/-! ### 2. Lorentzian Concircular Structures (`LCSBaseStructure` and `LCSStructure`) -/

section LCS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Dimension-independent **Lorentzian concircular base structure** on a smooth manifold $(M, g)$
with smooth nondegenerate metric $g$: a smooth unit timelike characteristic vector field $\xi$
($g(\xi, \xi) = -1$) and a smooth nowhere-vanishing scalar function $\alpha$ satisfying
$\nabla_u \xi = \alpha (u + g(u, \xi) \xi)$ and $d\alpha(u) = -(\xi \alpha) g(u, \xi)$.
Invariant submanifolds of arbitrary dimension $m \ge 1$ inherit an `LCSBaseStructure` directly. -/
@[ext]
structure LCSBaseStructure (g : ContMDiffNondegenerateMetric (I := I) (M := M)) where
  /-- The characteristic unit timelike vector field $\xi$. -/
  ξ : Π x : M, TangentSpace I x
  /-- Smoothness of the characteristic vector field $\xi$. -/
  contMDiff_ξ : CMDiff ∞ (T% ξ)
  /-- Unit timelike normalization $g(\xi, \xi) = -1$. -/
  metric_ξ_self : ∀ x : M, g x (ξ x) (ξ x) = -1
  /-- The concircular scalar function $\alpha$. -/
  α : M → ℝ
  /-- Smoothness of the scalar function $\alpha$. -/
  contMDiff_α : ContMDiff I 𝓘(ℝ) ∞ α
  /-- Nowhere-vanishing hypothesis $\alpha(x) \neq 0$. -/
  α_ne_zero : ∀ x : M, α x ≠ 0
  /-- Levi-Civita covariant derivative law $\nabla_u \xi = \alpha(x)(u + g(u, \xi)\xi)$. -/
  covDeriv_ξ : ∀ (x : M) (u : TangentSpace I x),
    g.leviCivitaConnection ξ x u = α x • (u + g x u (ξ x) • ξ x)
  /-- Differential proportionality $d\alpha(u) = -(d\alpha(\xi)) g(u, \xi)$. -/
  mvfderiv_α : ∀ (x : M) (u : TangentSpace I x),
    mvfderiv I α x u = (-mvfderiv I α x (ξ x)) * g x u (ξ x)

/-- An **$(LCS)_n$-manifold structure** on a smooth manifold $(M, g)$ of dimension $n > 2$: an
`LCSBaseStructure` whose underlying metric $g$ is Lorentzian of signature $(n - 1, 1)$. -/
structure LCSStructure (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    extends LCSBaseStructure g where
  /-- Lorentzian signature $(n - 1, 1)$ of the metric $g$. -/
  isLorentzian : TauCeti.Manifold.IsLorentzianMetric (Module.finrank ℝ E - 1) g
  /-- Ambient dimension bound $n > 2$. -/
  two_lt_dim : 2 < Module.finrank ℝ E

@[ext]
theorem LCSStructure.ext {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {L₁ L₂ : LCSStructure g} (hξ : L₁.ξ = L₂.ξ) (hα : L₁.α = L₂.α) : L₁ = L₂ := by
  cases L₁ with
  | mk B₁ _ _ =>
    cases L₂ with
    | mk B₂ _ _ =>
      congr 1
      exact LCSBaseStructure.ext hξ hα

namespace LCSBaseStructure

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (B : LCSBaseStructure g)

/-- Differentiability of `B.ξ` at `x`. -/
theorem mdifferentiableAt_ξ (x : M) : MDiffAt (T% B.ξ) x :=
  (B.contMDiff_ξ x).mdifferentiableAt (by simp)

/-- Differentiability of `B.α` at `x`. -/
theorem mdifferentiableAt_α (x : M) : MDiffAt B.α x :=
  (B.contMDiff_α x).mdifferentiableAt (by simp)

/-- The characteristic vector field $\xi$ is everywhere timelike ($g(\xi, \xi) < 0$). -/
theorem isTimelikeVector_ξ (x : M) : TauCeti.Manifold.IsTimelikeVector g x (B.ξ x) := by
  rw [TauCeti.Manifold.isTimelikeVector_iff, B.metric_ξ_self x]; norm_num

/-- The characteristic vector field $\xi$ is nowhere zero. -/
theorem ξ_ne_zero (x : M) : B.ξ x ≠ 0 := (B.isTimelikeVector_ξ x).ne_zero

/-- The associated $1$-form $\eta_x(u) = g_x(u, \xi_x)$ of an `LCSBaseStructure`. -/
def η (x : M) : TangentSpace I x →L[ℝ] ℝ := dualOneForm g B.ξ x

/-- Unfolding lemma for `LCSBaseStructure.η`. -/
theorem η_def (x : M) : B.η x = dualOneForm g B.ξ x := by
  unfold η; rfl

/-- Pointwise evaluation of `LCSBaseStructure.η`: $\eta(u) = g(u, \xi)$. -/
@[grind =]
theorem η_apply (x : M) (u : TangentSpace I x) : B.η x u = g x u (B.ξ x) := by
  rw [η_def, dualOneForm_apply]

/-- Symmetry helper $g(\xi, u) = \eta(u)$. -/
theorem metric_ξ_left (x : M) (u : TangentSpace I x) : g x (B.ξ x) u = B.η x u := by
  rw [B.η_apply, g.apply_comm]

/-- Normalization $\eta(\xi) = -1$. -/
@[simp, grind =]
theorem η_ξ (x : M) : B.η x (B.ξ x) = -1 := by
  rw [B.η_apply, B.metric_ξ_self]

/-- Smoothness of `x ↦ B.η x (Y x)` for any smooth vector field `Y`. -/
theorem contMDiff_η_apply {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ B.η x (Y x)) := by
  have heq : (fun x ↦ B.η x (Y x)) = fun x ↦ dualOneForm g B.ξ x (Y x) :=
    funext fun x ↦ by rw [B.η_def]
  rw [heq]
  exact contMDiff_dualOneForm_apply g B.contMDiff_ξ hY

/-- Differentiability of `y ↦ B.η y (Y y)` at `x` for any vector field `Y` differentiable at `x`. -/
theorem mdifferentiableAt_η_apply {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (fun y ↦ B.η y (Y y)) x := by
  have heq : (fun y ↦ B.η y (Y y)) = fun y ↦ g y (Y y) (B.ξ y) :=
    funext fun y ↦ B.η_apply y (Y y)
  rw [heq]
  exact g.mdifferentiableAt_apply hY (B.mdifferentiableAt_ξ x)

/-- The scalar function $\rho(x) = -(\xi \alpha)(x)$ of an `LCSBaseStructure`. -/
def ρ (x : M) : ℝ := -mvfderiv I B.α x (B.ξ x)

/-- Unfolding lemma for `LCSBaseStructure.ρ`. -/
theorem ρ_def (x : M) : B.ρ x = -mvfderiv I B.α x (B.ξ x) := by
  unfold ρ; rfl

/-- Smoothness of the scalar function $\rho$. -/
theorem contMDiff_ρ : ContMDiff I 𝓘(ℝ) ∞ B.ρ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have hd : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) x (mvfderiv I B.α x)) :=
    ContMDiff.contMDiff_totalSpaceMk_mvfderiv (n := ∞) (by simpa using B.contMDiff_α)
  have heval : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ mvfderiv I B.α x (B.ξ x)) := fun x ↦ by
    have h := ContMDiffAt.clm_bundle_apply (F₂ := ℝ) (E₂ := fun _ : M ↦ ℝ) (hd x) (B.contMDiff_ξ x)
    exact (contMDiffAt_totalSpace_iff.mp h).2
  have heq : B.ρ = -(fun x ↦ mvfderiv I B.α x (B.ξ x)) := funext B.ρ_def
  rw [heq]
  exact heval.neg

/-- Differentiability of `B.ρ` at `x`. -/
theorem mdifferentiableAt_ρ (x : M) : MDiffAt B.ρ x :=
  (B.contMDiff_ρ x).mdifferentiableAt (by simp)

/-- Differential of $\alpha$ in terms of $\rho$ and $\eta$: $d\alpha(u) = \rho(x) \eta_x(u)$. -/
theorem mvfderiv_α_eq (x : M) (u : TangentSpace I x) :
    mvfderiv I B.α x u = B.ρ x * B.η x u := by
  rw [B.ρ_def, B.η_apply]
  exact B.mvfderiv_α x u

/-- Directional derivative of $\alpha$ along $\xi$: $\xi(\alpha) = -\rho$. -/
theorem mvfderiv_α_ξ (x : M) : mvfderiv I B.α x (B.ξ x) = -B.ρ x := by
  rw [B.mvfderiv_α_eq, B.η_ξ]; ring

/-- The secondary scalar function $\beta(x) = -(\xi \rho)(x)$ of an `LCSBaseStructure`. -/
def β (x : M) : ℝ := -mvfderiv I B.ρ x (B.ξ x)

/-- Unfolding lemma for `LCSBaseStructure.β`. -/
theorem β_def (x : M) : B.β x = -mvfderiv I B.ρ x (B.ξ x) := by
  unfold β; rfl

/-- Smoothness of the scalar function $\beta$. -/
theorem contMDiff_β : ContMDiff I 𝓘(ℝ) ∞ B.β := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have hd : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) x (mvfderiv I B.ρ x)) :=
    ContMDiff.contMDiff_totalSpaceMk_mvfderiv (n := ∞) (by simpa using B.contMDiff_ρ)
  have heval : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ mvfderiv I B.ρ x (B.ξ x)) := fun x ↦ by
    have h := ContMDiffAt.clm_bundle_apply (F₂ := ℝ) (E₂ := fun _ : M ↦ ℝ) (hd x) (B.contMDiff_ξ x)
    exact (contMDiffAt_totalSpace_iff.mp h).2
  have heq : B.β = -(fun x ↦ mvfderiv I B.ρ x (B.ξ x)) := funext B.β_def
  rw [heq]
  exact heval.neg

/-- The $(1, 1)$ structure tensor $\phi_x(u) = \alpha(x)^{-1} \nabla_u \xi$ of an
`LCSBaseStructure`. -/
def φ (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  (B.α x)⁻¹ • g.leviCivitaConnection B.ξ x

/-- Unfolding lemma for `LCSBaseStructure.φ`. -/
theorem φ_def (x : M) : B.φ x = (B.α x)⁻¹ • g.leviCivitaConnection B.ξ x := by
  unfold φ; rfl

/-- Fundamental algebraic formula $\phi(u) = u + \eta(u) \xi$. -/
@[grind =]
theorem φ_apply (x : M) (u : TangentSpace I x) : B.φ x u = u + B.η x u • B.ξ x := by
  rw [φ_def, smul_apply, B.covDeriv_ξ x u, smul_smul,
    inv_mul_cancel₀ (B.α_ne_zero x), one_smul, B.η_apply]

/-- Levi-Civita covariant derivative of $\xi$ written via $\phi$:
$\nabla_u \xi = \alpha(x) \phi(u)$. -/
theorem covDeriv_ξ_eq_smul_φ (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection B.ξ x u = B.α x • B.φ x u := by
  rw [B.φ_apply, B.covDeriv_ξ, B.η_apply]

/-- Smoothness of `x ↦ B.φ x (X x)` for any smooth vector field `X`. -/
theorem contMDiff_φ_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% (fun x ↦ B.φ x (X x))) :=
  (hX.add_section ((B.contMDiff_η_apply hX).smul_section B.contMDiff_ξ)).congr fun x ↦ by
    change TotalSpace.mk' E x (B.φ x (X x)) =
      TotalSpace.mk' E x (X x + B.η x (X x) • B.ξ x)
    exact congrArg (TotalSpace.mk' E x) (B.φ_apply x (X x))

/-- Smoothness of `B.φ` as a bundle section of $\mathrm{Hom}(TM, TM)$ on a Hausdorff manifold. -/
theorem contMDiff_φ [T2Space M] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (B.φ x)) :=
  (TauCeti.Manifold.contMDiff_hom_iff B.φ).2 fun _ hX ↦ B.contMDiff_φ_apply hX

/-- Differentiability of `B.φ` as a bundle section at `x` on a Hausdorff manifold. -/
theorem mdifferentiableAt_φ [T2Space M] (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (B.φ y)) x :=
  (B.contMDiff_φ x).mdifferentiableAt (by simp)

/-- Left pairing with $\phi$: $g(\phi u, v) = g(u, v) + \eta(u)\eta(v)$. -/
theorem metric_φ_left (x : M) (u v : TangentSpace I x) :
    g x (B.φ x u) v = g x u v + B.η x u * B.η x v := by
  rw [B.φ_apply, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, B.metric_ξ_left]

/-- Right pairing with $\phi$: $g(u, \phi v) = g(u, v) + \eta(u)\eta(v)$. -/
theorem metric_φ_right (x : M) (u v : TangentSpace I x) :
    g x u (B.φ x v) = g x u v + B.η x u * B.η x v := by
  rw [g.apply_comm x u (B.φ x v), B.metric_φ_left, g.apply_comm x v u, mul_comm (B.η x v)]

/-- Self-adjointness of $\phi$ with respect to $g$: $g(\phi u, v) = g(u, \phi v)$. -/
theorem metric_φ_comm (x : M) (u v : TangentSpace I x) :
    g x (B.φ x u) v = g x u (B.φ x v) := by
  rw [B.metric_φ_left, B.metric_φ_right]

/-- Vanishing of $\phi$ on $\xi$: $\phi(\xi) = 0$. -/
@[simp, grind =]
theorem φ_ξ (x : M) : B.φ x (B.ξ x) = 0 := by
  rw [B.φ_apply, B.η_ξ, neg_one_smul, add_neg_cancel]

/-- Vanishing of $\eta \circ \phi$: $\eta(\phi u) = 0$. -/
@[simp, grind =]
theorem η_φ (x : M) (u : TangentSpace I x) : B.η x (B.φ x u) = 0 := by
  rw [B.η_apply, B.metric_φ_left, B.η_ξ, ← B.η_apply]; ring

/-- Metric compatibility of $\phi$: $g(\phi u, \phi v) = g(u, v) + \eta(u)\eta(v)$. -/
theorem metric_φ_φ (x : M) (u v : TangentSpace I x) :
    g x (B.φ x u) (B.φ x v) = g x u v + B.η x u * B.η x v := by
  rw [B.metric_φ_left, B.η_φ, mul_zero, add_zero, B.metric_φ_right]

/-- Square of the structure endomorphism: $\phi(\phi u) = u + \eta(u)\xi$. -/
theorem φ_φ (x : M) (u : TangentSpace I x) : B.φ x (B.φ x u) = u + B.η x u • B.ξ x := by
  rw [B.φ_apply x (B.φ x u), B.η_φ, zero_smul, add_zero, B.φ_apply]

/-- Idempotence of the spatial projection $\phi$: $\phi(\phi u) = \phi u$. -/
@[simp, grind =]
theorem φ_idem (x : M) (u : TangentSpace I x) : B.φ x (B.φ x u) = B.φ x u := by
  rw [B.φ_φ, B.φ_apply]

/-- Exact trace of the structure endomorphism: $\mathrm{tr}(\phi_x) = \dim M - 1$. -/
theorem trace_φ (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (B.φ x).toLinearMap = (Module.finrank ℝ E : ℝ) - 1 := by
  have heq : (B.φ x).toLinearMap = LinearMap.id + (B.η x).toLinearMap.smulRight (B.ξ x) := by
    ext u; exact B.φ_apply x u
  rw [heq, map_add, LinearMap.trace_id, LinearMap.trace_smulRight, TauCeti.finrank_tangentSpace]
  simp only [ContinuousLinearMap.coe_coe, B.η_ξ]
  ring

/-- An `LCSBaseStructure` is **LP-Sasakian** (in the sense of Matsumoto) if $\alpha \equiv 1$. -/
def IsLPSasakian : Prop := ∀ x : M, B.α x = 1

/-- Unfolding lemma for `LCSBaseStructure.IsLPSasakian`. -/
theorem isLPSasakian_def : B.IsLPSasakian ↔ ∀ x : M, B.α x = 1 := by
  unfold IsLPSasakian; rfl

/-- Simp characterization of `LCSBaseStructure.IsLPSasakian`. -/
@[simp, grind =]
theorem isLPSasakian_iff : B.IsLPSasakian ↔ ∀ x : M, B.α x = 1 :=
  B.isLPSasakian_def

/-- On an LP-Sasakian manifold ($\alpha \equiv 1$), $\rho \equiv 0$. -/
theorem IsLPSasakian.ρ_eq_zero (h : B.IsLPSasakian) (x : M) : B.ρ x = 0 := by
  have hα : B.α = fun _ ↦ (1 : ℝ) := funext h
  rw [B.ρ_def, hα, mvfderiv_const, zero_apply, neg_zero]

/-- Covariant derivative of $\eta$: $(\nabla_u \eta)(v) = \alpha(x)(g(u, v) + \eta(u)\eta(v))$. -/
theorem covDerivOneForm_η (x : M) (u v : TangentSpace I x) :
    covDerivOneForm g.leviCivitaConnection B.η x u v =
      B.α x * (g x u v + B.η x u * B.η x v) := by
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hη : B.η = dualOneForm g B.ξ := funext B.η_def
  rw [hη, covDerivOneForm_dualOneForm_eq hmc (B.mdifferentiableAt_ξ x) u v,
    B.covDeriv_ξ_eq_smul_φ, map_smul, smul_apply, smul_eq_mul, B.metric_φ_left, B.η_apply,
    B.η_apply, dualOneForm_apply, dualOneForm_apply]

/-- Directional derivative of $\eta(Y)$ along $u$:
$u(\eta(Y)) = \alpha(x) g(\phi u, Y) + \eta(\nabla_u Y)$. -/
theorem mvfderiv_η_apply {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ B.η y (Y y)) x u =
      B.α x * g x (B.φ x u) (Y x) + B.η x (g.leviCivitaConnection Y x u) := by
  have hcov := covDerivOneForm_apply g.leviCivitaConnection
    (fun _ hZ ↦ B.mdifferentiableAt_η_apply hZ) hY u
  rw [B.covDerivOneForm_η, ← B.metric_φ_left] at hcov
  linarith

/-- The associated $1$-form $\eta$ is closed with respect to `g.leviCivitaConnection`. -/
theorem isClosedOneForm_η : IsClosedOneForm g.leviCivitaConnection B.η := fun x u v ↦ by
  rw [B.covDerivOneForm_η, B.covDerivOneForm_η, g.apply_comm x u v, mul_comm (B.η x u)]

/-- The characteristic vector field $\xi$ is a Yano concircular vector field with scalar factor
$\alpha$ and generative $1$-form $\eta$. -/
theorem isConcircularFieldWith_ξ : IsConcircularFieldWith g B.ξ B.α B.η :=
  ⟨B.contMDiff_ξ, B.contMDiff_α, B.α_ne_zero, fun _ hY ↦ B.contMDiff_η_apply hY,
    B.isClosedOneForm_η, fun x u v ↦ by
      have h := B.covDerivOneForm_η x u v
      have hη : B.η = dualOneForm g B.ξ := funext B.η_def
      rwa [hη] at h⟩

/-- Metric Lie derivative along $\xi$ with respect to the Levi-Civita connection:
$(\mathcal{L}_\xi g)(u, v) = 2\alpha(x)(g(u, v) + \eta(u)\eta(v))$. -/
theorem lieDerivMetric_ξ (x : M) (u v : TangentSpace I x) :
    g.lieDerivMetric g.leviCivitaConnection B.ξ x u v =
      2 * B.α x * (g x u v + B.η x u * B.η x v) := by
  rw [g.lieDerivMetric_apply, B.covDeriv_ξ_eq_smul_φ, B.covDeriv_ξ_eq_smul_φ,
    map_smul, smul_apply, smul_eq_mul, map_smul, smul_eq_mul,
    B.metric_φ_left, B.metric_φ_right]
  ring

/-- **Differential of $\rho$**: $d\rho(u) = \beta(x) \eta_x(u)$ for every tangent vector $u$.
Proved from the symmetry of second derivatives $d(d\alpha)(u, \xi) = 0$ and $d\eta = 0$. -/
theorem mvfderiv_ρ_eq (x : M) (u : TangentSpace I x) :
    mvfderiv I B.ρ x u = B.β x * B.η x u := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let U := extend E u
  have hU : MDiffAt (T% U) x := mdifferentiableAt_extend I E u
  have hUx : U x = u := extend_apply_self ..
  have hcomm := mvfderiv_mlieBracket (B.contMDiff_α x) (by simp) hU (B.mdifferentiableAt_ξ x)
  have hdαξ : (fun y ↦ mvfderiv I B.α y (B.ξ y)) = -B.ρ := funext B.mvfderiv_α_ξ
  have hdαU : (fun y ↦ mvfderiv I B.α y (U y)) = fun y ↦ B.ρ y * B.η y (U y) :=
    funext fun y ↦ B.mvfderiv_α_eq y (U y)
  rw [B.mvfderiv_α_eq x (mlieBracket I U B.ξ x), hdαξ, hdαU, mvfderiv_neg, neg_apply,
    mvfderiv_fun_mul (B.mdifferentiableAt_ρ x) (B.mdifferentiableAt_η_apply hU),
    hUx] at hcomm
  have hdη := covDerivOneForm_sub_swap_of_torsion_eq_zero
    g.isLeviCivitaConnection_leviCivitaConnection.torsion
    (fun _ hZ ↦ B.mdifferentiableAt_η_apply hZ) hU (B.mdifferentiableAt_ξ x)
  rw [B.isClosedOneForm_η x (U x) (B.ξ x), sub_self, hUx] at hdη
  have hηξ : (fun y ↦ B.η y (B.ξ y)) = fun _ ↦ (-1 : ℝ) := funext B.η_ξ
  rw [hηξ, mvfderiv_const, zero_apply] at hdη
  have hη_br : B.η x (mlieBracket I U B.ξ x) = -mvfderiv I (fun y ↦ B.η y (U y)) x (B.ξ x) := by
    linarith
  rw [hη_br] at hcomm
  simp only [add_apply, smul_apply, smul_eq_mul] at hcomm
  rw [B.β_def]
  linarith

/-- Covariant derivative of $\phi Y$ along $u$ for a vector field $Y$ differentiable at $x$:
$\nabla_u (\phi Y) = \phi(\nabla_u Y) + \alpha(x)(g(u, Y)\xi + 2\eta(u)\eta(Y)\xi + \eta(Y)u)$. -/
theorem covDeriv_φ_apply_section {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    g.leviCivitaConnection (fun y ↦ B.φ y (Y y)) x u =
      B.φ x (g.leviCivitaConnection Y x u) +
        B.α x • (g x u (Y x) • B.ξ x + (2 * B.η x u * B.η x (Y x)) • B.ξ x +
          B.η x (Y x) • u) := by
  let cov := g.leviCivitaConnection
  have hfun : (fun y ↦ B.φ y (Y y)) = Y + (fun y ↦ B.η y (Y y)) • B.ξ :=
    funext fun y ↦ B.φ_apply y (Y y)
  have hf : MDiffAt (fun y ↦ B.η y (Y y)) x := B.mdifferentiableAt_η_apply hY
  rw [hfun, cov.isCovariantDerivativeOnUniv.add hY (hf.smul_section (B.mdifferentiableAt_ξ x)),
    add_apply, cov.covariantDerivative_smul_section_apply hf (B.mdifferentiableAt_ξ x) u,
    B.mvfderiv_η_apply hY u, B.covDeriv_ξ x u, B.φ_apply x (cov Y x u), B.metric_φ_left x u (Y x),
    ← B.η_apply]
  module

section T2Curvature

variable [T2Space M]

/-- **Covariant derivative of the structure tensor $\phi$**:
$(\nabla_u \phi)(v) = \alpha(x)(g(u, v)\xi + 2\eta(u)\eta(v)\xi + \eta(v)u)$. -/
theorem covDeriv_φ (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.hom g.leviCivitaConnection B.φ x u v =
      B.α x • (g x u v • B.ξ x + (2 * B.η x u * B.η x v) • B.ξ x + B.η x v • u) := by
  have : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  rw [g.leviCivitaConnection.hom_apply_eq_extend g.leviCivitaConnection (B.mdifferentiableAt_φ x)
    u v, B.covDeriv_φ_apply_section (mdifferentiableAt_extend I E v) u, extend_apply_self]
  abel

/-- **Levi-Civita curvature along $\xi$ (right slot)**:
$R(u, v)\xi = (\alpha(x)^2 - \rho(x))(\eta(v)u - \eta(u)v)$. -/
theorem curvatureTensor_ξ_right (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x u v (B.ξ x) =
      (B.α x ^ 2 - B.ρ x) • (B.η x v • u - B.η x u • v) := by
  let cov := g.leviCivitaConnection
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hXd : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
  have htor := (cov.torsion_eq_zero_iff.1 g.isLeviCivitaConnection_leviCivitaConnection.torsion)
    hXd hYd
  have hcovZ (Z : Π y : M, TangentSpace I y) :
      (fun y ↦ cov B.ξ y (Z y)) = B.α • fun y ↦ B.φ y (Z y) :=
    funext fun y ↦ B.covDeriv_ξ_eq_smul_φ y (Z y)
  have hφXd : MDiffAt (T% (fun y ↦ B.φ y (X y))) x :=
    (B.contMDiff_φ_apply hX x).mdifferentiableAt (by simp)
  have hφYd : MDiffAt (T% (fun y ↦ B.φ y (Y y))) x :=
    (B.contMDiff_φ_apply hY x).mdifferentiableAt (by simp)
  rw [cov.curvatureTensor_apply x hX hY B.contMDiff_ξ, cov.curvatureOperator_apply,
    hcovZ Y, hcovZ X,
    cov.covariantDerivative_smul_section_apply (B.mdifferentiableAt_α x) hφYd (X x),
    cov.covariantDerivative_smul_section_apply (B.mdifferentiableAt_α x) hφXd (Y x),
    B.mvfderiv_α_eq x (X x), B.mvfderiv_α_eq x (Y x),
    B.covDeriv_φ_apply_section hYd (X x), B.covDeriv_φ_apply_section hXd (Y x),
    B.covDeriv_ξ_eq_smul_φ x (mlieBracket I X Y x), ← htor, map_sub,
    B.φ_apply x (Y x), B.φ_apply x (X x), g.apply_comm x (Y x) (X x)]
  module

/-- **$\eta$-component of the Levi-Civita curvature tensor**:
$\eta(R(u, v)w) = (\alpha(x)^2 - \rho(x))(g(v, w)\eta(u) - g(u, w)\eta(v))$. -/
theorem η_curvatureTensor (x : M) (u v w : TangentSpace I x) :
    B.η x (g.leviCivitaConnection.curvatureTensor x u v w) =
      (B.α x ^ 2 - B.ρ x) * (g x v w * B.η x u - g x u w * B.η x v) := by
  rw [B.η_apply,
    g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_eq_neg x u v w (B.ξ x),
    B.curvatureTensor_ξ_right x u v]
  simp only [map_smul, map_sub, smul_eq_mul, g.apply_comm x w u, g.apply_comm x w v]
  ring

/-- **Levi-Civita curvature along $\xi$ (left slot)**:
$R(\xi, v)w = (\alpha(x)^2 - \rho(x))(g(v, w)\xi - \eta(w)v)$. -/
theorem curvatureTensor_ξ_left (x : M) (v w : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x (B.ξ x) v w =
      (B.α x ^ 2 - B.ρ x) • (g x v w • B.ξ x - B.η x w • v) := by
  rw [← sub_eq_zero]
  refine (g.nondegenerate x).1 _ fun z ↦ ?_
  change g x (g.leviCivitaConnection.curvatureTensor x (B.ξ x) v w -
    (B.α x ^ 2 - B.ρ x) • (g x v w • B.ξ x - B.η x w • v)) z = 0
  rw [map_sub, sub_apply,
    g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_swap_pairs
      x (B.ξ x) v w z, B.curvatureTensor_ξ_right x w z]
  simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, B.metric_ξ_left,
    g.apply_comm x w v, g.apply_comm x v z]
  ring

/-- **Levi-Civita curvature along $\xi$ (middle slot)**:
$R(u, \xi)w = (\alpha(x)^2 - \rho(x))(\eta(w)u - g(u, w)\xi)$. -/
theorem curvatureTensor_ξ_mid (x : M) (u w : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x u (B.ξ x) w =
      (B.α x ^ 2 - B.ρ x) • (B.η x w • u - g x u w • B.ξ x) := by
  rw [g.leviCivitaConnection.curvatureTensor_antisymm x u (B.ξ x), LinearMap.neg_apply,
    B.curvatureTensor_ξ_left x u w, ← smul_neg, neg_sub]

/-- **Levi-Civita Ricci curvature along $\xi$ (right slot)**:
$\mathrm{Ric}(u, \xi) = (\dim M - 1)(\alpha(x)^2 - \rho(x))\eta(u)$. -/
theorem ricciTensor_ξ_right (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x u (B.ξ x) =
      ((Module.finrank ℝ E : ℝ) - 1) * (B.α x ^ 2 - B.ρ x) * B.η x u := by
  let cov := g.leviCivitaConnection
  have hmap : ((cov.curvatureTensor x).flip u).flip (B.ξ x) =
      (B.α x ^ 2 - B.ρ x) • (B.η x u • LinearMap.id - (B.η x).toLinearMap.smulRight u) := by
    ext w; exact B.curvatureTensor_ξ_right x w u
  rw [cov.ricciTensor_apply, hmap, map_smul, map_sub, map_smul, LinearMap.trace_id,
    LinearMap.trace_smulRight, TauCeti.finrank_tangentSpace]
  simp only [ContinuousLinearMap.coe_coe, smul_eq_mul]
  ring

/-- **Levi-Civita Ricci curvature along $\xi$ (left slot)**:
$\mathrm{Ric}(\xi, u) = (\dim M - 1)(\alpha(x)^2 - \rho(x))\eta(u)$. -/
theorem ricciTensor_ξ_left (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x (B.ξ x) u =
      ((Module.finrank ℝ E : ℝ) - 1) * (B.α x ^ 2 - B.ρ x) * B.η x u := by
  rw [g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x (B.ξ x) u,
    B.ricciTensor_ξ_right x u]

/-- **Spatial-timelike decomposition of the Levi-Civita curvature tensor**:
$R(u, v)w = \phi(R(u, v)w) + (\alpha(x)^2 - \rho(x))(g(u, w)\eta(v) - g(v, w)\eta(u))\xi$. -/
theorem curvatureTensor_decomp (x : M) (u v w : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x u v w =
      B.φ x (g.leviCivitaConnection.curvatureTensor x u v w) +
        (B.α x ^ 2 - B.ρ x) • ((g x u w * B.η x v - g x v w * B.η x u) • B.ξ x) := by
  rw [B.φ_apply x (g.leviCivitaConnection.curvatureTensor x u v w), B.η_curvatureTensor x u v w]
  module

end T2Curvature

end LCSBaseStructure

end LCS

/-! ### 3. Quarter-Symmetric Metric Connection on `LCSBaseStructure` -/

section QuarterSymmetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A tangent-bundle connection `cov` is **quarter-symmetric** (in the sense of Gołąb) with
respect to a $1$-form $A$ and $(1, 1)$ tensor $K$ if its torsion tensor satisfies
$T(u, v) = A(v) K(u) - A(u) K(v)$ everywhere. -/
def IsQuarterSymmetricConnection (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (K : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x) : Prop :=
  have : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  ∀ (x : M) (u v : TangentSpace I x), cov.torsion x u v = A x v • K x u - A x u • K x v

/-- Unfolding lemma for `IsQuarterSymmetricConnection`. -/
theorem isQuarterSymmetricConnection_def
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (K : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x) :
    IsQuarterSymmetricConnection cov A K ↔
      (have : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
       ∀ (x : M) (u v : TangentSpace I x),
         cov.torsion x u v = A x v • K x u - A x u • K x v) := by
  unfold IsQuarterSymmetricConnection; rfl

/-- Simp characterization of `IsQuarterSymmetricConnection`. -/
@[simp, grind =]
theorem isQuarterSymmetricConnection_iff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (K : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x) :
    IsQuarterSymmetricConnection cov A K ↔
      (have : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
       ∀ (x : M) (u v : TangentSpace I x),
         cov.torsion x u v = A x v • K x u - A x u • K x v) :=
  isQuarterSymmetricConnection_def cov A K

/-- A tangent-bundle connection `cov` is a **quarter-symmetric metric connection** on $(M, g)$
with respect to $A$ and $K$ if it is quarter-symmetric with respect to $(A, K)$ and compatible
with $g$. -/
def IsQuarterSymmetricMetricConnection (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (K : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x) : Prop :=
  IsQuarterSymmetricConnection cov A K ∧ g.IsMetricCompatible cov

/-- Unfolding lemma for `IsQuarterSymmetricMetricConnection`. -/
theorem isQuarterSymmetricMetricConnection_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (K : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x) :
    IsQuarterSymmetricMetricConnection g cov A K ↔
      IsQuarterSymmetricConnection cov A K ∧ g.IsMetricCompatible cov := by
  unfold IsQuarterSymmetricMetricConnection; rfl

/-- Simp characterization of `IsQuarterSymmetricMetricConnection`. -/
@[simp, grind =]
theorem isQuarterSymmetricMetricConnection_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (K : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x) :
    IsQuarterSymmetricMetricConnection g cov A K ↔
      IsQuarterSymmetricConnection cov A K ∧ g.IsMetricCompatible cov :=
  isQuarterSymmetricMetricConnection_def g cov A K

namespace LCSBaseStructure

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (B : LCSBaseStructure g)

/-- The endomorphism-valued $1$-form $U(y_0, x_0) = \eta(y_0) \phi(x_0) - g(\phi x_0, y_0) \xi$
perturbing the Levi-Civita connection to the quarter-symmetric metric connection on an
`LCSBaseStructure` (`y₀` is the differentiated section value $Y_x$ and `x₀` is the direction
$u$). -/
def qsmcForm (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  have := (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).isNormableSpace
  (B.η x).smulRight (B.φ x) -
    (ContinuousLinearMap.compL ℝ (TangentSpace I x) ℝ (TangentSpace I x)
      (ContinuousLinearMap.toSpanSingleton ℝ (B.ξ x)) ∘L (g x ∘L B.φ x)).flip

/-- Pointwise evaluation of `LCSBaseStructure.qsmcForm`:
`B.qsmcForm x y₀ x₀ = B.η x y₀ • B.φ x x₀ - g x (B.φ x x₀) y₀ • B.ξ x`. -/
@[simp, grind =]
theorem qsmcForm_apply (x : M) (y₀ x₀ : TangentSpace I x) :
    B.qsmcForm x y₀ x₀ = B.η x y₀ • B.φ x x₀ - g x (B.φ x x₀) y₀ • B.ξ x := by
  let _ := (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).isNormableSpace
  simp only [qsmcForm, sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.toSpanSingleton_apply]

/-- The canonical **quarter-symmetric metric connection** on $(M, g, B)$:
$\overline{\nabla}_u Y = \nabla_u Y + \eta(Y) \phi u - g(\phi u, Y) \xi$. -/
def qsmcConnection : CovariantDerivative I E (TangentSpace I : M → Type _) :=
  g.leviCivitaConnection.addOneForm B.qsmcForm

/-- Unfolding lemma for `LCSBaseStructure.qsmcConnection`. -/
theorem qsmcConnection_def : B.qsmcConnection = g.leviCivitaConnection.addOneForm B.qsmcForm := by
  unfold qsmcConnection; rfl

/-- Pointwise evaluation of `LCSBaseStructure.qsmcConnection` on a vector field and tangent
direction. -/
@[simp, grind =]
theorem qsmcConnection_apply (Y : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    B.qsmcConnection Y x u =
      g.leviCivitaConnection Y x u + B.η x (Y x) • B.φ x u - g x (B.φ x u) (Y x) • B.ξ x := by
  simp only [qsmcConnection, addOneForm_apply, add_apply, qsmcForm_apply, add_sub_assoc]

/-- Smoothness of `LCSBaseStructure.qsmcConnection` as a covariant derivative on a Hausdorff
manifold. -/
theorem contMDiffCovariantDerivative_qsmcConnection [T2Space M] :
    ContMDiffCovariantDerivative B.qsmcConnection ∞ := by
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  have hσ' : CMDiff ∞ (T% σ) := contMDiffOn_univ.mp (by simpa using hσ)
  rw [contMDiffOn_univ]
  refine (TauCeti.Manifold.contMDiff_hom_iff (fun x ↦ B.qsmcConnection σ x)).2 fun X hX ↦ ?_
  have hφX := B.contMDiff_φ_apply hX
  have hgφXσ : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ g x (B.φ x (X x)) (σ x)) := fun x ↦ by
    have h := ContMDiffAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : M ↦ ℝ)
      (g.contMDiff x) (hφX x) (hσ' x)
    exact (contMDiffAt_totalSpace_iff.mp h).2
  refine (((g.leviCivitaConnection.contMDiff_apply hX (by simpa using hσ')).add_section
      ((B.contMDiff_η_apply hσ').smul_section hφX)).sub_section
    (hgφXσ.smul_section B.contMDiff_ξ)).congr fun x ↦ ?_
  change TotalSpace.mk' E x (B.qsmcConnection σ x (X x)) =
    TotalSpace.mk' E x (g.leviCivitaConnection σ x (X x) + B.η x (σ x) • B.φ x (X x) -
      g x (B.φ x (X x)) (σ x) • B.ξ x)
  exact congrArg (TotalSpace.mk' E x) (B.qsmcConnection_apply σ x (X x))

/-- Typeclass instance for the smoothness of `LCSBaseStructure.qsmcConnection`. -/
instance instContMDiffCovariantDerivativeQsmcConnection [T2Space M] :
    ContMDiffCovariantDerivative B.qsmcConnection ∞ :=
  B.contMDiffCovariantDerivative_qsmcConnection

/-- Torsion tensor of `B.qsmcConnection`: $T(u, v) = \eta(v)\phi u - \eta(u)\phi v$. -/
theorem qsmcConnection_torsion (x : M) (u v : TangentSpace I x) :
    (have : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
     B.qsmcConnection.torsion x u v) = B.η x v • B.φ x u - B.η x u • B.φ x v := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have hLC : g.leviCivitaConnection.torsion x u v = 0 := by
    rw [g.isLeviCivitaConnection_leviCivitaConnection.torsion]; simp
  rw [torsion_apply_eq_extend] at hLC ⊢
  simp only [extend_apply_self, qsmcConnection_apply] at hLC ⊢
  have hsym := B.metric_φ_comm x u v
  rw [g.apply_comm x u (B.φ x v)] at hsym
  calc _ = (g.leviCivitaConnection (extend E v) x u -
        g.leviCivitaConnection (extend E u) x v -
        mlieBracket I (extend E u) (extend E v) x) +
        (B.η x v • B.φ x u - B.η x u • B.φ x v) +
        (g x (B.φ x v) u - g x (B.φ x u) v) • B.ξ x := by rw [sub_smul]; abel
    _ = B.η x v • B.φ x u - B.η x u • B.φ x v := by
        rw [hLC, hsym, sub_self, zero_smul, zero_add, add_zero]

/-- `B.qsmcConnection` is quarter-symmetric with respect to `(B.η, B.φ)`. -/
theorem isQuarterSymmetricConnection_qsmcConnection :
    IsQuarterSymmetricConnection B.qsmcConnection B.η B.φ :=
  fun x u v ↦ B.qsmcConnection_torsion x u v

/-- `B.qsmcConnection` is compatible with the metric `g`. -/
theorem isMetricCompatible_qsmcConnection : g.IsMetricCompatible B.qsmcConnection := by
  rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
  intro x Y Z hY hZ u
  rw [g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hY hZ u]
  simp only [qsmcConnection_apply, map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply,
    smul_eq_mul, B.metric_ξ_left, B.η_apply]
  have h1 := B.metric_φ_left x u (Z x)
  have h2 := B.metric_φ_left x u (Y x)
  have h1' : g x (Y x) (B.φ x u) = g x (B.φ x u) (Y x) := g.apply_comm x (Y x) (B.φ x u)
  rw [h1', B.η_apply] at *
  linarith

/-- `B.qsmcConnection` is a quarter-symmetric metric connection with respect to `(B.η, B.φ)`. -/
theorem isQuarterSymmetricMetricConnection_qsmcConnection :
    IsQuarterSymmetricMetricConnection g B.qsmcConnection B.η B.φ :=
  ⟨B.isQuarterSymmetricConnection_qsmcConnection, B.isMetricCompatible_qsmcConnection⟩

/-- **Hayden uniqueness for the quarter-symmetric metric connection**: any connection `cov` on
$(M, g)$ that is quarter-symmetric with respect to `(B.η, B.φ)` and compatible with $g$ coincides
with `B.qsmcConnection` on every vector field differentiable at $x$. -/
theorem eq_qsmcConnection_of_isQuarterSymmetricMetricConnection
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : IsQuarterSymmetricMetricConnection g cov B.η B.φ)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    cov Y x u = B.qsmcConnection Y x u := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  rcases hcov with ⟨hqs, hmc⟩
  have hmc' := B.isMetricCompatible_qsmcConnection
  have hqs' := B.isQuarterSymmetricConnection_qsmcConnection
  refine g.injective_apply_mdifferentiableAt_vectorField x ?_
  ext Z hZ
  dsimp only
  let X := extend E u
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend I E u
  have hXx : X x = u := extend_apply_self ..
  let c1 := B.qsmcConnection
  change g x (cov Y x u) (Z x) = g x (c1 Y x u) (Z x)
  rw [← hXx]
  have hm1 := (hmc.mvfderiv_eq hY hZ (X x)).symm.trans (hmc'.mvfderiv_eq hY hZ (X x))
  have hm2 := (hmc.mvfderiv_eq hZ hX (Y x)).symm.trans (hmc'.mvfderiv_eq hZ hX (Y x))
  have hm3 := (hmc.mvfderiv_eq hX hY (Z x)).symm.trans (hmc'.mvfderiv_eq hX hY (Z x))
  change g x (cov Y x (X x)) (Z x) + g x (Y x) (cov Z x (X x)) =
    g x (c1 Y x (X x)) (Z x) + g x (Y x) (c1 Z x (X x)) at hm1
  change g x (cov Z x (Y x)) (X x) + g x (Z x) (cov X x (Y x)) =
    g x (c1 Z x (Y x)) (X x) + g x (Z x) (c1 X x (Y x)) at hm2
  change g x (cov X x (Z x)) (Y x) + g x (X x) (cov Y x (Z x)) =
    g x (c1 X x (Z x)) (Y x) + g x (X x) (c1 Y x (Z x)) at hm3
  have ht_eq {U V : Π y : M, TangentSpace I y} (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x)
      (w : TangentSpace I x) :
      g x (cov V x (U x)) w - g x (cov U x (V x)) w =
        g x (c1 V x (U x)) w - g x (c1 U x (V x)) w := by
    have h1 := (cov.torsion_apply hU hV).symm.trans (hqs x (U x) (V x))
    have h2 := (c1.torsion_apply hU hV).symm.trans (hqs' x (U x) (V x))
    have hsub : cov V x (U x) - cov U x (V x) = c1 V x (U x) - c1 U x (V x) := by
      have heq := h1.trans h2.symm
      calc cov V x (U x) - cov U x (V x)
          = (cov V x (U x) - cov U x (V x) - mlieBracket I U V x) + mlieBracket I U V x := by abel
        _ = (c1 V x (U x) - c1 U x (V x) - mlieBracket I U V x) + mlieBracket I U V x := by
            rw [heq]
        _ = c1 V x (U x) - c1 U x (V x) := by abel
    simpa only [map_sub, sub_apply] using congrArg (fun q ↦ g x q w) hsub
  have ht1 := ht_eq hX hY (Z x)
  have ht2 := ht_eq hX hZ (Y x)
  have ht3 := ht_eq hY hZ (X x)
  rw [g.apply_comm x (Y x) (cov Z x (X x)), g.apply_comm x (Y x) (c1 Z x (X x))] at hm1
  rw [g.apply_comm x (Z x) (cov X x (Y x)), g.apply_comm x (Z x) (c1 X x (Y x))] at hm2
  rw [g.apply_comm x (X x) (cov Y x (Z x)), g.apply_comm x (X x) (c1 Y x (Z x))] at hm3
  linarith

/-- Quarter-symmetric metric covariant derivative of $\xi$:
$\overline{\nabla}_u \xi = (\alpha(x) - 1) \phi u$. -/
theorem qsmcConnection_ξ (x : M) (u : TangentSpace I x) :
    B.qsmcConnection B.ξ x u = (B.α x - 1) • B.φ x u := by
  rw [B.qsmcConnection_apply, B.covDeriv_ξ_eq_smul_φ, B.η_ξ, B.metric_φ_left, B.η_ξ, ← B.η_apply]
  module

/-- Metric Lie derivative along $\xi$ with respect to `B.qsmcConnection`:
$(\overline{\mathcal{L}}_\xi g)(u, v) = 2(\alpha(x) - 1)(g(u, v) + \eta(u)\eta(v))$. -/
theorem lieDerivMetric_qsmcConnection_ξ (x : M) (u v : TangentSpace I x) :
    g.lieDerivMetric B.qsmcConnection B.ξ x u v =
      2 * (B.α x - 1) * (g x u v + B.η x u * B.η x v) := by
  rw [g.lieDerivMetric_apply, B.qsmcConnection_ξ, B.qsmcConnection_ξ,
    map_smul, smul_apply, smul_eq_mul, map_smul, smul_eq_mul,
    B.metric_φ_left, B.metric_φ_right]
  ring

private theorem leviCivitaConnection_qsmcForm
    {X Y Z : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    g.leviCivitaConnection (fun y ↦ B.qsmcForm y (Z y) (Y y)) x (X x) -
        B.qsmcForm x (g.leviCivitaConnection Z x (X x)) (Y x) -
        B.qsmcForm x (Z x) (g.leviCivitaConnection Y x (X x)) =
      B.α x • (g x (B.φ x (X x)) (Z x) • B.φ x (Y x) -
        g x (B.φ x (Y x)) (Z x) • B.φ x (X x) +
        (B.η x (Y x) * B.η x (Z x)) • X x -
        (g x (X x) (Z x) * B.η x (Y x)) • B.ξ x) := by
  let cov := g.leviCivitaConnection
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hφY := B.contMDiff_φ_apply hY
  have hφYd : MDiffAt (T% (fun y ↦ B.φ y (Y y))) x := (hφY x).mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
  have hZd : MDiffAt (T% Z) x := (hZ x).mdifferentiableAt (by simp)
  have hf1 : MDiffAt (fun y ↦ B.η y (Z y)) x := B.mdifferentiableAt_η_apply hZd
  have hf2 : MDiffAt (fun y ↦ g y (B.φ y (Y y)) (Z y)) x := g.mdifferentiableAt_apply hφYd hZd
  have hfun : (fun y ↦ B.qsmcForm y (Z y) (Y y)) =
      (fun y ↦ B.η y (Z y)) • (fun y ↦ B.φ y (Y y)) -
      (fun y ↦ g y (B.φ y (Y y)) (Z y)) • B.ξ := by
    funext y; simp [B.qsmcForm_apply]
  have hd_f2 : mvfderiv I (fun y ↦ g y (B.φ y (Y y)) (Z y)) x (X x) =
      g x (B.φ x (cov Y x (X x))) (Z x) +
        B.α x * (g x (X x) (Y x) * B.η x (Z x) + 2 * B.η x (X x) * B.η x (Y x) * B.η x (Z x) +
          B.η x (Y x) * g x (X x) (Z x)) +
        g x (B.φ x (Y x)) (cov Z x (X x)) := by
    rw [hmc.mvfderiv_eq hφYd hZd (X x), B.covDeriv_φ_apply_section hYd (X x)]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, B.metric_ξ_left]
    ring
  rw [hfun]
  change cov ((fun y ↦ B.η y (Z y)) • (fun y ↦ B.φ y (Y y)) -
      (fun y ↦ g y (B.φ y (Y y)) (Z y)) • B.ξ) x (X x) - _ - _ = _
  rw [cov.isCovariantDerivativeOnUniv.sub (hf1.smul_section hφYd)
      (hf2.smul_section (B.mdifferentiableAt_ξ x)), sub_apply,
    cov.covariantDerivative_smul_section_apply hf1 hφYd (X x),
    cov.covariantDerivative_smul_section_apply hf2 (B.mdifferentiableAt_ξ x) (X x),
    B.mvfderiv_η_apply hZd (X x), hd_f2, B.covDeriv_φ_apply_section hYd (X x),
    B.covDeriv_ξ x (X x)]
  simp only [B.qsmcForm_apply, B.φ_apply, B.η_apply]
  module

section T2QSMCCurvature

variable [T2Space M]

/-- **Curvature tensor of the quarter-symmetric metric connection**:
$\overline{R}(u, v)w = R(u, v)w + (2\alpha(x) - 1)(g(\phi u, w)\phi v - g(\phi v, w)\phi u)
+ \alpha(x)\eta(w)(\eta(v)u - \eta(u)v) + \alpha(x)(g(v, w)\eta(u) - g(u, w)\eta(v))\xi$. -/
theorem curvatureTensor_qsmcConnection (x : M) (u v w : TangentSpace I x) :
    B.qsmcConnection.curvatureTensor x u v w =
      g.leviCivitaConnection.curvatureTensor x u v w +
        (2 * B.α x - 1) • (g x (B.φ x u) w • B.φ x v - g x (B.φ x v) w • B.φ x u) +
        B.α x • (B.η x w • (B.η x v • u - B.η x u • v)) +
        B.α x • ((g x v w * B.η x u - g x u w * B.η x v) • B.ξ x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hA {U : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) :
      MDiffAt (T% (fun y ↦ B.qsmcForm y (Z y) (U y))) x := by
    have hφU := B.contMDiff_φ_apply hU
    have hgφUZ : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ g y (B.φ y (U y)) (Z y)) := fun y ↦ by
      have h := ContMDiffAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : M ↦ ℝ)
        (g.contMDiff y) (hφU y) (hZ y)
      exact (contMDiffAt_totalSpace_iff.mp h).2
    refine ((((B.contMDiff_η_apply hZ).smul_section hφU).sub_section
      (hgφUZ.smul_section B.contMDiff_ξ)).congr fun y ↦ ?_).mdifferentiableAt (by simp)
    change TotalSpace.mk' E y (B.qsmcForm y (Z y) (U y)) =
      TotalSpace.mk' E y (B.η y (Z y) • B.φ y (U y) - g y (B.φ y (U y)) (Z y) • B.ξ y)
    exact congrArg (TotalSpace.mk' E y) (B.qsmcForm_apply y (Z y) (U y))
  have hquad : B.qsmcForm x (B.qsmcForm x (Z x) (Y x)) (X x) -
      B.qsmcForm x (B.qsmcForm x (Z x) (X x)) (Y x) =
      g x (B.φ x (Y x)) (Z x) • B.φ x (X x) - g x (B.φ x (X x)) (Z x) • B.φ x (Y x) := by
    have hcomm : g x (B.φ x (X x)) (B.φ x (Y x)) = g x (B.φ x (Y x)) (B.φ x (X x)) :=
      g.apply_comm x _ _
    simp only [B.qsmcForm_apply, map_sub, map_smul, sub_apply, smul_apply, B.η_φ, B.η_ξ,
      ← B.η_apply, hcomm]
    module
  rw [B.qsmcConnection.curvatureTensor_apply x hX hY hZ,
    g.leviCivitaConnection.curvatureTensor_apply x hX hY hZ, B.qsmcConnection_def,
    curvatureOperator_addOneForm_of_torsion_eq_zero g.leviCivitaConnection
      g.isLeviCivitaConnection_leviCivitaConnection.torsion B.qsmcForm
      ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))
      ((g.leviCivitaConnection.contMDiff_apply hX hZ x).mdifferentiableAt (by simp))
      ((g.leviCivitaConnection.contMDiff_apply hY hZ x).mdifferentiableAt (by simp))
      (hA hX) (hA hY),
    B.leviCivitaConnection_qsmcForm hY hZ x, B.leviCivitaConnection_qsmcForm hX hZ x, hquad,
    g.apply_comm x (Y x) (Z x), g.apply_comm x (X x) (Z x)]
  module

/-- **Ricci tensor of the quarter-symmetric metric connection**:
$\overline{S}(v, w) = S(v, w) + (\alpha(x) - 1)g(v, w) + (\dim M \cdot \alpha(x) - 1)\eta(v)\eta(w)
- (2\alpha(x) - 1) \mathrm{tr}(\phi_x) g(\phi v, w)$. -/
theorem ricciTensor_qsmcConnection (x : M) (v w : TangentSpace I x) :
    B.qsmcConnection.ricciTensor x v w =
      g.leviCivitaConnection.ricciTensor x v w +
        (B.α x - 1) * g x v w +
        ((Module.finrank ℝ E : ℝ) * B.α x - 1) * B.η x v * B.η x w -
        (2 * B.α x - 1) * LinearMap.trace ℝ (TangentSpace I x) (B.φ x).toLinearMap *
          g x (B.φ x v) w := by
  let φL : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (B.φ x).toLinearMap
  let ηL : TangentSpace I x →ₗ[ℝ] ℝ := (B.η x).toLinearMap
  let gφw : TangentSpace I x →ₗ[ℝ] ℝ := (g x).toBilinForm.flip (B.φ x w)
  let gw : TangentSpace I x →ₗ[ℝ] ℝ := (g x).toBilinForm.flip w
  have heq : ((B.qsmcConnection.curvatureTensor x).flip v).flip w =
      ((g.leviCivitaConnection.curvatureTensor x).flip v).flip w +
        (2 * B.α x - 1) • (gφw.smulRight (B.φ x v) - g x (B.φ x v) w • φL) +
        (B.α x * B.η x w) • (B.η x v • LinearMap.id - ηL.smulRight v) +
        B.α x • ((g x v w • ηL - B.η x v • gw).smulRight (B.ξ x)) := by
    ext u
    have hgφwu : gφw u = g x u (B.φ x w) := rfl
    have hgwu : gw u = g x u w := rfl
    simp only [LinearMap.flip_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
      ContinuousLinearMap.coe_coe, φL, ηL, hgφwu, hgwu]
    rw [B.curvatureTensor_qsmcConnection x u v w, B.metric_φ_comm x u w]
    module
  rw [B.qsmcConnection.ricciTensor_apply, g.leviCivitaConnection.ricciTensor_apply, heq]
  simp only [map_add, map_sub, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight,
    TauCeti.finrank_tangentSpace, smul_eq_mul]
  have hgφw : gφw (B.φ x v) = g x v w + B.η x v * B.η x w := B.metric_φ_φ x v w
  have hηv : ηL v = B.η x v := rfl
  have hlast : (g x v w • ηL - B.η x v • gw) (B.ξ x) =
      -g x v w - B.η x v * B.η x w := by
    change g x v w * B.η x (B.ξ x) - B.η x v * g x (B.ξ x) w = _
    rw [B.η_ξ, B.metric_ξ_left]
    ring
  rw [hgφw, hηv, hlast]
  dsimp only [φL]
  ring

/-- **Expanded Ricci tensor of the quarter-symmetric metric connection**: writing
$a = \mathrm{tr}(\phi_x)$ and expanding $g(\phi v, w) = g(v, w) + \eta(v)\eta(w)$,
$\overline{S}(v, w) = S(v, w) + (\alpha(x)(1 - 2a) + a - 1)g(v, w)
+ (\alpha(x)(\dim M - 2a) + a - 1)\eta(v)\eta(w)$. -/
theorem ricciTensor_qsmcConnection_expanded (x : M) (v w : TangentSpace I x) :
    let a := LinearMap.trace ℝ (TangentSpace I x) (B.φ x).toLinearMap
    B.qsmcConnection.ricciTensor x v w =
      g.leviCivitaConnection.ricciTensor x v w +
        (B.α x * (1 - 2 * a) + a - 1) * g x v w +
        (B.α x * ((Module.finrank ℝ E : ℝ) - 2 * a) + a - 1) * B.η x v * B.η x w := by
  intro a
  rw [B.ricciTensor_qsmcConnection x v w, B.metric_φ_left x v w]
  dsimp only [a]
  ring

/-- **Ambient Ricci tensor of the quarter-symmetric metric connection** (substituting
$\mathrm{tr}(\phi_x) = \dim M - 1$):
$\overline{S}(v, w) = S(v, w) + ((3 - 2 \dim M)\alpha(x) + \dim M - 2) g(v, w)
+ (1 - \alpha(x))(\dim M - 2)\eta(v)\eta(w)$. -/
theorem ricciTensor_qsmcConnection_eq (x : M) (v w : TangentSpace I x) :
    B.qsmcConnection.ricciTensor x v w =
      g.leviCivitaConnection.ricciTensor x v w +
        ((3 - 2 * (Module.finrank ℝ E : ℝ)) * B.α x + (Module.finrank ℝ E : ℝ) - 2) * g x v w +
        (1 - B.α x) * ((Module.finrank ℝ E : ℝ) - 2) * B.η x v * B.η x w := by
  have h := B.ricciTensor_qsmcConnection_expanded x v w
  dsimp only at h
  rw [h, B.trace_φ x]
  ring

end T2QSMCCurvature

end LCSBaseStructure

end QuarterSymmetric

end Papers.arxiv_1707_06815

