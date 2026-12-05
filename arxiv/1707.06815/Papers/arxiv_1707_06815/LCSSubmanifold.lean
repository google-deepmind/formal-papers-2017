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

public import Papers.arxiv_1707_06815.GaussWeingarten
public import Papers.arxiv_1707_06815.LCSStructure

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Invariant and Anti-Invariant Submanifolds of $(LCS)_n$-Manifolds

This module formalizes the extrinsic and intrinsic differential geometry of $\xi$-tangent,
invariant, and anti-invariant submanifolds of Lorentzian concircular structure manifolds with
respect to both the Levi-Civita connection and the canonical quarter-symmetric metric connection in
standard Lean axioms:

* **Smooth connection agreement**: if two smooth connections on a tangent bundle agree on all
  pointwise differentiable vector fields, then their torsion tensors, metric Lie derivatives along
  differentiable vector fields, curvature tensors, and Ricci tensors coincide.
* **$\xi$-tangent submanifolds and Lorentzian signature inheritance**: the tangential projection
  `SemiRiemannianSubmanifold.xiSub` and associated $1$-form `SemiRiemannianSubmanifold.etaSub`, the
  submanifold Gauss decomposition of $\widetilde{\nabla}_X \xi = \alpha \phi X$, and inheritance of
  Lorentzian signature $(m - 1, 1)$ on any $\xi$-tangent semi-Riemannian submanifold of an ambient
  Lorentzian manifold.
* **Invariant submanifolds**: vanishing of $h(X, \xi)$, the submanifold covariant derivative law
  $\nabla_X \xi = \alpha \phi X$, the canonical induced `LCSBaseStructure` (`inducedLCSBase`),
  metric Lie derivative and Ricci contraction along $\xi$, and identification of the connection
  induced from the ambient quarter-symmetric metric connection with the intrinsic quarter-symmetric
  metric connection of `inducedLCSBase`, yielding its curvature and Ricci tensor formulas.
* **Anti-invariant submanifolds**: on any anti-invariant submanifold (without assuming $\xi$ is
  tangent), the connection induced from the ambient quarter-symmetric metric connection coincides
  with the submanifold Levi-Civita connection, so its curvature and Ricci tensors equal the
  Riemannian curvature and Ricci tensors; when $\xi$ is also tangent to the submanifold,
  $\phi(d\iota_x u) = d\iota_x(u + \eta(u)\xi)$ lies in $d\iota_x(T_x M) \cap T_x^\perp M = \{0\}$,
  forcing $\dim M = 1$, $\nabla \xi = 0$, $\overline{\nabla} \xi = 0$, $h = 0$, Killing-field
  invariance $\mathcal{L}_\xi g_M = \overline{\mathcal{L}}_\xi g_M = 0$, and vanishing curvature.

## Main declarations

* `lieDerivMetric_eq_of_mdifferentiableAt_eq`, `torsion_eq_of_mdifferentiableAt_eq`,
  `curvatureTensor_eq_of_mdifferentiableAt_eq`, `ricciTensor_eq_of_mdifferentiableAt_eq`
* `IsXiTangent`, `SemiRiemannianSubmanifold.xiSub`, `SemiRiemannianSubmanifold.etaSub`,
  `mfderiv_xiSub`, `pushforward_xiSub`, `metric_xiSub_self`, `etaSub_apply_eq_η`, `etaSub_xiSub`,
  `one_le_finrank_of_isXiTangent`, `isLorentzianMetric_of_isXiTangent`, `gauss_xiSub`
* `IsInvariantSubmanifold`, `leviCivitaConnection_xiSub`, `secondFundForm_xiSub_right`,
  `secondFundForm_xiSub_left`, `IsInvariantSubmanifold.inducedLCSBase`, `inducedLCSBase_η`,
  `mfderiv_inducedLCSBase_φ`, `inducedLCSBase_ρ`, `inducedLCSBase_β`, `lieDerivMetric_xiSub`,
  `curvatureTensor_xiSub_right`, `ricciTensor_xiSub_right`
* `SemiRiemannianSubmanifold.gauss_qsmcConnection`, `inducedConnection_qsmcConnection_apply`,
  `secondFundFormOf_qsmcConnection_eq`, `isQuarterSymmetricMetricConnection_inducedConnection_qsmc`,
  `inducedConnection_qsmcConnection_xiSub`, `lieDerivMetric_inducedQsmc_xiSub`,
  `curvatureTensor_inducedQsmc`, `ricciTensor_inducedQsmc_expanded`, `ricciTensor_inducedQsmc_eq`
* `IsAntiInvariantSubmanifold`, `inducedConnection_qsmcConnection_eq_leviCivita`,
  `secondFundFormOf_qsmcConnection_of_antiInvariant`, `eq_neg_etaSub_smul_xiSub`,
  `finrank_eq_one_of_antiInvariant`, `leviCivitaConnection_xiSub_of_antiInvariant`,
  `secondFundForm_xiSub_of_antiInvariant`, `lieDerivMetric_xiSub_of_antiInvariant`,
  `curvatureTensor_xiSub_of_antiInvariant`, `ricciTensor_xiSub_of_antiInvariant`,
  `inducedQsmc_xiSub_of_antiInvariant`, `lieDerivMetric_inducedQsmc_xiSub_of_antiInvariant`,
  `ricciTensor_inducedQsmc_eq_leviCivita_of_antiInvariant`

## Source correspondence

* Section 2, lines 321–329: `IsXiTangent`, `IsInvariantSubmanifold`, `IsAntiInvariantSubmanifold`.
* Section 3, Eq. (3.2): `gauss_xiSub`.
* Section 3, Eqs. (3.3)–(3.4), (3.6): `leviCivitaConnection_xiSub`, `secondFundForm_xiSub_right`,
  `IsInvariantSubmanifold.inducedLCSBase`, `lieDerivMetric_xiSub`, `curvatureTensor_xiSub_right`,
  `ricciTensor_xiSub_right`.
* Section 3, lines 429–437: `leviCivitaConnection_xiSub_of_antiInvariant`,
  `secondFundForm_xiSub_of_antiInvariant`, `lieDerivMetric_xiSub_of_antiInvariant`,
  `isKillingField_xiSub_of_antiInvariant`, `curvatureTensor_xiSub_of_antiInvariant`,
  `ricciTensor_xiSub_of_antiInvariant`.
* Section 4, Eqs. (4.2)–(4.7): `SemiRiemannianSubmanifold.gauss_qsmcConnection`,
  `inducedConnection_qsmcConnection_apply`, `secondFundFormOf_qsmcConnection_eq`,
  `isQuarterSymmetricMetricConnection_inducedConnection_qsmc`,
  `inducedConnection_qsmcConnection_xiSub`, `lieDerivMetric_inducedQsmc_xiSub`,
  `curvatureTensor_inducedQsmc`, `ricciTensor_inducedQsmc_expanded`, `ricciTensor_inducedQsmc_eq`.
* Section 4, Eq. (4.9) and lines 495–504: `inducedConnection_qsmcConnection_eq_leviCivita`,
  `secondFundFormOf_qsmcConnection_of_antiInvariant`, `inducedQsmc_xiSub_of_antiInvariant`,
  `lieDerivMetric_inducedQsmc_xiSub_of_antiInvariant`,
  `ricciTensor_inducedQsmc_eq_leviCivita_of_antiInvariant`.

## Formalization notes

* Section 4, Eq. (4.7) in `arXiv:1707.06815v1` writes
  $\overline{S}(Y, Z) = S(Y, Z) + [\alpha(1 - 2a) + a]g(Y, Z) + [\alpha(m - 2a) + a - 1]
  \eta(Y)\eta(Z)$, omitting $-1$ in the coefficient of $g(Y, Z)$ when substituting
  $g(\phi Y, Z) = g(Y, Z) + \eta(Y)\eta(Z)$ into the contracted curvature formula:
  $(\alpha - 1) - (2\alpha - 1)a = \alpha(1 - 2a) + a - 1$, proved in
  `ricciTensor_inducedQsmc_expanded`.
* Section 4, lines 500–504 in `arXiv:1707.06815v1` invoke the invariant-submanifold Ricci formula
  Eq. (4.7) on an anti-invariant submanifold; in fact, on any anti-invariant submanifold the
  quarter-symmetric perturbation is purely normal, so $\overline{\nabla} = \nabla$ and
  $\overline{S} = S$ (`inducedConnection_qsmcConnection_eq_leviCivita`,
  `ricciTensor_inducedQsmc_eq_leviCivita_of_antiInvariant`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold Module QuadraticMap TauCeti.Manifold
  VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1707_06815

/-! ### 1. Smooth Connection Agreement Helpers -/

section ConnectionAgreement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Two tangent-bundle connections that agree on vector fields differentiable at each point induce
identical metric Lie derivatives along any everywhere-differentiable vector field. -/
theorem lieDerivMetric_eq_of_mdifferentiableAt_eq
    (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov₁ cov₂ : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {X : Π x : M, TangentSpace I x}
    (h : ∀ {Y : Π y : M, TangentSpace I y} {x : M}, MDiffAt (T% Y) x → cov₁ Y x = cov₂ Y x)
    (hX : ∀ x : M, MDiffAt (T% X) x) :
    gM.lieDerivMetric cov₁ X = gM.lieDerivMetric cov₂ X := by
  ext x u v
  simp only [gM.lieDerivMetric_apply, h (hX x)]

/-- Two tangent-bundle connections that agree on vector fields differentiable at each point have
equal torsion tensors. -/
theorem torsion_eq_of_mdifferentiableAt_eq [FiniteDimensional ℝ E]
    {cov₁ cov₂ : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h : ∀ {Y : Π y : M, TangentSpace I y} {x : M}, MDiffAt (T% Y) x → cov₁ Y x = cov₂ Y x) :
    (have : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
     cov₁.torsion) =
      (have : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
       cov₂.torsion) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  ext x u v
  rw [torsion_apply_eq_extend, torsion_apply_eq_extend,
    h (mdifferentiableAt_extend I E v), h (mdifferentiableAt_extend I E u)]

/-- Two smooth tangent-bundle connections on a Hausdorff manifold that agree on vector fields
differentiable at each point have equal curvature tensors. -/
theorem curvatureTensor_eq_of_mdifferentiableAt_eq [FiniteDimensional ℝ E] [T2Space M]
    {cov₁ cov₂ : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]
    (h : ∀ {Y : Π y : M, TangentSpace I y} {x : M}, MDiffAt (T% Y) x → cov₁ Y x = cov₂ Y x) :
    cov₁.curvatureTensor = cov₂.curvatureTensor := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  funext x
  exact cov₁.curvatureTensor_congr (fun _ hY y ↦ h ((hY y).mdifferentiableAt (by simp))) x

/-- Two smooth tangent-bundle connections on a Hausdorff manifold that agree on vector fields
differentiable at each point have equal Ricci tensors. -/
theorem ricciTensor_eq_of_mdifferentiableAt_eq [FiniteDimensional ℝ E] [T2Space M]
    {cov₁ cov₂ : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]
    (h : ∀ {Y : Π y : M, TangentSpace I y} {x : M}, MDiffAt (T% Y) x → cov₁ Y x = cov₂ Y x) :
    cov₁.ricciTensor = cov₂.ricciTensor := by
  ext x u v
  rw [cov₁.ricciTensor_apply, cov₂.ricciTensor_apply,
    congrFun (curvatureTensor_eq_of_mdifferentiableAt_eq h) x]

end ConnectionAgreement

/-! ### 2. $\xi$-Tangent Submanifolds, Lorentzian Signature Inheritance, and Gauss Decomposition -/

section XiTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {g : ContMDiffNondegenerateMetric (I := I') (M := M')}
  {gM : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {ι : M → M'}

omit [FiniteDimensional ℝ E] in
/-- A semi-Riemannian submanifold $M \to \widetilde{M}$ is **$\xi$-tangent** with respect to an
ambient `LCSBaseStructure` $B$ if the characteristic vector field $\xi$ belongs to
$d\iota_x(T_x M)$ at every point $x \in M$. -/
def IsXiTangent (B : LCSBaseStructure g) (S : SemiRiemannianSubmanifold g gM ι) : Prop :=
  ∀ x : M, B.ξ (ι x) ∈ S.tangentSubspace x

omit [FiniteDimensional ℝ E] in
/-- Unfolding lemma for `IsXiTangent`. -/
theorem isXiTangent_def (B : LCSBaseStructure g) (S : SemiRiemannianSubmanifold g gM ι) :
    IsXiTangent B S ↔ ∀ x : M, B.ξ (ι x) ∈ S.tangentSubspace x := by
  unfold IsXiTangent; rfl

omit [FiniteDimensional ℝ E] in
/-- Simp characterization of `IsXiTangent`. -/
@[simp, grind =]
theorem isXiTangent_iff (B : LCSBaseStructure g) (S : SemiRiemannianSubmanifold g gM ι) :
    IsXiTangent B S ↔ ∀ x : M, B.ξ (ι x) ∈ S.tangentSubspace x :=
  isXiTangent_def B S

namespace SemiRiemannianSubmanifold

omit [FiniteDimensional ℝ E] in
/-- The tangential projection of the ambient characteristic vector field $\xi$ onto $TM$, defined
canonically via `tanProj` without non-constructive choice. When `IsXiTangent B S` holds, its
pushforward along $\iota$ recovers $\xi \circ \iota$. -/
def xiSub (S : SemiRiemannianSubmanifold g gM ι) (B : LCSBaseStructure g) (x : M) :
    TangentSpace I x :=
  S.tanProj x (B.ξ (ι x))

omit [FiniteDimensional ℝ E] in
/-- Unfolding lemma for `SemiRiemannianSubmanifold.xiSub`. -/
theorem xiSub_def (S : SemiRiemannianSubmanifold g gM ι) (B : LCSBaseStructure g) (x : M) :
    S.xiSub B x = S.tanProj x (B.ξ (ι x)) := by
  unfold xiSub; rfl

/-- Smoothness of the tangential characteristic vector field `S.xiSub B` on $M$. -/
theorem contMDiff_xiSub (S : SemiRiemannianSubmanifold g gM ι) (B : LCSBaseStructure g) :
    CMDiff ∞ (T% (S.xiSub B)) := by
  have hξ_pb : ContMDiff I (I.prod 𝓘(ℝ, E')) ∞
      (fun x ↦ TotalSpace.mk' E'
        (E := (S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _))
        x (B.ξ (S.smoothMap x))) := by
    rw [Bundle.Pullback.contMDiff_iff S.smoothMap S.contMDiff_ι]
    exact ⟨contMDiff_id, B.contMDiff_ξ.comp S.contMDiff_ι⟩
  exact S.contMDiff_tanProj_apply hξ_pb

/-- Pointwise differentiability of `S.xiSub B` at `x : M`. -/
theorem mdifferentiableAt_xiSub (S : SemiRiemannianSubmanifold g gM ι) (B : LCSBaseStructure g)
    (x : M) : MDiffAt (T% (S.xiSub B)) x :=
  (S.contMDiff_xiSub B x).mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E] in
/-- The submanifold $1$-form $\eta_M(u) = g_M(u, \xi^\top)$ dual to `S.xiSub B`. -/
def etaSub (S : SemiRiemannianSubmanifold g gM ι) (B : LCSBaseStructure g) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  dualOneForm gM (S.xiSub B) x

omit [FiniteDimensional ℝ E] in
/-- Unfolding lemma for `SemiRiemannianSubmanifold.etaSub`. -/
theorem etaSub_def (S : SemiRiemannianSubmanifold g gM ι) (B : LCSBaseStructure g) (x : M) :
    S.etaSub B x = dualOneForm gM (S.xiSub B) x := by
  unfold etaSub; rfl

omit [FiniteDimensional ℝ E] in
/-- Pointwise evaluation of `SemiRiemannianSubmanifold.etaSub`:
`S.etaSub B x u = gM x u (S.xiSub B x)`. -/
@[grind =]
theorem etaSub_apply (S : SemiRiemannianSubmanifold g gM ι) (B : LCSBaseStructure g) (x : M)
    (u : TangentSpace I x) : S.etaSub B x u = gM x u (S.xiSub B x) := by
  rw [etaSub_def, dualOneForm_apply]

/-- Smoothness of `x ↦ S.etaSub B x (Y x)` for any smooth vector field `Y` on $M$. -/
theorem contMDiff_etaSub_apply (S : SemiRiemannianSubmanifold g gM ι) (B : LCSBaseStructure g)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.etaSub B x (Y x)) :=
  contMDiff_dualOneForm_apply gM (S.contMDiff_xiSub B) hY

/-- Differentiability of `y ↦ S.etaSub B y (Y y)` at `x` for any vector field `Y` differentiable
at `x`. -/
theorem mdifferentiableAt_etaSub_apply (S : SemiRiemannianSubmanifold g gM ι)
    (B : LCSBaseStructure g) {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) :
    MDiffAt (fun y ↦ S.etaSub B y (Y y)) x := by
  have heq : (fun y ↦ S.etaSub B y (Y y)) = fun y ↦ gM y (Y y) (S.xiSub B y) :=
    funext fun y ↦ S.etaSub_apply B y (Y y)
  rw [heq]
  exact gM.mdifferentiableAt_apply hY (S.mdifferentiableAt_xiSub B x)

/-- **Gauss comparison for the quarter-symmetric metric connection** on an arbitrary
semi-Riemannian submanifold:
$d\iota(\overline{\nabla}_u Y) + \overline{h}(u, Y) = d\iota(\nabla_u Y) + h(u, Y)
+ \eta(d\iota Y)\phi(d\iota u) - g(\phi(d\iota u), d\iota Y)\xi$. -/
theorem gauss_qsmcConnection (S : SemiRiemannianSubmanifold g gM ι) (B : LCSBaseStructure g)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    mfderiv I I' ι x (S.inducedConnection B.qsmcConnection Y x u) +
        S.secondFundFormOf B.qsmcConnection x u (Y x) =
      mfderiv I I' ι x (gM.leviCivitaConnection Y x u) +
        S.secondFundForm x u (Y x) +
        B.η (ι x) (mfderiv I I' ι x (Y x)) • B.φ (ι x) (mfderiv I I' ι x u) -
        g (ι x) (B.φ (ι x) (mfderiv I I' ι x u)) (mfderiv I I' ι x (Y x)) • B.ξ (ι x) := by
  rw [B.qsmcConnection_def, S.gauss_addOneForm_eq g.leviCivitaConnection B.qsmcForm hY u,
    S.inducedConnection_leviCivita_apply hY u, ← S.secondFundForm_def, B.qsmcForm_apply,
    add_sub_assoc]

end SemiRiemannianSubmanifold

/-- Compatibility of `etaSub` with the ambient $1$-form $\eta$:
`S.etaSub B x u = B.η (ι x) (mfderiv I I' ι x u)` on any semi-Riemannian submanifold. -/
theorem etaSub_apply_eq_η {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (x : M) (u : TangentSpace I x) :
    S.etaSub B x u = B.η (ι x) (mfderiv I I' ι x u) := by
  rw [S.etaSub_apply, S.xiSub_def, S.metric_tanProj_left, B.η_apply]

/-- On a $\xi$-tangent submanifold, the differential of $\iota$ maps `S.xiSub B x` to
`B.ξ (ι x)`. -/
theorem mfderiv_xiSub {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hξ : IsXiTangent B S) (x : M) :
    mfderiv I I' ι x (S.xiSub B x) = B.ξ (ι x) := by
  obtain ⟨u, hu⟩ := S.mem_tangentSubspace_iff.mp (hξ x)
  rw [S.xiSub_def, ← hu, S.tanProj_mfderiv]

/-- On a $\xi$-tangent submanifold, the normal projection of `B.ξ (ι x)` vanishes. -/
theorem normProj_ξ_eq_zero {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hξ : IsXiTangent B S) (x : M) :
    S.normProj x (B.ξ (ι x)) = 0 := by
  rw [S.normProj_apply, ← S.xiSub_def, mfderiv_xiSub hξ, sub_self]

/-- On a $\xi$-tangent submanifold, `S.pushforward (S.xiSub B)` equals `x ↦ B.ξ (S.smoothMap x)`. -/
theorem pushforward_xiSub {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hξ : IsXiTangent B S) :
    S.pushforward (S.xiSub B) = fun x ↦ B.ξ (S.smoothMap x) :=
  funext fun x ↦ mfderiv_xiSub hξ x

/-- Unit timelike normalization $g_M(\xi^\top, \xi^\top) = -1$ on a $\xi$-tangent submanifold. -/
theorem metric_xiSub_self {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hξ : IsXiTangent B S) (x : M) :
    gM x (S.xiSub B x) (S.xiSub B x) = -1 := by
  rw [S.metric_pullback, mfderiv_xiSub hξ, B.metric_ξ_self]

/-- On a $\xi$-tangent submanifold, `S.xiSub B x` is timelike for `gM`. -/
theorem isTimelikeVector_xiSub {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hξ : IsXiTangent B S) (x : M) :
    IsTimelikeVector gM x (S.xiSub B x) := by
  rw [isTimelikeVector_iff, metric_xiSub_self hξ]; norm_num

/-- On a $\xi$-tangent submanifold, `S.xiSub B x` is nowhere zero. -/
theorem xiSub_ne_zero {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hξ : IsXiTangent B S) (x : M) :
    S.xiSub B x ≠ 0 :=
  (isTimelikeVector_xiSub hξ x).ne_zero

/-- Normalization $\eta_M(\xi^\top) = -1$ on a $\xi$-tangent submanifold. -/
@[grind =]
theorem etaSub_xiSub {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hξ : IsXiTangent B S) (x : M) :
    S.etaSub B x (S.xiSub B x) = -1 := by
  rw [S.etaSub_apply, metric_xiSub_self hξ]

omit [FiniteDimensional ℝ E] in
/-- Symmetry helper $g_M(\xi^\top, u) = \eta_M(u)$ on any semi-Riemannian submanifold. -/
theorem metric_xiSub_left {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (x : M) (u : TangentSpace I x) :
    gM x (S.xiSub B x) u = S.etaSub B x u := by
  rw [S.etaSub_apply, gM.apply_comm]

/-- On a $\xi$-tangent submanifold, $\phi(d\iota_x u) = d\iota_x(u + \eta_M(u)\xi^\top)$. -/
theorem φ_mfderiv_eq {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hξ : IsXiTangent B S) (x : M) (u : TangentSpace I x) :
    B.φ (ι x) (mfderiv I I' ι x u) = mfderiv I I' ι x (u + S.etaSub B x u • S.xiSub B x) := by
  rw [B.φ_apply, map_add, map_smul, mfderiv_xiSub hξ, etaSub_apply_eq_η]

/-- Pointwise dimension lower bound $\dim T_x M \ge 1$ at any point of a $\xi$-tangent
submanifold. -/
theorem one_le_finrank_tangentSpace_of_isXiTangent {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hξ : IsXiTangent B S) (x : M) :
    1 ≤ Module.finrank ℝ (TangentSpace I x) := by
  have : Nontrivial (TangentSpace I x) := ⟨⟨S.xiSub B x, 0, xiSub_ne_zero hξ x⟩⟩
  exact Module.finrank_pos

/-- Every nonempty $\xi$-tangent submanifold has model dimension at least $1$. -/
theorem one_le_finrank_of_isXiTangent [Nonempty M] {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hξ : IsXiTangent B S) :
    1 ≤ Module.finrank ℝ E := by
  obtain ⟨x⟩ := ‹Nonempty M›
  rw [← TauCeti.finrank_tangentSpace (I := I) (x := x)]
  exact one_le_finrank_tangentSpace_of_isXiTangent hξ x

/-- **Lorentzian signature inheritance**: any $\xi$-tangent semi-Riemannian submanifold $(M, g_M)$
of a Lorentzian manifold $(\widetilde{M}, g)$ inherits a Lorentzian metric of signature
$(\dim M - 1, 1)$. -/
theorem isLorentzianMetric_of_isXiTangent {n : ℕ} {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hg : IsLorentzianMetric n g) (hξ : IsXiTangent B S) :
    IsLorentzianMetric (Module.finrank ℝ E - 1) gM := by
  rw [isLorentzianMetric_def]
  intro x
  let Q := (gM x).toBilinForm.toQuadraticMap
  let T := S.xiSub B x
  let A : Submodule ℝ (TangentSpace I x) := ℝ ∙ T
  let W : Submodule ℝ (TangentSpace I x) := LinearMap.ker (S.etaSub B x).toLinearMap
  have hAW : IsCompl A W := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · ext v
      simp only [Submodule.mem_inf, Submodule.mem_bot]
      refine ⟨fun ⟨hvA, hvW⟩ ↦ ?_, fun hv ↦ by subst hv; exact ⟨zero_mem _, zero_mem _⟩⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvA
      have hc : c * (-1 : ℝ) = 0 := by
        simpa only [W, T, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_smul, smul_eq_mul,
          etaSub_xiSub hξ x] using hvW
      have hc0 : c = 0 := by linarith
      rw [hc0, zero_smul]
    · rw [eq_top_iff]
      intro u _
      have ha : (-S.etaSub B x u) • T ∈ A :=
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self T)
      have hw : u + S.etaSub B x u • T ∈ W := by
        change S.etaSub B x (u + S.etaSub B x u • T) = 0
        rw [map_add, map_smul, smul_eq_mul, etaSub_xiSub hξ x]
        ring
      have hsum : (-S.etaSub B x u) • T + (u + S.etaSub B x u • T) = u := by module
      exact hsum ▸ Submodule.add_mem_sup ha hw
  have hA_neg : ((-Q).restrict A).PosDef := by
    rintro ⟨v, hv⟩ hv0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hv0 (by simp)
    change 0 < -(gM x (c • T) (c • T))
    simp only [map_smul, smul_apply, smul_eq_mul, T, metric_xiSub_self hξ x]
    nlinarith [mul_self_pos.mpr hc0]
  have hW_nonneg : ∀ u ∈ W, 0 ≤ Q u := by
    intro u hu
    have hu_eta : S.etaSub B x u = 0 := hu
    have hortho : g (ι x) (B.ξ (ι x)) (mfderiv I I' ι x u) = 0 := by
      rw [B.metric_ξ_left, ← etaSub_apply_eq_η (S := S), hu_eta]
    have hT_time : g (ι x) (B.ξ (ι x)) (B.ξ (ι x)) < 0 := by
      rw [B.metric_ξ_self]; norm_num
    have hnn := hg.nonneg_of_ortho_timelike hT_time hortho
    change 0 ≤ gM x u u
    rwa [S.metric_pullback]
  have hsigNeg : sigNeg Q = 1 := by
    rw [_root_.QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef Q hAW hA_neg hW_nonneg]
    exact finrank_span_singleton (xiSub_ne_zero hξ x)
  have hQ_nd : Q.Nondegenerate :=
    (gM.nondegenerate x).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (gM.symm x))
  have hsum := _root_.QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hQ_nd
  rw [TauCeti.finrank_tangentSpace, hsigNeg] at hsum
  have hsigPos : sigPos Q = Module.finrank ℝ E - 1 := by omega
  refine Prod.ext ?_ ?_
  · rw [gM.signature_fst]; exact hsigPos
  · rw [gM.signature_snd]; exact hsigNeg

/-- **Submanifold Gauss decomposition along $\xi$**: on a $\xi$-tangent submanifold,
$\alpha(\iota(x)) \phi(d\iota_x u) = d\iota_x(\nabla_u \xi^\top) + h(u, \xi^\top)$. -/
theorem gauss_xiSub {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hξ : IsXiTangent B S) (x : M) (u : TangentSpace I x) :
    B.α (ι x) • B.φ (ι x) (mfderiv I I' ι x u) =
      mfderiv I I' ι x (gM.leviCivitaConnection (S.xiSub B) x u) +
        S.secondFundForm x u (S.xiSub B x) := by
  have : IsManifold I' (1 + 1) M' := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E' (TangentSpace I' : M' → Type _) I' :=
    TangentBundle.contMDiffVectorBundle
  have hamb : S.ambientCovDeriv g.leviCivitaConnection (S.xiSub B) x u =
      B.α (ι x) • B.φ (ι x) (mfderiv I I' ι x u) := by
    let σ : Π y : M, ((S.smoothMap : M → M') *ᵖ (TangentSpace I' : M' → Type _)) y :=
      fun y ↦ B.ξ (S.smoothMap y)
    have hpush : S.pushforward (S.xiSub B) = σ := pushforward_xiSub hξ
    have h1 : S.ambientCovDeriv g.leviCivitaConnection (S.xiSub B) x u =
        ((g.leviCivitaConnection.pullback I S.smoothMap) σ x u : TangentSpace I' (ι x)) :=
      (congrArg (· u) (S.ambientCovDeriv_def g.leviCivitaConnection (S.xiSub B) x)).trans
        (congrArg (fun s ↦
          ((g.leviCivitaConnection.pullback I S.smoothMap) s x u : TangentSpace I' (ι x))) hpush)
    have hpb : ((g.leviCivitaConnection.pullback I S.smoothMap) σ x u : TangentSpace I' (ι x)) =
        g.leviCivitaConnection B.ξ (ι x) (mfderiv I I' ι x u) :=
      CovariantDerivative.pullback_comp_apply g.leviCivitaConnection S.smoothMap
        (S.mdifferentiableAt x) (B.mdifferentiableAt_ξ (ι x)) u
    rw [h1, hpb, B.covDeriv_ξ_eq_smul_φ]
  rw [← hamb, S.gauss_formula (S.mdifferentiableAt_xiSub B x) u]

end XiTangent

/-! ### 3. Invariant Submanifolds and Induced $(LCS)$-Structure -/

section InvariantSubmanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {g : ContMDiffNondegenerateMetric (I := I') (M := M')}
  {gM : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {ι : M → M'}

omit [FiniteDimensional ℝ E] in
/-- A semi-Riemannian submanifold $M \to \widetilde{M}$ is **invariant** with respect to an ambient
`LCSBaseStructure` $B$ if $\xi$ is tangent to $M$ everywhere and $\phi(d\iota_x(T_x M)) \subseteq
d\iota_x(T_x M)$ for every $x \in M$. -/
def IsInvariantSubmanifold (B : LCSBaseStructure g)
    (S : SemiRiemannianSubmanifold g gM ι) : Prop :=
  IsXiTangent B S ∧
    ∀ (x : M) (u : TangentSpace I x), B.φ (ι x) (mfderiv I I' ι x u) ∈ S.tangentSubspace x

omit [FiniteDimensional ℝ E] in
/-- Unfolding lemma for `IsInvariantSubmanifold`. -/
theorem isInvariantSubmanifold_def (B : LCSBaseStructure g)
    (S : SemiRiemannianSubmanifold g gM ι) :
    IsInvariantSubmanifold B S ↔
      IsXiTangent B S ∧
        ∀ (x : M) (u : TangentSpace I x),
          B.φ (ι x) (mfderiv I I' ι x u) ∈ S.tangentSubspace x := by
  unfold IsInvariantSubmanifold; rfl

omit [FiniteDimensional ℝ E] in
/-- Simp characterization of `IsInvariantSubmanifold`. -/
@[simp, grind =]
theorem isInvariantSubmanifold_iff (B : LCSBaseStructure g)
    (S : SemiRiemannianSubmanifold g gM ι) :
    IsInvariantSubmanifold B S ↔
      IsXiTangent B S ∧
        ∀ (x : M) (u : TangentSpace I x),
          B.φ (ι x) (mfderiv I I' ι x u) ∈ S.tangentSubspace x :=
  isInvariantSubmanifold_def B S

omit [FiniteDimensional ℝ E] in
/-- Every invariant submanifold is $\xi$-tangent. -/
theorem IsInvariantSubmanifold.isXiTangent {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) :
    IsXiTangent B S :=
  hinv.1

/-- Because $\phi X = X + \eta(X)\xi$ on an $(LCS)_n$-manifold, a submanifold is invariant if and
only if it is $\xi$-tangent. -/
theorem isInvariantSubmanifold_iff_isXiTangent (B : LCSBaseStructure g)
    (S : SemiRiemannianSubmanifold g gM ι) :
    IsInvariantSubmanifold B S ↔ IsXiTangent B S :=
  ⟨fun h ↦ h.1, fun hξ ↦ ⟨hξ, fun x u ↦ ⟨u + S.etaSub B x u • S.xiSub B x,
    (φ_mfderiv_eq hξ x u).symm⟩⟩⟩

private theorem invariant_xiSub_decomp {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S)
    (x : M) (u : TangentSpace I x) :
    B.α (ι x) • (u + gM x u (S.xiSub B x) • S.xiSub B x) =
        gM.leviCivitaConnection (S.xiSub B) x u ∧
      (0 : TangentSpace I' (ι x)) = S.secondFundForm x u (S.xiSub B x) := by
  refine S.eq_of_tangent_add_normal (zero_mem _) (S.secondFundForm_mem_normalSubspace x u _) ?_
  rw [add_zero, ← gauss_xiSub hinv.1 x u, φ_mfderiv_eq hinv.1 x u, S.etaSub_apply, map_smul]

/-- **Submanifold Levi-Civita covariant derivative of $\xi^\top$** on an invariant submanifold:
$\nabla_u \xi^\top = \alpha(\iota(x))(u + g_M(u, \xi^\top)\xi^\top)$. -/
theorem leviCivitaConnection_xiSub {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hinv : IsInvariantSubmanifold B S) (x : M) (u : TangentSpace I x) :
    gM.leviCivitaConnection (S.xiSub B) x u =
      B.α (ι x) • (u + gM x u (S.xiSub B x) • S.xiSub B x) :=
  (invariant_xiSub_decomp hinv x u).1.symm

/-- **Vanishing of $h(u, \xi^\top)$** on an invariant submanifold. -/
theorem secondFundForm_xiSub_right {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hinv : IsInvariantSubmanifold B S) (x : M) (u : TangentSpace I x) :
    S.secondFundForm x u (S.xiSub B x) = 0 :=
  (invariant_xiSub_decomp hinv x u).2.symm

/-- **Vanishing of $h(\xi^\top, u)$** on an invariant submanifold. -/
theorem secondFundForm_xiSub_left {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hinv : IsInvariantSubmanifold B S) (x : M) (u : TangentSpace I x) :
    S.secondFundForm x (S.xiSub B x) u = 0 := by
  rw [S.secondFundForm_comm, secondFundForm_xiSub_right hinv]

/-- **Canonical induced `LCSBaseStructure`** on an invariant semi-Riemannian submanifold $(M, g_M)$
with characteristic vector field `S.xiSub B` and scalar function `B.α ∘ ι`. -/
def IsInvariantSubmanifold.inducedLCSBase {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) :
    LCSBaseStructure gM where
  ξ := S.xiSub B
  contMDiff_ξ := by exact S.contMDiff_xiSub B
  metric_ξ_self := by exact fun x ↦ metric_xiSub_self hinv.1 x
  α := B.α ∘ ι
  contMDiff_α := by exact B.contMDiff_α.comp S.contMDiff_ι
  α_ne_zero := by exact fun x ↦ B.α_ne_zero (ι x)
  covDeriv_ξ := by exact fun x u ↦ leviCivitaConnection_xiSub hinv x u
  mvfderiv_α := by
    intro x u
    have hcomp_u := mvfderiv_comp_apply x (B.mdifferentiableAt_α (ι x)) (S.mdifferentiableAt x) u
    have hcomp_ξ := mvfderiv_comp_apply x (B.mdifferentiableAt_α (ι x)) (S.mdifferentiableAt x)
      (S.xiSub B x)
    rw [hcomp_u, hcomp_ξ, mfderiv_xiSub hinv.1 x, S.metric_pullback, mfderiv_xiSub hinv.1 x]
    exact B.mvfderiv_α (ι x) (mfderiv I I' ι x u)

/-- **Canonical induced `LCSStructure`** on an invariant submanifold $(M, g_M)$ of dimension
$\dim M > 2$ in a Lorentzian manifold $(\widetilde{M}, g)$. -/
def IsInvariantSubmanifold.inducedLCSStructure {n : ℕ} {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S)
    (hg : IsLorentzianMetric n g) (hdim : 2 < Module.finrank ℝ E) :
    LCSStructure gM where
  toLCSBaseStructure := hinv.inducedLCSBase
  isLorentzian := by exact isLorentzianMetric_of_isXiTangent hg hinv.1
  two_lt_dim := by exact hdim

/-- Underlying `LCSBaseStructure` of `hinv.inducedLCSStructure hg hdim`. -/
theorem inducedLCSStructure_toLCSBaseStructure {n : ℕ} {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S)
    (hg : IsLorentzianMetric n g) (hdim : 2 < Module.finrank ℝ E) :
    (hinv.inducedLCSStructure hg hdim).toLCSBaseStructure = hinv.inducedLCSBase := by
  unfold IsInvariantSubmanifold.inducedLCSStructure; rfl

/-- Characteristic vector field of `hinv.inducedLCSBase`. -/
theorem inducedLCSBase_ξ {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hinv : IsInvariantSubmanifold B S) :
    (hinv.inducedLCSBase).ξ = S.xiSub B := by
  unfold IsInvariantSubmanifold.inducedLCSBase; rfl

/-- Concircular scalar function of `hinv.inducedLCSBase`. -/
theorem inducedLCSBase_α {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hinv : IsInvariantSubmanifold B S) (x : M) :
    (hinv.inducedLCSBase).α x = B.α (ι x) := by
  unfold IsInvariantSubmanifold.inducedLCSBase; rfl

/-- The $1$-form of `hinv.inducedLCSBase` agrees with `S.etaSub B`. -/
theorem inducedLCSBase_η {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hinv : IsInvariantSubmanifold B S) (x : M) (u : TangentSpace I x) :
    (hinv.inducedLCSBase).η x u = S.etaSub B x u := by
  rw [(hinv.inducedLCSBase).η_apply, inducedLCSBase_ξ, S.etaSub_apply]

/-- Compatibility of `(hinv.inducedLCSBase).η` with the ambient $1$-form `B.η`:
`(hinv.inducedLCSBase).η x u = B.η (ι x) (mfderiv I I' ι x u)`. -/
theorem inducedLCSBase_η_eq_η {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hinv : IsInvariantSubmanifold B S) (x : M) (u : TangentSpace I x) :
    (hinv.inducedLCSBase).η x u = B.η (ι x) (mfderiv I I' ι x u) := by
  rw [inducedLCSBase_η, etaSub_apply_eq_η]

/-- Compatibility of the induced structure endomorphism `(hinv.inducedLCSBase).φ` with the ambient
endomorphism `B.φ` under `mfderiv I I' ι x`. -/
theorem mfderiv_inducedLCSBase_φ {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hinv : IsInvariantSubmanifold B S) (x : M) (u : TangentSpace I x) :
    mfderiv I I' ι x ((hinv.inducedLCSBase).φ x u) = B.φ (ι x) (mfderiv I I' ι x u) := by
  rw [(hinv.inducedLCSBase).φ_apply, inducedLCSBase_ξ, inducedLCSBase_η, φ_mfderiv_eq hinv.1]

/-- Expression of `(hinv.inducedLCSBase).φ` as the tangential projection of `B.φ ∘ dι`. -/
theorem inducedLCSBase_φ_eq_tanProj {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hinv : IsInvariantSubmanifold B S) (x : M) (u : TangentSpace I x) :
    (hinv.inducedLCSBase).φ x u = S.tanProj x (B.φ (ι x) (mfderiv I I' ι x u)) := by
  rw [← mfderiv_inducedLCSBase_φ hinv, S.tanProj_mfderiv]

/-- Submanifold Levi-Civita covariant derivative of $\xi^\top$ in terms of the induced structure
endomorphism: $\nabla_u \xi^\top = \alpha(\iota(x)) \phi_M(u)$. -/
theorem leviCivitaConnection_xiSub_eq_smul_φ {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) (x : M)
    (u : TangentSpace I x) :
    gM.leviCivitaConnection (S.xiSub B) x u = B.α (ι x) • (hinv.inducedLCSBase).φ x u := by
  simpa only [inducedLCSBase_ξ, inducedLCSBase_α] using
    (hinv.inducedLCSBase).covDeriv_ξ_eq_smul_φ x u

/-- Compatibility of the induced scalar invariant $\rho_M$ with `B.ρ`:
`(hinv.inducedLCSBase).ρ x = B.ρ (ι x)`. -/
theorem inducedLCSBase_ρ {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hinv : IsInvariantSubmanifold B S) (x : M) :
    (hinv.inducedLCSBase).ρ x = B.ρ (ι x) := by
  have hα_eq : (hinv.inducedLCSBase).α = B.α ∘ ι := funext (inducedLCSBase_α hinv)
  rw [(hinv.inducedLCSBase).ρ_def, hα_eq, inducedLCSBase_ξ, B.ρ_def,
    mvfderiv_comp_apply x (B.mdifferentiableAt_α (ι x)) (S.mdifferentiableAt x) (S.xiSub B x),
    mfderiv_xiSub hinv.1 x]

/-- Compatibility of the secondary scalar invariant $\beta_M$ with `B.β`:
`(hinv.inducedLCSBase).β x = B.β (ι x)`. -/
theorem inducedLCSBase_β {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hinv : IsInvariantSubmanifold B S) (x : M) :
    (hinv.inducedLCSBase).β x = B.β (ι x) := by
  have hρ_eq : (hinv.inducedLCSBase).ρ = B.ρ ∘ ι := funext (inducedLCSBase_ρ hinv)
  rw [(hinv.inducedLCSBase).β_def, hρ_eq, inducedLCSBase_ξ, B.β_def,
    mvfderiv_comp_apply x (B.mdifferentiableAt_ρ (ι x)) (S.mdifferentiableAt x) (S.xiSub B x),
    mfderiv_xiSub hinv.1 x]

/-- Trace of the induced structure endomorphism on an invariant submanifold:
$\mathrm{tr}(\phi_{M, x}) = \dim M - 1$. -/
theorem trace_inducedLCSBase_φ {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hinv : IsInvariantSubmanifold B S) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) ((hinv.inducedLCSBase).φ x).toLinearMap =
      (Module.finrank ℝ E : ℝ) - 1 :=
  (hinv.inducedLCSBase).trace_φ x

/-- **Metric Lie derivative along $\xi^\top$** on an invariant submanifold:
$(\mathcal{L}_{\xi^\top} g_M)(u, v) = 2\alpha(\iota(x))(g_M(u, v) + \eta_M(u)\eta_M(v))$. -/
theorem lieDerivMetric_xiSub {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hinv : IsInvariantSubmanifold B S) (x : M) (u v : TangentSpace I x) :
    gM.lieDerivMetric gM.leviCivitaConnection (S.xiSub B) x u v =
      2 * B.α (ι x) * (gM x u v + S.etaSub B x u * S.etaSub B x v) := by
  simpa only [inducedLCSBase_ξ, inducedLCSBase_α, inducedLCSBase_η] using
    (hinv.inducedLCSBase).lieDerivMetric_ξ x u v

/-- **Levi-Civita curvature along $\xi^\top$** on a Hausdorff invariant submanifold:
$R(u, v)\xi^\top = (\alpha(\iota(x))^2 - \rho(\iota(x)))(\eta_M(v)u - \eta_M(u)v)$. -/
theorem curvatureTensor_xiSub_right [T2Space M] {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) (x : M)
    (u v : TangentSpace I x) :
    gM.leviCivitaConnection.curvatureTensor x u v (S.xiSub B x) =
      (B.α (ι x) ^ 2 - B.ρ (ι x)) • (S.etaSub B x v • u - S.etaSub B x u • v) := by
  simpa only [inducedLCSBase_ξ, inducedLCSBase_α, inducedLCSBase_ρ, inducedLCSBase_η] using
    (hinv.inducedLCSBase).curvatureTensor_ξ_right x u v

/-- **Levi-Civita Ricci curvature along $\xi^\top$ (right slot)** on a Hausdorff invariant
submanifold: $S(u, \xi^\top) = (\dim M - 1)(\alpha(\iota(x))^2 - \rho(\iota(x)))\eta_M(u)$. -/
theorem ricciTensor_xiSub_right [T2Space M] {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) (x : M)
    (u : TangentSpace I x) :
    gM.leviCivitaConnection.ricciTensor x u (S.xiSub B x) =
      ((Module.finrank ℝ E : ℝ) - 1) * (B.α (ι x) ^ 2 - B.ρ (ι x)) * S.etaSub B x u := by
  simpa only [inducedLCSBase_ξ, inducedLCSBase_α, inducedLCSBase_ρ, inducedLCSBase_η] using
    (hinv.inducedLCSBase).ricciTensor_ξ_right x u

/-- **Levi-Civita Ricci curvature along $\xi^\top$ (left slot)** on a Hausdorff invariant
submanifold: $S(\xi^\top, u) = (\dim M - 1)(\alpha(\iota(x))^2 - \rho(\iota(x)))\eta_M(u)$. -/
theorem ricciTensor_xiSub_left [T2Space M] {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) (x : M)
    (u : TangentSpace I x) :
    gM.leviCivitaConnection.ricciTensor x (S.xiSub B x) u =
      ((Module.finrank ℝ E : ℝ) - 1) * (B.α (ι x) ^ 2 - B.ρ (ι x)) * S.etaSub B x u := by
  simpa only [inducedLCSBase_ξ, inducedLCSBase_α, inducedLCSBase_ρ, inducedLCSBase_η] using
    (hinv.inducedLCSBase).ricciTensor_ξ_left x u

/-! #### Quarter-Symmetric Metric Connection on Invariant Submanifolds -/

private theorem qsmcForm_mfderiv_of_invariant {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) (x : M)
    (u v : TangentSpace I x) :
    B.qsmcForm (ι x) (mfderiv I I' ι x v) (mfderiv I I' ι x u) =
      mfderiv I I' ι x ((hinv.inducedLCSBase).qsmcForm x v u) := by
  rw [B.qsmcForm_apply, (hinv.inducedLCSBase).qsmcForm_apply, map_sub, map_smul, map_smul,
    ← mfderiv_inducedLCSBase_φ hinv x u, ← S.metric_pullback, inducedLCSBase_ξ,
    mfderiv_xiSub hinv.1, inducedLCSBase_η, etaSub_apply_eq_η]

/-- **Induced quarter-symmetric metric connection on an invariant submanifold**: for any vector
field $Y$ differentiable at $x$, `S.inducedConnection B.qsmcConnection Y x u` coincides with the
intrinsic quarter-symmetric metric connection `(hinv.inducedLCSBase).qsmcConnection Y x u`. -/
theorem inducedConnection_qsmcConnection_apply {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    S.inducedConnection B.qsmcConnection Y x u =
      (hinv.inducedLCSBase).qsmcConnection Y x u := by
  rw [B.qsmcConnection_def,
    S.inducedConnection_addOneForm_apply g.leviCivitaConnection B.qsmcForm hY u,
    S.inducedConnection_leviCivita_apply hY u, qsmcForm_mfderiv_of_invariant hinv x u (Y x),
    S.tanProj_mfderiv, (hinv.inducedLCSBase).qsmcConnection_def, addOneForm_apply, add_apply]

/-- Expanded formula for `S.inducedConnection B.qsmcConnection` on an invariant submanifold:
$\overline{\nabla}_u Y = \nabla_u Y + \eta_M(Y)\phi_M u - g_M(\phi_M u, Y)\xi^\top$. -/
theorem inducedConnection_qsmcConnection_eq {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    S.inducedConnection B.qsmcConnection Y x u =
      gM.leviCivitaConnection Y x u + S.etaSub B x (Y x) • (hinv.inducedLCSBase).φ x u -
        gM x ((hinv.inducedLCSBase).φ x u) (Y x) • S.xiSub B x := by
  rw [inducedConnection_qsmcConnection_apply hinv hY u, (hinv.inducedLCSBase).qsmcConnection_apply,
    inducedLCSBase_η, inducedLCSBase_ξ]

/-- On an invariant submanifold, the second fundamental form $\overline{h}$ with respect to
`B.qsmcConnection` equals the Riemannian second fundamental form $h$. -/
theorem secondFundFormOf_qsmcConnection_eq {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) (x : M)
    (u v : TangentSpace I x) :
    S.secondFundFormOf B.qsmcConnection x u v = S.secondFundForm x u v := by
  rw [B.qsmcConnection_def,
    S.secondFundFormOf_addOneForm_apply g.leviCivitaConnection B.qsmcForm x u v,
    ← S.secondFundForm_def, qsmcForm_mfderiv_of_invariant hinv x u v, S.normProj_mfderiv, add_zero]

/-- On an invariant submanifold, `S.inducedConnection B.qsmcConnection` is a quarter-symmetric
metric connection on $(M, g_M)$ with respect to
`((hinv.inducedLCSBase).η, (hinv.inducedLCSBase).φ)`. -/
theorem isQuarterSymmetricMetricConnection_inducedConnection_qsmc {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) :
    IsQuarterSymmetricMetricConnection gM (S.inducedConnection B.qsmcConnection)
      (hinv.inducedLCSBase).η (hinv.inducedLCSBase).φ := by
  rw [isQuarterSymmetricMetricConnection_def]
  refine ⟨?_, S.isMetricCompatible_inducedConnection B.isMetricCompatible_qsmcConnection⟩
  have hqs := (hinv.inducedLCSBase).isQuarterSymmetricConnection_qsmcConnection
  rw [isQuarterSymmetricConnection_def] at hqs ⊢
  dsimp only at hqs ⊢
  have htor := torsion_eq_of_mdifferentiableAt_eq
    (cov₁ := S.inducedConnection B.qsmcConnection)
    (cov₂ := (hinv.inducedLCSBase).qsmcConnection)
    fun hY ↦ ContinuousLinearMap.ext fun u ↦ inducedConnection_qsmcConnection_apply hinv hY u
  dsimp only at htor
  intro x u v
  rw [htor]
  exact hqs x u v

/-- Covariant derivative of $\xi^\top$ with respect to `S.inducedConnection B.qsmcConnection` on an
invariant submanifold: $\overline{\nabla}_u \xi^\top = (\alpha(\iota(x)) - 1)\phi_M u$. -/
theorem inducedConnection_qsmcConnection_xiSub {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) (x : M)
    (u : TangentSpace I x) :
    S.inducedConnection B.qsmcConnection (S.xiSub B) x u =
      (B.α (ι x) - 1) • (hinv.inducedLCSBase).φ x u := by
  rw [inducedConnection_qsmcConnection_apply hinv (S.mdifferentiableAt_xiSub B x) u]
  simpa only [inducedLCSBase_ξ, inducedLCSBase_α] using
    (hinv.inducedLCSBase).qsmcConnection_ξ x u

/-- **Metric Lie derivative along $\xi^\top$ with respect to the induced quarter-symmetric metric
connection** on an invariant submanifold:
$(\overline{\mathcal{L}}_{\xi^\top} g_M)(u, v) = 2(\alpha(\iota(x)) - 1)(g_M(u, v) +
\eta_M(u)\eta_M(v))$. -/
theorem lieDerivMetric_inducedQsmc_xiSub {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) (x : M)
    (u v : TangentSpace I x) :
    gM.lieDerivMetric (S.inducedConnection B.qsmcConnection) (S.xiSub B) x u v =
      2 * (B.α (ι x) - 1) * (gM x u v + S.etaSub B x u * S.etaSub B x v) := by
  have heq := lieDerivMetric_eq_of_mdifferentiableAt_eq gM
    (cov₁ := S.inducedConnection B.qsmcConnection)
    (cov₂ := (hinv.inducedLCSBase).qsmcConnection)
    (X := S.xiSub B)
    (fun hY ↦ ContinuousLinearMap.ext fun w ↦ inducedConnection_qsmcConnection_apply hinv hY w)
    (S.mdifferentiableAt_xiSub B)
  rw [congrFun heq x]
  simpa only [inducedLCSBase_ξ, inducedLCSBase_α, inducedLCSBase_η] using
    (hinv.inducedLCSBase).lieDerivMetric_qsmcConnection_ξ x u v

section InvariantQSMCCurvature

variable [T2Space M] [T2Space M']

/-- Agreement of curvature tensors between `S.inducedConnection B.qsmcConnection` and
`(hinv.inducedLCSBase).qsmcConnection` on an invariant submanifold. -/
theorem curvatureTensor_inducedQsmc_eq_qsmcConnection {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) :
    (S.inducedConnection B.qsmcConnection).curvatureTensor =
      (hinv.inducedLCSBase).qsmcConnection.curvatureTensor :=
  curvatureTensor_eq_of_mdifferentiableAt_eq fun hY ↦
    ContinuousLinearMap.ext fun u ↦ inducedConnection_qsmcConnection_apply hinv hY u

/-- Agreement of Ricci tensors between `S.inducedConnection B.qsmcConnection` and
`(hinv.inducedLCSBase).qsmcConnection` on an invariant submanifold. -/
theorem ricciTensor_inducedQsmc_eq_qsmcConnection {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) :
    (S.inducedConnection B.qsmcConnection).ricciTensor =
      (hinv.inducedLCSBase).qsmcConnection.ricciTensor :=
  ricciTensor_eq_of_mdifferentiableAt_eq fun hY ↦
    ContinuousLinearMap.ext fun u ↦ inducedConnection_qsmcConnection_apply hinv hY u

/-- **Curvature tensor of the induced quarter-symmetric metric connection** on an invariant
submanifold:
$\overline{R}(u, v)w = R(u, v)w + (2\alpha(\iota(x)) - 1)(g_M(\phi_M u, w)\phi_M v -
g_M(\phi_M v, w)\phi_M u) + \alpha(\iota(x))\eta_M(w)(\eta_M(v)u - \eta_M(u)v) +
\alpha(\iota(x))(g_M(v, w)\eta_M(u) - g_M(u, w)\eta_M(v))\xi^\top$. -/
theorem curvatureTensor_inducedQsmc {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) (x : M)
    (u v w : TangentSpace I x) :
    (S.inducedConnection B.qsmcConnection).curvatureTensor x u v w =
      gM.leviCivitaConnection.curvatureTensor x u v w +
        (2 * B.α (ι x) - 1) •
          (gM x ((hinv.inducedLCSBase).φ x u) w • (hinv.inducedLCSBase).φ x v -
            gM x ((hinv.inducedLCSBase).φ x v) w • (hinv.inducedLCSBase).φ x u) +
        B.α (ι x) • (S.etaSub B x w • (S.etaSub B x v • u - S.etaSub B x u • v)) +
        B.α (ι x) •
          ((gM x v w * S.etaSub B x u - gM x u w * S.etaSub B x v) • S.xiSub B x) := by
  rw [congrFun (curvatureTensor_inducedQsmc_eq_qsmcConnection hinv) x]
  simpa only [inducedLCSBase_α, inducedLCSBase_η, inducedLCSBase_ξ] using
    (hinv.inducedLCSBase).curvatureTensor_qsmcConnection x u v w

/-- **Ricci tensor of the induced quarter-symmetric metric connection** (in terms of
$a = \mathrm{tr}(\phi_{M, x})$ and $g_M(\phi_M v, w)$) on an invariant submanifold. -/
theorem ricciTensor_inducedQsmc {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) (x : M)
    (v w : TangentSpace I x) :
    (S.inducedConnection B.qsmcConnection).ricciTensor x v w =
      gM.leviCivitaConnection.ricciTensor x v w +
        (B.α (ι x) - 1) * gM x v w +
        ((Module.finrank ℝ E : ℝ) * B.α (ι x) - 1) * S.etaSub B x v * S.etaSub B x w -
        (2 * B.α (ι x) - 1) *
          LinearMap.trace ℝ (TangentSpace I x) ((hinv.inducedLCSBase).φ x).toLinearMap *
          gM x ((hinv.inducedLCSBase).φ x v) w := by
  rw [congrFun (ricciTensor_inducedQsmc_eq_qsmcConnection hinv) x]
  simpa only [inducedLCSBase_α, inducedLCSBase_η] using
    (hinv.inducedLCSBase).ricciTensor_qsmcConnection x v w

/-- **Expanded Ricci tensor of the induced quarter-symmetric metric connection** on an invariant
submanifold: writing $a = \mathrm{tr}(\phi_{M, x})$,
$\overline{S}(v, w) = S(v, w) + (\alpha(\iota(x))(1 - 2a) + a - 1)g_M(v, w) +
(\alpha(\iota(x))(\dim M - 2a) + a - 1)\eta_M(v)\eta_M(w)$. -/
theorem ricciTensor_inducedQsmc_expanded {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) (x : M)
    (v w : TangentSpace I x) :
    let a := LinearMap.trace ℝ (TangentSpace I x) ((hinv.inducedLCSBase).φ x).toLinearMap
    (S.inducedConnection B.qsmcConnection).ricciTensor x v w =
      gM.leviCivitaConnection.ricciTensor x v w +
        (B.α (ι x) * (1 - 2 * a) + a - 1) * gM x v w +
        (B.α (ι x) * ((Module.finrank ℝ E : ℝ) - 2 * a) + a - 1) *
          S.etaSub B x v * S.etaSub B x w := by
  intro a
  rw [congrFun (ricciTensor_inducedQsmc_eq_qsmcConnection hinv) x]
  simpa only [inducedLCSBase_α, inducedLCSBase_η] using
    (hinv.inducedLCSBase).ricciTensor_qsmcConnection_expanded x v w

/-- **Closed-form Ricci tensor of the induced quarter-symmetric metric connection** on an invariant
submanifold (substituting $\mathrm{tr}(\phi_{M, x}) = \dim M - 1$):
$\overline{S}(v, w) = S(v, w) + ((3 - 2\dim M)\alpha(\iota(x)) + \dim M - 2)g_M(v, w) +
(1 - \alpha(\iota(x)))(\dim M - 2)\eta_M(v)\eta_M(w)$. -/
theorem ricciTensor_inducedQsmc_eq {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) (x : M)
    (v w : TangentSpace I x) :
    (S.inducedConnection B.qsmcConnection).ricciTensor x v w =
      gM.leviCivitaConnection.ricciTensor x v w +
        ((3 - 2 * (Module.finrank ℝ E : ℝ)) * B.α (ι x) + (Module.finrank ℝ E : ℝ) - 2) *
          gM x v w +
        (1 - B.α (ι x)) * ((Module.finrank ℝ E : ℝ) - 2) *
          S.etaSub B x v * S.etaSub B x w := by
  rw [congrFun (ricciTensor_inducedQsmc_eq_qsmcConnection hinv) x]
  simpa only [inducedLCSBase_α, inducedLCSBase_η] using
    (hinv.inducedLCSBase).ricciTensor_qsmcConnection_eq x v w

end InvariantQSMCCurvature

end InvariantSubmanifold

/-! ### 4. Anti-Invariant Submanifolds -/

section AntiInvariantSubmanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {g : ContMDiffNondegenerateMetric (I := I') (M := M')}
  {gM : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {ι : M → M'}

omit [FiniteDimensional ℝ E] in
/-- A semi-Riemannian submanifold $M \to \widetilde{M}$ is **anti-invariant** with respect to an
ambient `LCSBaseStructure` $B$ if $\phi(d\iota_x(T_x M)) \subseteq T_x^\perp M$ for every
$x \in M$. -/
def IsAntiInvariantSubmanifold (B : LCSBaseStructure g)
    (S : SemiRiemannianSubmanifold g gM ι) : Prop :=
  ∀ (x : M) (u : TangentSpace I x), B.φ (ι x) (mfderiv I I' ι x u) ∈ S.normalSubspace x

omit [FiniteDimensional ℝ E] in
/-- Unfolding lemma for `IsAntiInvariantSubmanifold`. -/
theorem isAntiInvariantSubmanifold_def (B : LCSBaseStructure g)
    (S : SemiRiemannianSubmanifold g gM ι) :
    IsAntiInvariantSubmanifold B S ↔
      ∀ (x : M) (u : TangentSpace I x),
        B.φ (ι x) (mfderiv I I' ι x u) ∈ S.normalSubspace x := by
  unfold IsAntiInvariantSubmanifold; rfl

omit [FiniteDimensional ℝ E] in
/-- Simp characterization of `IsAntiInvariantSubmanifold`. -/
@[simp, grind =]
theorem isAntiInvariantSubmanifold_iff (B : LCSBaseStructure g)
    (S : SemiRiemannianSubmanifold g gM ι) :
    IsAntiInvariantSubmanifold B S ↔
      ∀ (x : M) (u : TangentSpace I x),
        B.φ (ι x) (mfderiv I I' ι x u) ∈ S.normalSubspace x :=
  isAntiInvariantSubmanifold_def B S

omit [FiniteDimensional ℝ E] in
/-- On any anti-invariant submanifold, $g(\phi(d\iota_x u), d\iota_x v) = 0$ for all
$u, v \in T_x M$. -/
theorem metric_φ_mfderiv_eq_zero_of_antiInvariant {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hanti : IsAntiInvariantSubmanifold B S) (x : M)
    (u v : TangentSpace I x) :
    g (ι x) (B.φ (ι x) (mfderiv I I' ι x u)) (mfderiv I I' ι x v) = 0 :=
  S.metric_eq_zero_of_mem_normalSubspace (hanti x u) v

/-- **Induced quarter-symmetric metric connection on an arbitrary anti-invariant submanifold**:
without any $\xi$-tangency hypothesis, the ambient quarter-symmetric perturbation is purely normal
along $TM$, so `S.inducedConnection B.qsmcConnection` coincides with `gM.leviCivitaConnection` on
every vector field differentiable at $x$. -/
theorem inducedConnection_qsmcConnection_eq_leviCivita {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hanti : IsAntiInvariantSubmanifold B S)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    S.inducedConnection B.qsmcConnection Y x u = gM.leviCivitaConnection Y x u := by
  rw [B.qsmcConnection_def,
    S.inducedConnection_addOneForm_apply g.leviCivitaConnection B.qsmcForm hY u,
    S.inducedConnection_leviCivita_apply hY u, B.qsmcForm_apply,
    metric_φ_mfderiv_eq_zero_of_antiInvariant hanti x u (Y x), zero_smul, sub_zero,
    S.tanProj_eq_zero_of_mem_normalSubspace (Submodule.smul_mem _ _ (hanti x u)), add_zero]

/-- **Second fundamental form of `B.qsmcConnection` on an arbitrary anti-invariant submanifold**:
$\overline{h}(u, v) = h(u, v) + \eta(d\iota_x v)\phi(d\iota_x u)$. -/
theorem secondFundFormOf_qsmcConnection_of_antiInvariant {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hanti : IsAntiInvariantSubmanifold B S) (x : M)
    (u v : TangentSpace I x) :
    S.secondFundFormOf B.qsmcConnection x u v =
      S.secondFundForm x u v + B.η (ι x) (mfderiv I I' ι x v) • B.φ (ι x) (mfderiv I I' ι x u) := by
  rw [B.qsmcConnection_def,
    S.secondFundFormOf_addOneForm_apply g.leviCivitaConnection B.qsmcForm x u v,
    ← S.secondFundForm_def, B.qsmcForm_apply,
    metric_φ_mfderiv_eq_zero_of_antiInvariant hanti x u v, zero_smul, sub_zero,
    S.normProj_eq_self_of_mem_normalSubspace (Submodule.smul_mem _ _ (hanti x u))]

/-- On any Hausdorff anti-invariant submanifold in a Hausdorff ambient manifold, the curvature
tensor of `S.inducedConnection B.qsmcConnection` coincides with the Riemannian curvature tensor of
`gM.leviCivitaConnection`. -/
theorem curvatureTensor_inducedQsmc_eq_leviCivita_of_antiInvariant [T2Space M] [T2Space M']
    {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hanti : IsAntiInvariantSubmanifold B S) (x : M) (u v w : TangentSpace I x) :
    (S.inducedConnection B.qsmcConnection).curvatureTensor x u v w =
      gM.leviCivitaConnection.curvatureTensor x u v w := by
  have heq : (S.inducedConnection B.qsmcConnection).curvatureTensor =
      gM.leviCivitaConnection.curvatureTensor :=
    curvatureTensor_eq_of_mdifferentiableAt_eq fun hY ↦
      ContinuousLinearMap.ext fun z ↦ inducedConnection_qsmcConnection_eq_leviCivita hanti hY z
  rw [congrFun heq x]

/-- On any Hausdorff anti-invariant submanifold in a Hausdorff ambient manifold, the Ricci tensor
of `S.inducedConnection B.qsmcConnection` coincides with the Riemannian Ricci tensor of
`gM.leviCivitaConnection`. -/
theorem ricciTensor_inducedQsmc_eq_leviCivita_of_antiInvariant [T2Space M] [T2Space M']
    {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hanti : IsAntiInvariantSubmanifold B S) (x : M) (v w : TangentSpace I x) :
    (S.inducedConnection B.qsmcConnection).ricciTensor x v w =
      gM.leviCivitaConnection.ricciTensor x v w := by
  have heq : (S.inducedConnection B.qsmcConnection).ricciTensor =
      gM.leviCivitaConnection.ricciTensor :=
    ricciTensor_eq_of_mdifferentiableAt_eq fun hY ↦
      ContinuousLinearMap.ext fun z ↦ inducedConnection_qsmcConnection_eq_leviCivita hanti hY z
  rw [congrFun heq x]

/-! #### $\xi$-Tangent Anti-Invariant Submanifolds and 1D Collapse -/

/-- On a $\xi$-tangent anti-invariant submanifold, $\phi(d\iota_x u)$ lies in both
$d\iota_x(T_x M)$ and $T_x^\perp M$, hence vanishes identically. -/
theorem φ_mfderiv_eq_zero_of_antiInvariant {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hanti : IsAntiInvariantSubmanifold B S)
    (hξ : IsXiTangent B S) (x : M) (u : TangentSpace I x) :
    B.φ (ι x) (mfderiv I I' ι x u) = 0 := by
  have hmem : B.φ (ι x) (mfderiv I I' ι x u) ∈ S.tangentSubspace x ⊓ S.normalSubspace x :=
    ⟨⟨u + S.etaSub B x u • S.xiSub B x, (φ_mfderiv_eq hξ x u).symm⟩, hanti x u⟩
  rwa [S.tangentSubspace_inf_normalSubspace_eq_bot x, Submodule.mem_bot] at hmem

/-- **Collinearity with $\xi^\top$**: on a $\xi$-tangent anti-invariant submanifold, every tangent
vector $u \in T_x M$ satisfies $u = -\eta_M(u)\xi^\top$. -/
theorem eq_neg_etaSub_smul_xiSub {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hanti : IsAntiInvariantSubmanifold B S) (hξ : IsXiTangent B S) (x : M)
    (u : TangentSpace I x) :
    u = -(S.etaSub B x u) • S.xiSub B x := by
  have h0 : mfderiv I I' ι x (u + S.etaSub B x u • S.xiSub B x) = mfderiv I I' ι x 0 := by
    rw [map_zero, ← φ_mfderiv_eq hξ x u, φ_mfderiv_eq_zero_of_antiInvariant hanti hξ x u]
  have hsum : u + S.etaSub B x u • S.xiSub B x = 0 := S.injective_mfderiv x h0
  calc u = (u + S.etaSub B x u • S.xiSub B x) - S.etaSub B x u • S.xiSub B x := by abel
    _ = -(S.etaSub B x u) • S.xiSub B x := by rw [hsum, zero_sub, neg_smul]

/-- Metric rank-$1$ identity $g_M(u, v) = -\eta_M(u)\eta_M(v)$ on a $\xi$-tangent anti-invariant
submanifold. -/
theorem metric_eq_neg_etaSub_mul_of_antiInvariant {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hanti : IsAntiInvariantSubmanifold B S)
    (hξ : IsXiTangent B S) (x : M) (u v : TangentSpace I x) :
    gM x u v = -(S.etaSub B x u * S.etaSub B x v) := by
  conv_lhs => rw [eq_neg_etaSub_smul_xiSub hanti hξ x u, eq_neg_etaSub_smul_xiSub hanti hξ x v]
  simp only [map_smul, smul_apply, smul_eq_mul, metric_xiSub_self hξ x]
  ring

/-- Pointwise $1$-dimensionality $\dim T_x M = 1$ at any point of a $\xi$-tangent anti-invariant
submanifold. -/
theorem finrank_tangentSpace_eq_one_of_antiInvariant {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hanti : IsAntiInvariantSubmanifold B S)
    (hξ : IsXiTangent B S) (x : M) :
    Module.finrank ℝ (TangentSpace I x) = 1 := by
  have hspan : Submodule.span ℝ ({S.xiSub B x} : Set (TangentSpace I x)) = ⊤ := by
    rw [eq_top_iff]
    intro u _
    rw [eq_neg_etaSub_smul_xiSub hanti hξ x u]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rw [← finrank_top, ← hspan, finrank_span_singleton (xiSub_ne_zero hξ x)]

/-- **One-dimensionality of nonempty $\xi$-tangent anti-invariant submanifolds**: every nonempty
$\xi$-tangent anti-invariant submanifold of an $(LCS)_n$-manifold has dimension $1$. -/
theorem finrank_eq_one_of_antiInvariant [Nonempty M] {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hanti : IsAntiInvariantSubmanifold B S)
    (hξ : IsXiTangent B S) :
    Module.finrank ℝ E = 1 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  rw [← TauCeti.finrank_tangentSpace (I := I) (x := x)]
  exact finrank_tangentSpace_eq_one_of_antiInvariant hanti hξ x

private theorem antiInvariant_xiSub_decomp {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hanti : IsAntiInvariantSubmanifold B S)
    (hξ : IsXiTangent B S) (x : M) (u : TangentSpace I x) :
    (0 : TangentSpace I x) = gM.leviCivitaConnection (S.xiSub B) x u ∧
      B.α (ι x) • B.φ (ι x) (mfderiv I I' ι x u) = S.secondFundForm x u (S.xiSub B x) := by
  refine S.eq_of_tangent_add_normal (Submodule.smul_mem _ _ (hanti x u))
    (S.secondFundForm_mem_normalSubspace x u _) ?_
  rw [map_zero, zero_add]
  exact gauss_xiSub hξ x u

/-- **Parallelism of $\xi^\top$** ($\nabla_u \xi^\top = 0$) on a $\xi$-tangent anti-invariant
submanifold. -/
theorem leviCivitaConnection_xiSub_of_antiInvariant {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hanti : IsAntiInvariantSubmanifold B S)
    (hξ : IsXiTangent B S) (x : M) (u : TangentSpace I x) :
    gM.leviCivitaConnection (S.xiSub B) x u = 0 :=
  (antiInvariant_xiSub_decomp hanti hξ x u).1.symm

/-- Normal Gauss relation $h(u, \xi^\top) = \alpha(\iota(x))\phi(d\iota_x u)$ on a $\xi$-tangent
anti-invariant submanifold. -/
theorem secondFundForm_xiSub_of_antiInvariant {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hanti : IsAntiInvariantSubmanifold B S)
    (hξ : IsXiTangent B S) (x : M) (u : TangentSpace I x) :
    S.secondFundForm x u (S.xiSub B x) = B.α (ι x) • B.φ (ι x) (mfderiv I I' ι x u) :=
  (antiInvariant_xiSub_decomp hanti hξ x u).2.symm

/-- Vanishing of $h(u, \xi^\top)$ on a $\xi$-tangent anti-invariant submanifold. -/
theorem secondFundForm_xiSub_eq_zero_of_antiInvariant {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hanti : IsAntiInvariantSubmanifold B S)
    (hξ : IsXiTangent B S) (x : M) (u : TangentSpace I x) :
    S.secondFundForm x u (S.xiSub B x) = 0 := by
  rw [secondFundForm_xiSub_of_antiInvariant hanti hξ,
    φ_mfderiv_eq_zero_of_antiInvariant hanti hξ, smul_zero]

/-- Every $\xi$-tangent anti-invariant submanifold is totally geodesic ($h = 0$). -/
theorem isTotallyGeodesic_of_antiInvariant {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hanti : IsAntiInvariantSubmanifold B S)
    (hξ : IsXiTangent B S) :
    S.IsTotallyGeodesic := by
  intro x u v
  rw [eq_neg_etaSub_smul_xiSub hanti hξ x v, map_smul,
    secondFundForm_xiSub_eq_zero_of_antiInvariant hanti hξ x u, smul_zero]

/-- **Vanishing of the metric Lie derivative along $\xi^\top$** on a $\xi$-tangent anti-invariant
submanifold: $(\mathcal{L}_{\xi^\top} g_M)(u, v) = 0$. -/
theorem lieDerivMetric_xiSub_of_antiInvariant {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hanti : IsAntiInvariantSubmanifold B S)
    (hξ : IsXiTangent B S) (x : M) (u v : TangentSpace I x) :
    gM.lieDerivMetric gM.leviCivitaConnection (S.xiSub B) x u v = 0 := by
  rw [gM.lieDerivMetric_apply, leviCivitaConnection_xiSub_of_antiInvariant hanti hξ x u,
    leviCivitaConnection_xiSub_of_antiInvariant hanti hξ x v, map_zero, zero_apply, map_zero,
    add_zero]

/-- On a $\xi$-tangent anti-invariant submanifold, `S.xiSub B` is a Killing vector field for
`(gM, gM.leviCivitaConnection)`. -/
theorem isKillingField_xiSub_of_antiInvariant {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hanti : IsAntiInvariantSubmanifold B S)
    (hξ : IsXiTangent B S) :
    gM.IsKillingField gM.leviCivitaConnection (S.xiSub B) := by
  rw [gM.isKillingField_def]
  intro x
  ext u v
  exact lieDerivMetric_xiSub_of_antiInvariant hanti hξ x u v

/-- **Vanishing of the Riemannian curvature tensor** on a Hausdorff $\xi$-tangent anti-invariant
submanifold. -/
theorem curvatureTensor_eq_zero_of_antiInvariant [T2Space M] {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hanti : IsAntiInvariantSubmanifold B S)
    (hξ : IsXiTangent B S) (x : M) (u v w : TangentSpace I x) :
    gM.leviCivitaConnection.curvatureTensor x u v w = 0 := by
  have h1 : Module.finrank ℝ (TangentSpace I x) ≤ 1 :=
    (finrank_tangentSpace_eq_one_of_antiInvariant hanti hξ x).le
  rw [gM.leviCivitaConnection.curvatureTensor_eq_zero_of_finrank_le_one x h1]
  simp

/-- **Vanishing of $R(u, v)\xi^\top$** on a Hausdorff $\xi$-tangent anti-invariant submanifold. -/
theorem curvatureTensor_xiSub_of_antiInvariant [T2Space M] {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hanti : IsAntiInvariantSubmanifold B S)
    (hξ : IsXiTangent B S) (x : M) (u v : TangentSpace I x) :
    gM.leviCivitaConnection.curvatureTensor x u v (S.xiSub B x) = 0 :=
  curvatureTensor_eq_zero_of_antiInvariant hanti hξ x u v (S.xiSub B x)

/-- **Vanishing of the Riemannian Ricci tensor** on a Hausdorff $\xi$-tangent anti-invariant
submanifold. -/
theorem ricciTensor_eq_zero_of_antiInvariant [T2Space M] {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hanti : IsAntiInvariantSubmanifold B S)
    (hξ : IsXiTangent B S) (x : M) (u v : TangentSpace I x) :
    gM.leviCivitaConnection.ricciTensor x u v = 0 := by
  have h1 : Module.finrank ℝ E ≤ 1 := by
    rw [← TauCeti.finrank_tangentSpace (I := I) (x := x)]
    exact (finrank_tangentSpace_eq_one_of_antiInvariant hanti hξ x).le
  rw [gM.leviCivitaConnection.ricciTensor_eq_zero_of_finrank_le_one x h1]
  simp

/-- **Vanishing of $S(u, \xi^\top)$** on a Hausdorff $\xi$-tangent anti-invariant submanifold. -/
theorem ricciTensor_xiSub_of_antiInvariant [T2Space M] {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hanti : IsAntiInvariantSubmanifold B S)
    (hξ : IsXiTangent B S) (x : M) (u : TangentSpace I x) :
    gM.leviCivitaConnection.ricciTensor x u (S.xiSub B x) = 0 :=
  ricciTensor_eq_zero_of_antiInvariant hanti hξ x u (S.xiSub B x)

/-- **Parallelism of $\xi^\top$ under the induced quarter-symmetric metric connection**
($\overline{\nabla}_u \xi^\top = 0$) on a $\xi$-tangent anti-invariant submanifold. -/
theorem inducedQsmc_xiSub_of_antiInvariant {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hanti : IsAntiInvariantSubmanifold B S)
    (hξ : IsXiTangent B S) (x : M) (u : TangentSpace I x) :
    S.inducedConnection B.qsmcConnection (S.xiSub B) x u = 0 := by
  rw [inducedConnection_qsmcConnection_eq_leviCivita hanti (S.mdifferentiableAt_xiSub B x) u,
    leviCivitaConnection_xiSub_of_antiInvariant hanti hξ x u]

/-- **Vanishing of $(\overline{\mathcal{L}}_{\xi^\top} g_M)(u, v)$** on a $\xi$-tangent
anti-invariant submanifold. -/
theorem lieDerivMetric_inducedQsmc_xiSub_of_antiInvariant {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hanti : IsAntiInvariantSubmanifold B S)
    (hξ : IsXiTangent B S) (x : M) (u v : TangentSpace I x) :
    gM.lieDerivMetric (S.inducedConnection B.qsmcConnection) (S.xiSub B) x u v = 0 := by
  rw [gM.lieDerivMetric_apply, inducedQsmc_xiSub_of_antiInvariant hanti hξ x u,
    inducedQsmc_xiSub_of_antiInvariant hanti hξ x v, map_zero, zero_apply, map_zero, add_zero]

/-- On a $\xi$-tangent anti-invariant submanifold, `S.xiSub B` is a Killing vector field with
respect to `S.inducedConnection B.qsmcConnection`. -/
theorem isKillingField_inducedQsmc_xiSub_of_antiInvariant {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hanti : IsAntiInvariantSubmanifold B S)
    (hξ : IsXiTangent B S) :
    gM.IsKillingField (S.inducedConnection B.qsmcConnection) (S.xiSub B) := by
  rw [gM.isKillingField_def]
  intro x
  ext u v
  exact lieDerivMetric_inducedQsmc_xiSub_of_antiInvariant hanti hξ x u v

/-- Vanishing of the Ricci tensor of `S.inducedConnection B.qsmcConnection` on a Hausdorff
$\xi$-tangent anti-invariant submanifold in a Hausdorff ambient manifold. -/
theorem ricciTensor_inducedQsmc_eq_zero_of_antiInvariant [T2Space M] [T2Space M']
    {B : LCSBaseStructure g} {S : SemiRiemannianSubmanifold g gM ι}
    (hanti : IsAntiInvariantSubmanifold B S) (hξ : IsXiTangent B S) (x : M)
    (v w : TangentSpace I x) :
    (S.inducedConnection B.qsmcConnection).ricciTensor x v w = 0 := by
  rw [ricciTensor_inducedQsmc_eq_leviCivita_of_antiInvariant hanti x v w,
    ricciTensor_eq_zero_of_antiInvariant hanti hξ x v w]

end AntiInvariantSubmanifold

end Papers.arxiv_1707_06815
