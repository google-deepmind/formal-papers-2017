module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shyamal Kumar Hui, Laurian-Ioan Piscoran, and Tanumoy Pal, "Invariant submanifolds of
(LCS)_n-Manifolds with respect to quarter symmetric metric connection", arXiv:1706.09159 (v1),
https://arxiv.org/abs/1706.09159v1. Original paper copyright (c) 2017 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_1706_09159.Preliminaries

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Invariant Submanifolds of `(LCS)_n`-Manifolds Under Quarter-Symmetric Metric Connections

Formalization of the general extrinsic and curvature theory of Section 4 of Shyamal Kumar Hui,
Laurian-Ioan Piscoran, and Tanumoy Pal, *Invariant submanifolds of $(LCS)_n$-Manifolds with respect
to quarter symmetric metric connection* (`arXiv:1706.09159v1`).

## Main declarations

- `IsInvariantSubmanifold.pullback_qsmcConnection_pushforwardVec_eq`:
  Gauss formula for the ambient quarter-symmetric metric connection `S.qsmcConnection`.
- `IsInvariantSubmanifold.inducedConn_qsmcConnection_eq`,
  `IsInvariantSubmanifold.inducedConn_qsmcConnection_apply`,
  `IsInvariantSubmanifold.isQuarterSymmetricMetricConnection_inducedConn`:
  identification of the induced connection from `S.qsmcConnection` with the intrinsic
  quarter-symmetric metric connection `hinv.inducedLCS.qsmcConnection`.
- `IsInvariantSubmanifold.secondFundForm_qsmcConnection_eq`,
  `IsInvariantSubmanifold.invariantSubmanifold_qsmc_and_secondFundForm`:
  equality `σ̄ = σ` of the second fundamental forms for `S.qsmcConnection` and
  `S.g.leviCivitaConnection` (Theorem 4.1).
- `IsInvariantSubmanifold.meanCurvature_qsmcConnection_eq`,
  `IsInvariantSubmanifold.isMinimal_qsmcConnection_iff`,
  `IsInvariantSubmanifold.isTotallyUmbilical_qsmcConnection_iff`,
  `IsInvariantSubmanifold.isTotallyGeodesic_qsmcConnection_iff`:
  invariance of mean curvature (Theorem 4.2), minimality (Corollary 4.1), total umbilicity
  (Corollary 4.2), and total geodesicity.
- `IsInvariantSubmanifold.secondFundForm_qsmcConnection_ξ_right`,
  `IsInvariantSubmanifold.submanifoldShapeOp_qsmcConnection_eq`,
  `IsInvariantSubmanifold.normalConn_qsmcConnection_eq`,
  `IsInvariantSubmanifold.pullback_qsmcConnection_normal_eq`:
  Reeb annihilation `σ̄(u, ξ_M) = 0`, equality of shape operators and normal connections on normal
  sections, and the Weingarten formula for `S.qsmcConnection`.
- `IsInvariantSubmanifold.tanPull_curvatureTensor_qsmcConnection_intrinsic`,
  `IsInvariantSubmanifold.tanPull_curvatureTensor_qsmcConnection_eq`,
  `IsInvariantSubmanifold.norProj_curvatureTensor_qsmcConnection_eq`:
  repaired tangential and normal Gauss--Codazzi curvature equations for `S.qsmcConnection`
  (Theorem 4.3).
- `Papers.arxiv_1706_09159.exists_counterexample_printed_qsmc_gauss_tan`: concrete
  `2`-dimensional invariant submanifold of a `4`-dimensional `(LCS)_4`-manifold (`m = 2 < n = 4`)
  refuting the printed `Z` index in `+ η(Z) ∇_X φ Z - η(Z) ∇_Y φ Z` in Eq. `(4.12)`.

## Source correspondence

- `main.tex` (`arXiv:1706.09159v1`):
  - Section 4, Eqs. `(4.1)`–`(4.5)` & Theorem 4.1 (`lines 511–536`):
    `pullback_qsmcConnection_pushforwardVec_eq`, `inducedConn_qsmcConnection_apply`,
    `secondFundForm_qsmcConnection_eq`, `invariantSubmanifold_qsmc_and_secondFundForm`.
  - Section 4, Theorem 4.2 & Corollaries 4.1–4.2 (`lines 539–558`):
    `meanCurvature_qsmcConnection_eq`, `isMinimal_qsmcConnection_iff`,
    `isTotallyUmbilical_qsmcConnection_iff`.
  - Section 4, Eqs. `(4.10)`–`(4.11)` (`lines 660–673`):
    `secondFundForm_qsmcConnection_ξ_right`, `pullback_qsmcConnection_normal_eq`.
  - Section 4, Theorem 4.3, Eqs. `(4.12)`–`(4.13)` (`lines 675–716`):
    `tanPull_curvatureTensor_qsmcConnection_eq`, `norProj_curvatureTensor_qsmcConnection_eq`,
    `exists_counterexample_printed_qsmc_gauss_tan`.

## Formalization notes

- In Theorem 4.3, Eqs. `(4.12)`–`(4.13)` (`main.tex:680–694`), differentiating
  `η(Z) φ(Y)` along `X` and `η(Z) φ(X)` along `Y` produces
  `+ η(Z) ∇_X(φ Y) - η(Z) ∇_Y(φ X)` tangential terms and
  `+ η(Z) σ(X, φ Y) - η(Z) σ(Y, φ X)` normal terms (which cancel identically by
  `σ(X, φ Y) = σ(X, Y) = σ(Y, X) = σ(Y, φ X)`), whereas Eqs. `(4.12)`–`(4.13)` print `φ Z` in place
  of `φ Y` and `φ X` (and `\widetilde{R}` where `R = R_M` is meant). Proved in repaired form as
  `tanPull_curvatureTensor_qsmcConnection_eq` and `norProj_curvatureTensor_qsmcConnection_eq`, with
  tangential counterexample `exists_counterexample_printed_qsmc_gauss_tan` here and normal
  counterexample in `Papers.arxiv_1706_09159.CylinderCounterexamples`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function Manifold Module Set TauCeti.Manifold
  TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1706_09159

namespace IsInvariantSubmanifold

section ExtrinsicQSMC

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]
  {S : LorentzianConcircularStructure J N}
  {gM : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {f : C^∞⟮I, M; J, N⟯}

/-- **Gauss formula for the quarter-symmetric metric connection**: for any
vector field `Y` on `M` differentiable at `x`,
`(f^* ∇̄)_u (df Y) = df_x (∇̄^M_u Y) + σ̄(u, Y x)`. -/
theorem pullback_qsmcConnection_pushforwardVec_eq (hinv : IsInvariantSubmanifold S gM f)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    ((S.qsmcConnection.pullback I f) (pushforwardVec f Y) x u : TangentSpace J (f x)) =
      mfderiv I J f x (inducedConn S.qsmcConnection gM S.g f hinv.isometric Y x u) +
        secondFundForm S.qsmcConnection gM S.g f x u (Y x) :=
  pullback_pushforwardVec_eq_add_secondFundForm S.qsmcConnection gM S.g f hinv.isometric hY u

/-- **Induced quarter-symmetric connection formula**: on an invariant submanifold,
`∇̄^M_u Y = ∇^M_u Y + η_M(Y x) • φ_M(u) - gM(φ_M u, Y x) • ξ_M`. -/
theorem inducedConn_qsmcConnection_apply (hinv : IsInvariantSubmanifold S gM f)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    inducedConn S.qsmcConnection gM S.g f hinv.isometric Y x u =
      gM.leviCivitaConnection Y x u +
        hinv.inducedLCS.η x (Y x) • hinv.inducedLCS.φ x u -
        gM x (hinv.inducedLCS.φ x u) (Y x) • hinv.ξ x := by
  rw [LorentzianConcircularStructure.qsmcConnection_def,
    inducedConn_addOneForm S.g.leviCivitaConnection gM S.g f hinv.isometric S.qsmcOneForm hY u,
    inducedConn_leviCivitaConnection_eq gM S.g f hinv.isometric hY u,
    S.qsmcOneForm_apply, tanPull_sub, tanPull_smul, tanPull_smul, hinv.tanPull_φ_mfderiv,
    ← hinv.ξ_def, ← hinv.inducedLCS_η_apply, ← hinv.mfderiv_inducedLCS_φ,
    (isPseudoIsometricImmersion_def gM S.g f).mp hinv.isometric, add_sub_assoc]

/-- Pointwise agreement of `inducedConn S.qsmcConnection` with the canonical intrinsic
quarter-symmetric metric connection `hinv.inducedLCS.qsmcConnection`. -/
theorem inducedConn_qsmcConnection_eq (hinv : IsInvariantSubmanifold S gM f)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    inducedConn S.qsmcConnection gM S.g f hinv.isometric Y x u =
      hinv.inducedLCS.qsmcConnection Y x u := by
  rw [hinv.inducedConn_qsmcConnection_apply hY u, hinv.inducedLCS.qsmcConnection_apply,
    inducedLCS_g, inducedLCS_ξ]

/-- The connection induced on an invariant submanifold `M` from the ambient quarter-symmetric
metric connection `S.qsmcConnection` is a quarter-symmetric metric connection for
`hinv.inducedLCS`. -/
theorem isQuarterSymmetricMetricConnection_inducedConn (hinv : IsInvariantSubmanifold S gM f) :
    hinv.inducedLCS.IsQuarterSymmetricMetricConnection
      (inducedConn S.qsmcConnection gM S.g f hinv.isometric) := by
  rw [LorentzianConcircularStructure.isQuarterSymmetricMetricConnection_iff]
  refine ⟨?_, fun x u v ↦ ?_⟩
  · rw [inducedLCS_g]
    exact inducedConn_isMetricCompatible S.qsmcConnection gM S.g f
      S.qsmcConnection_isMetricCompatible hinv.isometric
  · rw [torsion_apply_eq_extend,
      hinv.inducedConn_qsmcConnection_eq (mdifferentiableAt_extend I EM v) (extend EM u x),
      hinv.inducedConn_qsmcConnection_eq (mdifferentiableAt_extend I EM u) (extend EM v x),
      ← torsion_apply_eq_extend]
    exact hinv.inducedLCS.qsmcConnection_torsion x u v

/-- On an invariant submanifold, the second fundamental form with respect to `S.qsmcConnection`
equals the second fundamental form with respect to `S.g.leviCivitaConnection`. -/
@[simp, grind =]
theorem secondFundForm_qsmcConnection_eq (hinv : IsInvariantSubmanifold S gM f)
    (x : M) (u v : TangentSpace I x) :
    secondFundForm S.qsmcConnection gM S.g f x u v =
      secondFundForm S.g.leviCivitaConnection gM S.g f x u v := by
  rw [LorentzianConcircularStructure.qsmcConnection_def]
  refine secondFundForm_addOneForm_eq S.g.leviCivitaConnection gM S.g f S.qsmcOneForm
    (fun y a b ↦ ?_) x u v
  rw [S.qsmcOneForm_apply, norProj_sub, norProj_smul, norProj_smul,
    hinv.norProj_φ_mfderiv, hinv.norProj_ξ, smul_zero, smul_zero, sub_self]

/-- On an invariant submanifold `M` of an `(LCS)_n`-manifold `S`:
1. the induced connection from `S.qsmcConnection` is a quarter-symmetric metric connection on `M`;
2. the second fundamental forms with respect to `S.qsmcConnection` and `S.g.leviCivitaConnection`
   coincide everywhere. -/
theorem invariantSubmanifold_qsmc_and_secondFundForm (hinv : IsInvariantSubmanifold S gM f) :
    hinv.inducedLCS.IsQuarterSymmetricMetricConnection
        (inducedConn S.qsmcConnection gM S.g f hinv.isometric) ∧
      ∀ (x : M) (u v : TangentSpace I x),
        secondFundForm S.qsmcConnection gM S.g f x u v =
          secondFundForm S.g.leviCivitaConnection gM S.g f x u v :=
  ⟨hinv.isQuarterSymmetricMetricConnection_inducedConn, hinv.secondFundForm_qsmcConnection_eq⟩

/-- Symmetry of the second fundamental form of `S.qsmcConnection` on an invariant submanifold. -/
theorem secondFundForm_qsmcConnection_comm (hinv : IsInvariantSubmanifold S gM f)
    (x : M) (u v : TangentSpace I x) :
    secondFundForm S.qsmcConnection gM S.g f x u v =
      secondFundForm S.qsmcConnection gM S.g f x v u := by
  rw [hinv.secondFundForm_qsmcConnection_eq, hinv.secondFundForm_qsmcConnection_eq,
    secondFundForm_comm_of_torsion_eq_zero S.g.leviCivitaConnection gM S.g f
      S.g.isLeviCivitaConnection_leviCivitaConnection.torsion hinv.isometric]

/-- The mean curvature vector of an invariant submanifold of an `(LCS)_n`-manifold is invariant
under replacing `S.g.leviCivitaConnection` by `S.qsmcConnection`. -/
@[simp, grind =]
theorem meanCurvature_qsmcConnection_eq (hinv : IsInvariantSubmanifold S gM f) (x : M) :
    meanCurvature S.qsmcConnection gM S.g f hinv.isometric x =
      meanCurvature S.g.leviCivitaConnection gM S.g f hinv.isometric x :=
  meanCurvature_eq_of_secondFundForm_eq gM S.g f hinv.isometric
    (hinv.secondFundForm_qsmcConnection_eq x)

/-- An invariant submanifold of an `(LCS)_n`-manifold is minimal with respect to
`S.qsmcConnection` if and only if it is minimal with respect to `S.g.leviCivitaConnection`. -/
theorem isMinimal_qsmcConnection_iff (hinv : IsInvariantSubmanifold S gM f) :
    IsMinimal S.qsmcConnection gM S.g f hinv.isometric ↔
      IsMinimal S.g.leviCivitaConnection gM S.g f hinv.isometric :=
  isMinimal_iff_of_secondFundForm_eq gM S.g f hinv.isometric hinv.secondFundForm_qsmcConnection_eq

/-- An invariant submanifold of an `(LCS)_n`-manifold is totally umbilical with respect to
`S.qsmcConnection` if and only if it is totally umbilical with respect to
`S.g.leviCivitaConnection`. -/
theorem isTotallyUmbilical_qsmcConnection_iff (hinv : IsInvariantSubmanifold S gM f) :
    IsTotallyUmbilical S.qsmcConnection gM S.g f hinv.isometric ↔
      IsTotallyUmbilical S.g.leviCivitaConnection gM S.g f hinv.isometric :=
  isTotallyUmbilical_iff_of_secondFundForm_eq gM S.g f hinv.isometric
    hinv.secondFundForm_qsmcConnection_eq

/-- Equivalence of total geodesicity with respect to `S.qsmcConnection` and
`S.g.leviCivitaConnection` on an invariant submanifold. -/
theorem isTotallyGeodesic_qsmcConnection_iff (hinv : IsInvariantSubmanifold S gM f) :
    IsTotallyGeodesic S.qsmcConnection gM S.g f ↔
      IsTotallyGeodesic S.g.leviCivitaConnection gM S.g f := by
  rw [isTotallyGeodesic_iff, isTotallyGeodesic_iff]
  exact forall_congr' fun x ↦ forall_congr' fun u ↦ forall_congr' fun v ↦ by
    rw [hinv.secondFundForm_qsmcConnection_eq]

/-- Vanishing `σ̄(u, ξ_M) = 0` of the quarter-symmetric second fundamental form along `ξ_M` on the
right. -/
@[grind =]
theorem secondFundForm_qsmcConnection_ξ_right (hinv : IsInvariantSubmanifold S gM f)
    (x : M) (u : TangentSpace I x) :
    secondFundForm S.qsmcConnection gM S.g f x u (hinv.ξ x) = 0 := by
  rw [hinv.secondFundForm_qsmcConnection_eq, hinv.secondFundForm_ξ_right]

/-- Vanishing `σ̄(ξ_M, u) = 0` of the quarter-symmetric second fundamental form along `ξ_M` on the
left. -/
@[grind =]
theorem secondFundForm_qsmcConnection_ξ_left (hinv : IsInvariantSubmanifold S gM f)
    (x : M) (u : TangentSpace I x) :
    secondFundForm S.qsmcConnection gM S.g f x (hinv.ξ x) u = 0 := by
  rw [hinv.secondFundForm_qsmcConnection_eq, hinv.secondFundForm_ξ_left]

/-- Equality of shape operators `Ā_V = A_V` on an invariant submanifold. -/
@[simp, grind =]
theorem submanifoldShapeOp_qsmcConnection_eq (hinv : IsInvariantSubmanifold S gM f)
    (x : M) (V : TangentSpace J (f x)) (u : TangentSpace I x) :
    submanifoldShapeOp S.qsmcConnection gM S.g f hinv.isometric x V u =
      submanifoldShapeOp S.g.leviCivitaConnection gM S.g f hinv.isometric x V u :=
  submanifoldShapeOp_eq_of_secondFundForm_eq gM S.g f hinv.isometric
    (hinv.secondFundForm_qsmcConnection_eq x) V u

/-- Equality of ambient pullback connections `(f^* ∇̄)_u V = (f^* ∇)_u V` on any section `V` of
`f *ᵖ TN` that is normal at `x`. -/
theorem pullback_qsmcConnection_eq_of_isNormalAt (hinv : IsInvariantSubmanifold S gM f)
    {V : Π y : M, ((f : M → N) *ᵖ (TangentSpace J)) y} {x : M}
    (hVn : IsNormalAt S.g f x (V x))
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (V y)) x)
    (u : TangentSpace I x) :
    ((S.qsmcConnection.pullback I f) V x u : TangentSpace J (f x)) =
      ((S.g.leviCivitaConnection.pullback I f) V x u : TangentSpace J (f x)) := by
  rw [← sub_eq_zero, LorentzianConcircularStructure.qsmcConnection_def]
  let Vx : TangentSpace J (f x) := V x
  have hVn' : IsNormalAt S.g f x Vx := hVn
  have hdiff : ((S.g.leviCivitaConnection.addOneForm S.qsmcOneForm).pullback I f V x u :
      TangentSpace J (f x)) -
    ((S.g.leviCivitaConnection.pullback I f) V x u : TangentSpace J (f x)) =
      S.qsmcOneForm (f x) Vx (mfderiv I J f x u) :=
    pullback_addOneForm_sub S.g.leviCivitaConnection f S.qsmcOneForm hV u
  change ((S.g.leviCivitaConnection.addOneForm S.qsmcOneForm).pullback I f V x u :
      TangentSpace J (f x)) -
    ((S.g.leviCivitaConnection.pullback I f) V x u : TangentSpace J (f x)) = 0
  rw [hdiff, S.qsmcOneForm_apply, hinv.η_of_isNormalAt hVn', zero_smul,
    ← hinv.mfderiv_inducedLCS_φ, S.g.apply_comm,
    (isNormalAt_def S.g f x Vx).mp hVn' (hinv.inducedLCS.φ x u), zero_smul, sub_self]
  rfl

/-- Equality of normal connections `∇̄^⊥_u V = ∇^⊥_u V` for any section `V` normal at `x`. -/
theorem normalConn_qsmcConnection_eq (hinv : IsInvariantSubmanifold S gM f)
    {V : Π y : M, TangentSpace J (f y)} {x : M}
    (hVn : IsNormalAt S.g f x (V x))
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (V y)) x)
    (u : TangentSpace I x) :
    normalConn S.qsmcConnection gM S.g f V x u =
      normalConn S.g.leviCivitaConnection gM S.g f V x u := by
  rw [LorentzianConcircularStructure.qsmcConnection_def]
  refine normalConn_addOneForm_eq S.g.leviCivitaConnection gM S.g f S.qsmcOneForm hV u ?_
  rw [S.qsmcOneForm_apply, hinv.η_of_isNormalAt hVn, zero_smul, ← hinv.mfderiv_inducedLCS_φ,
    S.g.apply_comm, (isNormalAt_def S.g f x (V x)).mp hVn (hinv.inducedLCS.φ x u), zero_smul,
    sub_self]

/-- **Weingarten formula for the quarter-symmetric metric connection**: for any differentiable
normal section `V`, `(f^* ∇̄)_u V = -df_x (A_{V x} u) + ∇^⊥_u V`. -/
theorem pullback_qsmcConnection_normal_eq (hinv : IsInvariantSubmanifold S gM f)
    {V : Π y : M, ((f : M → N) *ᵖ (TangentSpace J)) y}
    (hVn : IsNormalSection S.g f V) {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (V y)) x)
    (u : TangentSpace I x) :
    ((S.qsmcConnection.pullback I f) V x u : TangentSpace J (f x)) =
      -(mfderiv I J f x
          (submanifoldShapeOp S.g.leviCivitaConnection gM S.g f hinv.isometric x (V x) u)) +
        normalConn S.g.leviCivitaConnection gM S.g f V x u := by
  let V' : Π y : M, TangentSpace J (f y) := fun y ↦ V y
  have hVn_x : IsNormalAt S.g f x (V' x) := (isNormalSection_def S.g f V).mp hVn x
  have hw := pullback_normal_eq_neg_submanifoldShapeOp_add_normalConn S.qsmcConnection gM S.g f
    S.qsmcConnection_isMetricCompatible hinv.isometric hVn hV u
  change ((S.qsmcConnection.pullback I f) V x u : TangentSpace J (f x)) =
    -(mfderiv I J f x
        (submanifoldShapeOp S.g.leviCivitaConnection gM S.g f hinv.isometric x (V' x) u)) +
      normalConn S.g.leviCivitaConnection gM S.g f V' x u
  rw [hw]
  change -(mfderiv I J f x
      (submanifoldShapeOp S.qsmcConnection gM S.g f hinv.isometric x (V' x) u)) +
      normalConn S.qsmcConnection gM S.g f V' x u = _
  rw [hinv.submanifoldShapeOp_qsmcConnection_eq, hinv.normalConn_qsmcConnection_eq hVn_x hV u]

end ExtrinsicQSMC

/-! ### Gauss and Codazzi Curvature Equations for `qsmcConnection` (Theorem 4.3) -/

section GaussCodazziQSMC

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N] [T2Space N]
  {S : LorentzianConcircularStructure J N}
  {gM : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {f : C^∞⟮I, M; J, N⟯}

/-- Equality of curvature tensors of `inducedConn S.qsmcConnection` and
`hinv.inducedLCS.qsmcConnection` on an invariant submanifold. -/
theorem curvatureTensor_inducedConn_qsmcConnection_eq (hinv : IsInvariantSubmanifold S gM f)
    (x : M) (u v w : TangentSpace I x) :
    (inducedConn S.qsmcConnection gM S.g f hinv.isometric).curvatureTensor x u v w =
      hinv.inducedLCS.qsmcConnection.curvatureTensor x u v w := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I EM ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I EM ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I EM ∞ w
  let cov₁ := inducedConn S.qsmcConnection gM S.g f hinv.isometric
  let cov₂ := hinv.inducedLCS.qsmcConnection
  have hZ1 : CMDiff (∞ + 1) (T% Z) := by simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using hZ
  have hYZ : (fun y ↦ cov₁ Z y (Y y)) = fun y ↦ cov₂ Z y (Y y) :=
    funext fun y ↦ hinv.inducedConn_qsmcConnection_eq (hZ.mdifferentiable (by simp) y) (Y y)
  have hXZ : (fun y ↦ cov₁ Z y (X y)) = fun y ↦ cov₂ Z y (X y) :=
    funext fun y ↦ hinv.inducedConn_qsmcConnection_eq (hZ.mdifferentiable (by simp) y) (X y)
  have hdYZ : MDiffAt (T% fun y ↦ cov₂ Z y (Y y)) x :=
    (cov₂.contMDiff_apply hY hZ1).mdifferentiable (by simp) x
  have hdXZ : MDiffAt (T% fun y ↦ cov₂ Z y (X y)) x :=
    (cov₂.contMDiff_apply hX hZ1).mdifferentiable (by simp) x
  rw [cov₁.curvatureTensor_apply x hX hY hZ, cov₂.curvatureTensor_apply x hX hY hZ,
    cov₁.curvatureOperator_apply, cov₂.curvatureOperator_apply, hYZ, hXZ,
    hinv.inducedConn_qsmcConnection_eq hdYZ (X x),
    hinv.inducedConn_qsmcConnection_eq hdXZ (Y x),
    hinv.inducedConn_qsmcConnection_eq (hZ.mdifferentiable (by simp) x) (mlieBracket I X Y x)]

/-- **Intrinsic Gauss curvature equation** for `S.qsmcConnection` on an invariant submanifold:
`tanPull(R̄(df u, df v) df w) = R̄_M(u, v) w - A_{σ(v, w)} u + A_{σ(u, w)} v`. -/
theorem tanPull_curvatureTensor_qsmcConnection_intrinsic (hinv : IsInvariantSubmanifold S gM f)
    (x : M) (u v w : TangentSpace I x) :
    tanPull gM S.g f x
        (S.qsmcConnection.curvatureTensor (f x)
          (mfderiv I J f x u) (mfderiv I J f x v) (mfderiv I J f x w)) =
      hinv.inducedLCS.qsmcConnection.curvatureTensor x u v w -
        submanifoldShapeOp S.g.leviCivitaConnection gM S.g f hinv.isometric x
          (secondFundForm S.g.leviCivitaConnection gM S.g f x v w) u +
        submanifoldShapeOp S.g.leviCivitaConnection gM S.g f hinv.isometric x
          (secondFundForm S.g.leviCivitaConnection gM S.g f x u w) v := by
  rw [tanPull_curvatureTensor_eq S.qsmcConnection gM S.g f hinv.isometric
      S.qsmcConnection_isMetricCompatible x u v w,
    hinv.curvatureTensor_inducedConn_qsmcConnection_eq x u v w,
    hinv.submanifoldShapeOp_qsmcConnection_eq, hinv.submanifoldShapeOp_qsmcConnection_eq,
    hinv.secondFundForm_qsmcConnection_eq, hinv.secondFundForm_qsmcConnection_eq]

/-- **Tangential Gauss curvature equation** for `S.qsmcConnection` on an invariant submanifold:
for smooth tangent vector fields `X, Y, Z` on `M`, the tangential projection of
`S.qsmcConnection.curvatureTensor (f x) (df X) (df Y) (df Z)` expands in terms of the intrinsic
Levi-Civita curvature `R_M`, Levi-Civita connection `∇ = gM.leviCivitaConnection`, shape operator
`A`, and second fundamental form `σ`, with `+ η_M(Z) • ∇_X(φ_M Y) - η_M(Z) • ∇_Y(φ_M X)`. -/
theorem tanPull_curvatureTensor_qsmcConnection_eq (hinv : IsInvariantSubmanifold S gM f)
    {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    let _ : ContMDiffCovariantDerivative gM.leviCivitaConnection ∞ :=
      gM.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    tanPull gM S.g f x
        (S.qsmcConnection.curvatureTensor (f x)
          (mfderiv I J f x (X x)) (mfderiv I J f x (Y x)) (mfderiv I J f x (Z x))) =
      gM.leviCivitaConnection.curvatureTensor x (X x) (Y x) (Z x) +
        hinv.inducedLCS.η x (gM.leviCivitaConnection Z x (Y x)) • hinv.inducedLCS.φ x (X x) -
        hinv.inducedLCS.η x (gM.leviCivitaConnection Z x (X x)) • hinv.inducedLCS.φ x (Y x) -
        gM x (hinv.inducedLCS.φ x (X x)) (gM.leviCivitaConnection Z x (Y x)) • hinv.ξ x +
        gM x (hinv.inducedLCS.φ x (Y x)) (gM.leviCivitaConnection Z x (X x)) • hinv.ξ x -
        submanifoldShapeOp S.g.leviCivitaConnection gM S.g f hinv.isometric x
          (secondFundForm S.g.leviCivitaConnection gM S.g f x (Y x) (Z x)) (X x) +
        submanifoldShapeOp S.g.leviCivitaConnection gM S.g f hinv.isometric x
          (secondFundForm S.g.leviCivitaConnection gM S.g f x (X x) (Z x)) (Y x) +
        mvfderiv I (fun y ↦ hinv.inducedLCS.η y (Z y)) x (X x) • hinv.inducedLCS.φ x (Y x) -
        mvfderiv I (fun y ↦ hinv.inducedLCS.η y (Z y)) x (Y x) • hinv.inducedLCS.φ x (X x) +
        hinv.inducedLCS.η x (Z x) •
          gM.leviCivitaConnection (fun y ↦ hinv.inducedLCS.φ y (Y y)) x (X x) -
        hinv.inducedLCS.η x (Z x) •
          gM.leviCivitaConnection (fun y ↦ hinv.inducedLCS.φ y (X y)) x (Y x) -
        mvfderiv I (fun y ↦ gM y (hinv.inducedLCS.φ y (Y y)) (Z y)) x (X x) • hinv.ξ x +
        mvfderiv I (fun y ↦ gM y (hinv.inducedLCS.φ y (X y)) (Z y)) x (Y x) • hinv.ξ x -
        ((S.α (f x) - 1) * gM x (hinv.inducedLCS.φ x (Y x)) (Z x)) • hinv.inducedLCS.φ x (X x) +
        ((S.α (f x) - 1) * gM x (hinv.inducedLCS.φ x (X x)) (Z x)) • hinv.inducedLCS.φ x (Y x) -
        hinv.inducedLCS.η x (Z x) • hinv.inducedLCS.φ x (mlieBracket I X Y x) +
        gM x (hinv.inducedLCS.φ x (mlieBracket I X Y x)) (Z x) • hinv.ξ x := by
  let _ : ContMDiffCovariantDerivative gM.leviCivitaConnection ∞ :=
    gM.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  let M_S := hinv.inducedLCS
  have hM_R : M_S.qsmcConnection.curvatureTensor x (X x) (Y x) (Z x) =
      gM.leviCivitaConnection.curvatureTensor x (X x) (Y x) (Z x) +
        M_S.η x (gM.leviCivitaConnection Z x (Y x)) • M_S.φ x (X x) -
        M_S.η x (gM.leviCivitaConnection Z x (X x)) • M_S.φ x (Y x) -
        gM x (M_S.φ x (X x)) (gM.leviCivitaConnection Z x (Y x)) • hinv.ξ x +
        gM x (M_S.φ x (Y x)) (gM.leviCivitaConnection Z x (X x)) • hinv.ξ x +
        mvfderiv I (fun y ↦ M_S.η y (Z y)) x (X x) • M_S.φ x (Y x) -
        mvfderiv I (fun y ↦ M_S.η y (Z y)) x (Y x) • M_S.φ x (X x) +
        M_S.η x (Z x) • gM.leviCivitaConnection (fun y ↦ M_S.φ y (Y y)) x (X x) -
        M_S.η x (Z x) • gM.leviCivitaConnection (fun y ↦ M_S.φ y (X y)) x (Y x) -
        mvfderiv I (fun y ↦ gM y (M_S.φ y (Y y)) (Z y)) x (X x) • hinv.ξ x +
        mvfderiv I (fun y ↦ gM y (M_S.φ y (X y)) (Z y)) x (Y x) • hinv.ξ x -
        ((S.α (f x) - 1) * gM x (M_S.φ x (Y x)) (Z x)) • M_S.φ x (X x) +
        ((S.α (f x) - 1) * gM x (M_S.φ x (X x)) (Z x)) • M_S.φ x (Y x) -
        M_S.η x (Z x) • M_S.φ x (mlieBracket I X Y x) +
        gM x (M_S.φ x (mlieBracket I X Y x)) (Z x) • hinv.ξ x := by
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    have hX_md : MDiffAt (T% X) x := hX.mdifferentiable (by simp) x
    have hY_md : MDiffAt (T% Y) x := hY.mdifferentiable (by simp) x
    have hZ_md : MDiffAt (T% Z) x := hZ.mdifferentiable (by simp) x
    have htor : gM.leviCivitaConnection Y x (X x) - gM.leviCivitaConnection X x (Y x) =
        mlieBracket I X Y x :=
      (gM.leviCivitaConnection.torsion_eq_zero_iff.mp
        gM.isLeviCivitaConnection_leviCivitaConnection.torsion) hX_md hY_md
    have hbr_φ : M_S.φ x (mlieBracket I X Y x) =
        M_S.φ x (gM.leviCivitaConnection Y x (X x)) -
          M_S.φ x (gM.leviCivitaConnection X x (Y x)) := by
      rw [← htor, map_sub]
    have hd_ηX : mvfderiv I (fun y ↦ M_S.η y (Z y)) x (X x) =
        M_S.α x * (M_S.g x (X x) (Z x) + M_S.η x (X x) * M_S.η x (Z x)) +
          M_S.η x (M_S.g.leviCivitaConnection Z x (X x)) :=
      eq_add_of_sub_eq (M_S.covDerivEta_eq hZ x (X x))
    have hd_ηY : mvfderiv I (fun y ↦ M_S.η y (Z y)) x (Y x) =
        M_S.α x * (M_S.g x (Y x) (Z x) + M_S.η x (Y x) * M_S.η x (Z x)) +
          M_S.η x (M_S.g.leviCivitaConnection Z x (Y x)) :=
      eq_add_of_sub_eq (M_S.covDerivEta_eq hZ x (Y x))
    have hφY_sm := M_S.contMDiff_φ_apply hY
    have hφX_sm := M_S.contMDiff_φ_apply hX
    have hd_gXY : mvfderiv I (fun y ↦ gM y (M_S.φ y (Y y)) (Z y)) x (X x) =
        gM x (gM.leviCivitaConnection (fun y ↦ M_S.φ y (Y y)) x (X x)) (Z x) +
          gM x (M_S.φ x (Y x)) (gM.leviCivitaConnection Z x (X x)) :=
      gM.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
        (hφY_sm.mdifferentiable (by simp) x) hZ_md (X x)
    have hd_gYX : mvfderiv I (fun y ↦ gM y (M_S.φ y (X y)) (Z y)) x (Y x) =
        gM x (gM.leviCivitaConnection (fun y ↦ M_S.φ y (X y)) x (Y x)) (Z x) +
          gM x (M_S.φ x (X x)) (gM.leviCivitaConnection Z x (Y x)) :=
      gM.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
        (hφX_sm.mdifferentiable (by simp) x) hZ_md (Y x)
    have hcov_φY : M_S.g.leviCivitaConnection (fun y ↦ M_S.φ y (Y y)) x (X x) =
        M_S.φ x (M_S.g.leviCivitaConnection Y x (X x)) +
          M_S.α x • (M_S.g x (X x) (Y x) • M_S.ξ x +
            (2 * M_S.η x (X x) * M_S.η x (Y x)) • M_S.ξ x +
            M_S.η x (Y x) • X x) :=
      eq_add_of_sub_eq' (M_S.covDerivPhi_eq hY x (X x))
    have hcov_φX : M_S.g.leviCivitaConnection (fun y ↦ M_S.φ y (X y)) x (Y x) =
        M_S.φ x (M_S.g.leviCivitaConnection X x (Y x)) +
          M_S.α x • (M_S.g x (Y x) (X x) • M_S.ξ x +
            (2 * M_S.η x (Y x) * M_S.η x (X x)) • M_S.ξ x +
            M_S.η x (X x) • Y x) :=
      eq_add_of_sub_eq' (M_S.covDerivPhi_eq hX x (Y x))
    have hR_eq : M_S.g.leviCivitaConnection.curvatureTensor x (X x) (Y x) (Z x) =
        gM.leviCivitaConnection.curvatureTensor x (X x) (Y x) (Z x) := by
      rw [M_S.g.leviCivitaConnection.curvatureTensor_apply x hX hY hZ,
        gM.leviCivitaConnection.curvatureTensor_apply x hX hY hZ,
        M_S.g.leviCivitaConnection.curvatureOperator_apply,
        gM.leviCivitaConnection.curvatureOperator_apply]
      dsimp only [M_S]
      rw [hinv.inducedLCS_g]
    have hg_eq : ∀ a b : TangentSpace I x, hinv.inducedLCS.g x a b = gM x a b := fun a b ↦ by
      rw [hinv.inducedLCS_g]
    have hgφX := M_S.g_φ_eq_add x (X x) (Z x)
    have hgφY := M_S.g_φ_eq_add x (Y x) (Z x)
    dsimp only [M_S] at hd_ηX hd_ηY hcov_φY hcov_φX hR_eq hbr_φ hd_gXY hd_gYX hgφX hgφY
    rw [hinv.inducedLCS_g, hinv.inducedLCS_α] at hd_ηX hd_ηY
    rw [hinv.inducedLCS_g, hinv.inducedLCS_ξ, hinv.inducedLCS_α] at hcov_φY hcov_φX
    rw [hinv.inducedLCS_g] at hgφX hgφY
    rw [M_S.curvatureTensor_qsmcConnection x (X x) (Y x) (Z x)]
    dsimp only [M_S]
    rw [hR_eq, hinv.inducedLCS_ξ, hinv.inducedLCS_α,
      hd_ηX, hd_ηY, hd_gXY, hd_gYX, hcov_φY, hcov_φX, hbr_φ]
    simp only [hg_eq, hgφX, hgφY, map_add, map_sub, map_smul, add_apply, sub_apply,
      smul_apply, smul_eq_mul]
    rw [gM.apply_comm x (Y x) (X x),
      show gM x (hinv.ξ x) (Z x) = hinv.inducedLCS.η x (Z x) by
        rw [gM.apply_comm, hinv.gM_ξ_right, hinv.inducedLCS_η_apply]]
    module
  rw [hinv.tanPull_curvatureTensor_qsmcConnection_intrinsic x (X x) (Y x) (Z x), hM_R]
  abel

/-- **Normal Codazzi curvature equation** for `S.qsmcConnection` on an invariant submanifold:
the normal projection of `S.qsmcConnection.curvatureTensor (f x) (df X) (df Y) (df Z)` coincides
with the Levi-Civita Codazzi expression
`σ(X, ∇_Y Z) - σ(Y, ∇_X Z) + ∇^⊥_X(σ(Y, Z)) - ∇^⊥_Y(σ(X, Z)) - σ([X, Y], Z)`
(because the normal terms `+ η_M(Z) σ(X, φ_M Y) - η_M(Z) σ(Y, φ_M X)` cancel identically via
`σ(X, φ_M Y) = σ(X, Y) = σ(Y, X) = σ(Y, φ_M X)`). -/
theorem norProj_curvatureTensor_qsmcConnection_eq (hinv : IsInvariantSubmanifold S gM f)
    {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    norProj gM S.g f x
        (S.qsmcConnection.curvatureTensor (f x)
          (mfderiv I J f x (X x)) (mfderiv I J f x (Y x)) (mfderiv I J f x (Z x))) =
      secondFundForm S.g.leviCivitaConnection gM S.g f x (X x)
          (gM.leviCivitaConnection Z x (Y x)) -
        secondFundForm S.g.leviCivitaConnection gM S.g f x (Y x)
          (gM.leviCivitaConnection Z x (X x)) +
        normalConn S.g.leviCivitaConnection gM S.g f
          (fun y ↦ secondFundForm S.g.leviCivitaConnection gM S.g f y (Y y) (Z y)) x (X x) -
        normalConn S.g.leviCivitaConnection gM S.g f
          (fun y ↦ secondFundForm S.g.leviCivitaConnection gM S.g f y (X y) (Z y)) x (Y x) -
        secondFundForm S.g.leviCivitaConnection gM S.g f x (mlieBracket I X Y x) (Z x) := by
  have hnor_eq : norProj gM S.g f x
      (S.qsmcConnection.curvatureTensor (f x)
        (mfderiv I J f x (X x)) (mfderiv I J f x (Y x)) (mfderiv I J f x (Z x))) =
      norProj gM S.g f x
        (S.g.leviCivitaConnection.curvatureTensor (f x)
          (mfderiv I J f x (X x)) (mfderiv I J f x (Y x)) (mfderiv I J f x (Z x))) := by
    rw [S.curvatureTensor_qsmcConnection]
    simp only [norProj_add, norProj_sub, norProj_smul, hinv.norProj_φ_mfderiv,
      norProj_mfderiv hinv.isometric, hinv.norProj_ξ, smul_zero, sub_zero, add_zero]
  rw [hnor_eq, norProj_curvatureTensor_eq S.g.leviCivitaConnection gM S.g f hinv.isometric
      S.g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible hX hY hZ x,
    inducedConn_leviCivitaConnection_eq gM S.g f hinv.isometric
      (hZ.mdifferentiable (by simp) x) (Y x),
    inducedConn_leviCivitaConnection_eq gM S.g f hinv.isometric
      (hZ.mdifferentiable (by simp) x) (X x)]

end GaussCodazziQSMC

end IsInvariantSubmanifold

/-! ### Counterexample to the Printed `φ Z` Tangential Terms -/

section GaussCounterexample

private def gwCounterS :
    LorentzianConcircularStructure (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      ((⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :=
  expGrwLorentzianConcircularStructure 2 (by norm_num)

private def gwCounterSM :
    LorentzianConcircularStructure (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
      ((⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :=
  grwLorentzianConcircularStructure (⊤ : Opens ℝ)
    (fun t : (⊤ : Opens ℝ) ↦ Real.exp (2 * t.1))
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_subtype_val)
    (fun t ↦ Real.exp_pos _)
    (fun t ↦ by
      have hdiff : DifferentiableAt ℝ (fun r : ℝ ↦ Real.exp (2 * r)) t.1 :=
        (differentiableAt_id.const_mul 2).exp
      have htd : timeDeriv (⊤ : Opens ℝ) (fun s : (⊤ : Opens ℝ) ↦ Real.exp (2 * s.1)) t =
          deriv (fun r : ℝ ↦ Real.exp (2 * r)) t.1 :=
        timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) (h := fun r : ℝ ↦ Real.exp (2 * r)) hdiff
      have hderiv : deriv (fun r : ℝ ↦ Real.exp (2 * r)) t.1 = Real.exp (2 * t.1) * 2 := by
        simpa using (((hasDerivAt_id t.1).const_mul (2 : ℝ)).exp).deriv
      rw [htd, hderiv]
      exact mul_ne_zero (Real.exp_pos _).ne' (by norm_num))
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 1))).ofLE (by simp))

private def gwCounterIota : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (0 : Fin 1)).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))

private def gwCounterF :
    C^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)),
      (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1);
      𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
      (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)⟯ :=
  ⟨fun p ↦ (p.1, gwCounterIota p.2),
    contMDiff_fst.prodMk (gwCounterIota.contDiff.contMDiff.comp contMDiff_snd)⟩

private lemma gwCounterSM_g_apply (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1))
    (v w : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) p) :
    gwCounterSM.g p v w =
      -(NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p v).1) *
        NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p w).1)) +
        Real.exp (2 * p.1.1) ^ 2 *
          inner ℝ (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2)
            (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p w).2) := by
  rw [gwCounterSM, grwLorentzianConcircularStructure_g, grwWarpedMetric_apply,
    ContMDiffRiemannianMetric.ofLE_inner]
  rfl

private lemma gwCounterSM_ξ_eq :
    gwCounterSM.ξ =
      grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
        (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 1)) := by
  rw [gwCounterSM, grwLorentzianConcircularStructure_ξ]

private lemma gwCounterSM_α (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :
    gwCounterSM.α p = 2 := by
  rw [gwCounterSM, grwLorentzianConcircularStructure_α]
  have hdiff_e : DifferentiableAt ℝ (fun r : ℝ ↦ Real.exp (2 * r)) p.1.1 :=
    (differentiableAt_id.const_mul 2).exp
  have htd : timeDeriv (⊤ : Opens ℝ) (fun s : (⊤ : Opens ℝ) ↦ Real.exp (2 * s.1)) p.1 =
      deriv (fun r : ℝ ↦ Real.exp (2 * r)) p.1.1 :=
    timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) (h := fun r : ℝ ↦ Real.exp (2 * r)) hdiff_e
  have hderiv : deriv (fun r : ℝ ↦ Real.exp (2 * r)) p.1.1 = Real.exp (2 * p.1.1) * 2 := by
    simpa using (((hasDerivAt_id p.1.1).const_mul (2 : ℝ)).exp).deriv
  rw [htd, hderiv, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

private lemma gwCounterS_g_apply (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3))
    (v w : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p) :
    gwCounterS.g p v w =
      -(NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p v).1) *
        NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p w).1)) +
        Real.exp (2 * p.1.1) ^ 2 *
          inner ℝ (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2)
            (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p w).2) :=
  expGrwLorentzianConcircularStructure_g_apply 2 (by norm_num) p v w

private lemma gwCounterS_ξ_eq :
    gwCounterS.ξ =
      grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3)) :=
  expGrwLorentzianConcircularStructure_ξ 2 (by norm_num)

private lemma gwCounter_mfderiv (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1))
    (u : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) p) :
    tangentSpaceProdEquiv (gwCounterF p)
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
          (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) gwCounterF p u) =
      ((tangentSpaceProdEquiv p u).1,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (gwCounterF p).2).symm
          (gwCounterIota (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p u).2))) := by
  have hdf₁ : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) 𝓘(ℝ, ℝ)
      (fun q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1) ↦ q.1) p
      (ContinuousLinearMap.fst ℝ (TangentSpace 𝓘(ℝ, ℝ) p.1)
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) p.2)) :=
    hasMFDerivAt_fst p
  have hdf₂ : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1) ↦ gwCounterIota q.2) p
      (gwCounterIota.comp (ContinuousLinearMap.snd ℝ (TangentSpace 𝓘(ℝ, ℝ) p.1)
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) p.2))) :=
    gwCounterIota.hasFDerivAt.hasMFDerivAt.comp p (hasMFDerivAt_snd p)
  have hdf : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) gwCounterF p =
      (ContinuousLinearMap.fst ℝ (TangentSpace 𝓘(ℝ, ℝ) p.1)
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) p.2)).prod
        (gwCounterIota.comp (ContinuousLinearMap.snd ℝ (TangentSpace 𝓘(ℝ, ℝ) p.1)
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) p.2))) :=
    (hdf₁.prodMk hdf₂).mfderiv
  rw [hdf, tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_apply]
  rfl

private lemma gwCounter_isometric :
    IsPseudoIsometricImmersion gwCounterSM.g gwCounterS.g gwCounterF := by
  have hι_inner : ∀ a b : EuclideanSpace ℝ (Fin 1),
      inner ℝ (gwCounterIota a) (gwCounterIota b) = inner ℝ a b := by
    intro a b
    have hsingle : inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 1 := by simp
    change inner ℝ ((a 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        ((b 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = inner ℝ a b
    rw [real_inner_smul_left, real_inner_smul_right, hsingle,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, star_trivial]
    change a.ofLp 0 * (b.ofLp 0 * 1) = b.ofLp 0 * a.ofLp 0
    ring
  rw [isPseudoIsometricImmersion_def]
  intro p u v
  have hfst : (gwCounterF p).1 = p.1 := rfl
  rw [gwCounterS_g_apply, gwCounterSM_g_apply, gwCounter_mfderiv p u, gwCounter_mfderiv p v,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, hfst]
  congr 2
  exact hι_inner _ _

private lemma gwCounter_ξ_push (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) gwCounterF p (gwCounterSM.ξ p) =
      gwCounterS.ξ (gwCounterF p) := by
  have hfst : (gwCounterF p).1 = p.1 := rfl
  apply (tangentSpaceProdEquiv (gwCounterF p)).injective
  rw [gwCounter_mfderiv p (gwCounterSM.ξ p), gwCounterS_ξ_eq, gwCounterSM_ξ_eq,
    tangentSpaceProdEquiv_grwUnitTimeField, tangentSpaceProdEquiv_grwUnitTimeField,
    map_zero, map_zero, map_zero]
  exact Prod.ext (by cases p; rfl) rfl

private lemma gwCounter_hinv : IsInvariantSubmanifold gwCounterS gwCounterSM.g gwCounterF :=
  IsInvariantSubmanifold.of_ξ_tan gwCounter_isometric fun p ↦ ⟨gwCounterSM.ξ p, gwCounter_ξ_push p⟩

attribute [local irreducible] gwCounterS gwCounterSM gwCounterIota gwCounterF

/-- **Counterexample to the `+ η(Z) ∇_X(φ Z) - η(Z) ∇_Y(φ Z)` tangential curvature formula**:
on a connected `2`-dimensional invariant submanifold (`m = 2`) of the connected `4`-dimensional
(`n = 4 > 2`, `m < n`) `(LCS)_4`-manifold `expGrwLorentzianConcircularStructure 2`, there exist
smooth tangent vector fields `X, Y, Z` and a point `x` at which replacing
`+ η(Z) ∇_X(φ Y) - η(Z) ∇_Y(φ X)` by `+ η(Z) ∇_X(φ Z) - η(Z) ∇_Y(φ Z)` fails (both when the
leading term is `R_M(X, Y) Z` and when it is `tan(R̃(X, Y) Z)`, which agree at `Z = ξ_M` since
`σ(·, ξ_M) = 0`). -/
theorem exists_counterexample_printed_qsmc_gauss_tan :
    ∃ (S : LorentzianConcircularStructure (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        ((⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)))
      (gM : ContMDiffNondegenerateMetric
        (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
        (M := (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)))
      (f : C^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)),
        (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1);
        𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
        (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)⟯)
      (hinv : IsInvariantSubmanifold S gM f)
      (X Y Z : Π x : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1),
        TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) x)
      (x : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)),
      let _ : ContMDiffCovariantDerivative gM.leviCivitaConnection ∞ :=
        gM.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
      Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 ∧
      Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 1)) = 2 ∧
      CMDiff ∞ (T% X) ∧ CMDiff ∞ (T% Y) ∧ CMDiff ∞ (T% Z) ∧
      tanPull gM S.g f x
          (S.g.leviCivitaConnection.curvatureTensor (f x)
            (mfderiv _ _ f x (X x)) (mfderiv _ _ f x (Y x)) (mfderiv _ _ f x (Z x))) =
        gM.leviCivitaConnection.curvatureTensor x (X x) (Y x) (Z x) ∧
      tanPull gM S.g f x
          (S.qsmcConnection.curvatureTensor (f x)
            (mfderiv _ _ f x (X x)) (mfderiv _ _ f x (Y x)) (mfderiv _ _ f x (Z x))) ≠
        gM.leviCivitaConnection.curvatureTensor x (X x) (Y x) (Z x) +
          hinv.inducedLCS.η x (gM.leviCivitaConnection Z x (Y x)) • hinv.inducedLCS.φ x (X x) -
          hinv.inducedLCS.η x (gM.leviCivitaConnection Z x (X x)) • hinv.inducedLCS.φ x (Y x) -
          gM x (hinv.inducedLCS.φ x (X x)) (gM.leviCivitaConnection Z x (Y x)) • hinv.ξ x +
          gM x (hinv.inducedLCS.φ x (Y x)) (gM.leviCivitaConnection Z x (X x)) • hinv.ξ x -
          submanifoldShapeOp S.g.leviCivitaConnection gM S.g f hinv.isometric x
            (secondFundForm S.g.leviCivitaConnection gM S.g f x (Y x) (Z x)) (X x) +
          submanifoldShapeOp S.g.leviCivitaConnection gM S.g f hinv.isometric x
            (secondFundForm S.g.leviCivitaConnection gM S.g f x (X x) (Z x)) (Y x) +
          mvfderiv _ (fun y ↦ hinv.inducedLCS.η y (Z y)) x (X x) • hinv.inducedLCS.φ x (Y x) -
          mvfderiv _ (fun y ↦ hinv.inducedLCS.η y (Z y)) x (Y x) • hinv.inducedLCS.φ x (X x) +
          hinv.inducedLCS.η x (Z x) •
            gM.leviCivitaConnection (fun y ↦ hinv.inducedLCS.φ y (Z y)) x (X x) -
          hinv.inducedLCS.η x (Z x) •
            gM.leviCivitaConnection (fun y ↦ hinv.inducedLCS.φ y (Z y)) x (Y x) -
          mvfderiv _ (fun y ↦ gM y (hinv.inducedLCS.φ y (Y y)) (Z y)) x (X x) • hinv.ξ x +
          mvfderiv _ (fun y ↦ gM y (hinv.inducedLCS.φ y (X y)) (Z y)) x (Y x) • hinv.ξ x -
          ((S.α (f x) - 1) * gM x (hinv.inducedLCS.φ x (Y x)) (Z x)) • hinv.inducedLCS.φ x (X x) +
          ((S.α (f x) - 1) * gM x (hinv.inducedLCS.φ x (X x)) (Z x)) • hinv.inducedLCS.φ x (Y x) -
          hinv.inducedLCS.η x (Z x) • hinv.inducedLCS.φ x (mlieBracket _ X Y x) +
          gM x (hinv.inducedLCS.φ x (mlieBracket _ X Y x)) (Z x) • hinv.ξ x := by
  have hinv : IsInvariantSubmanifold gwCounterS gwCounterSM.g gwCounterF := gwCounter_hinv
  let x₀ : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1) := (⟨0, trivial⟩, 0)
  let W : Π y : EuclideanSpace ℝ (Fin 1), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) y :=
    TauCeti.constVectorField (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hW : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 1))).tangent ∞
      (fun y ↦ (⟨y, W y⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1)))) :=
    TauCeti.contMDiff_constVectorField (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  let X : Π p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1),
      TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) p :=
    prodVectorField (0 : Π _ : (⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) _) W
  have hX : CMDiff ∞ (T% X) :=
    contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))) hW
  have hξ_eq : hinv.ξ = gwCounterSM.ξ := by
    funext p
    apply hinv.isometric.injective_mfderiv p
    rw [hinv.mfderiv_ξ, gwCounter_ξ_push]
  refine ⟨gwCounterS, gwCounterSM.g, gwCounterF, hinv, X, hinv.ξ, hinv.ξ, x₀, ?_, ?_, hX,
    hinv.contMDiff_ξ, hinv.contMDiff_ξ, ?_, ?_⟩
  · rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin]
  · rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin]
  · rw [hinv.mfderiv_ξ, gwCounterS.curvatureTensor_ξ_right, hinv.curvatureTensor_ξ_right,
      ← hinv.mfderiv_ξ, tanPull_smul, tanPull_sub, tanPull_smul, tanPull_smul,
      tanPull_mfderiv hinv.isometric, tanPull_mfderiv hinv.isometric,
      ← hinv.inducedLCS_η_apply, ← hinv.inducedLCS_η_apply]
  · intro hbad
    have htrue := hinv.tanPull_curvatureTensor_qsmcConnection_eq hX hinv.contMDiff_ξ
      hinv.contMDiff_ξ x₀
    have hcancel : ∀ {V : Type} [AddCommGroup V]
        (a u₁ u₂ c₁ c₂ c₃ c₄ c₅ c₆ : V),
        a - u₁ - c₁ + c₂ - c₃ + c₄ - c₅ + c₆ =
          a - u₂ - c₁ + c₂ - c₃ + c₄ - c₅ + c₆ → u₁ = u₂ := by
      intros V _ a u₁ u₂ c₁ c₂ c₃ c₄ c₅ c₆ h
      exact eq_of_sub_eq_zero (by
        calc u₁ - u₂ =
            (a - u₂ - c₁ + c₂ - c₃ + c₄ - c₅ + c₆) -
              (a - u₁ - c₁ + c₂ - c₃ + c₄ - c₅ + c₆) := by abel
          _ = 0 := sub_eq_zero.mpr h.symm)
    have hdiff_raw :
        hinv.inducedLCS.η x₀ (hinv.ξ x₀) •
          gwCounterSM.g.leviCivitaConnection (fun y ↦ hinv.inducedLCS.φ y (X y)) x₀ (hinv.ξ x₀) =
        hinv.inducedLCS.η x₀ (hinv.ξ x₀) •
          gwCounterSM.g.leviCivitaConnection
            (fun y ↦ hinv.inducedLCS.φ y (hinv.ξ y)) x₀ (hinv.ξ x₀) :=
      hcancel _ _ _ _ _ _ _ _ _ (htrue.symm.trans hbad)
    have hφξ0 : (fun y ↦ hinv.inducedLCS.φ y (hinv.ξ y)) = 0 :=
      funext fun y ↦ by rw [← hinv.inducedLCS_ξ, hinv.inducedLCS.φ_ξ, Pi.zero_apply]
    have hηX : ∀ p, hinv.inducedLCS.η p (X p) = 0 := fun p ↦ by
      rw [hinv.inducedLCS_η_apply, ← hinv.gM_ξ_right, hξ_eq, gwCounterSM_g_apply,
        gwCounterSM_ξ_eq, tangentSpaceProdEquiv_prodVectorField,
        tangentSpaceProdEquiv_grwUnitTimeField]
      simp [map_zero]
    have hφX_eq : (fun y ↦ hinv.inducedLCS.φ y (X y)) = X :=
      funext fun y ↦ by rw [LorentzianConcircularStructure.φ_apply, hηX y, zero_smul, add_zero]
    have hdiff : hinv.inducedLCS.η x₀ (hinv.ξ x₀) •
        gwCounterSM.g.leviCivitaConnection X x₀ (hinv.ξ x₀) = 0 := by
      simpa only [hφX_eq, hφξ0, gwCounterSM.g.leviCivitaConnection.isCovariantDerivativeOnUniv.zero,
        zero_apply, smul_zero] using hdiff_raw
    have hηξ : hinv.inducedLCS.η x₀ (hinv.ξ x₀) = -1 := by
      rw [← hinv.inducedLCS_ξ, hinv.inducedLCS.η_ξ]
    rw [hηξ, neg_one_smul, neg_eq_zero] at hdiff
    have : IsManifold 𝓘(ℝ, ℝ) (minSmoothness ℝ 2) (⊤ : Opens ℝ) := by
      rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (minSmoothness ℝ 2)
        (EuclideanSpace ℝ (Fin 1)) := by
      rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) 2
        ((⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) := IsManifold.of_le (n := ∞) (by simp)
    have hbr : mlieBracket _ gwCounterSM.ξ X x₀ = 0 := by
      have hξ_def : gwCounterSM.ξ = prodVectorField (openRealUnitField (⊤ : Opens ℝ)) 0 := by
        rw [gwCounterSM_ξ_eq, grwUnitTimeField_def]
        rfl
      rw [hξ_def]
      exact mlieBracket_prodVectorField_horizontal_vertical
        ((contMDiff_openRealUnitField (⊤ : Opens ℝ) x₀.1).mdifferentiableAt (by simp))
        ((hW x₀.2).mdifferentiableAt (by simp))
    have htor := (gwCounterSM.g.leviCivitaConnection.torsion_eq_zero_iff.mp
      gwCounterSM.g.isLeviCivitaConnection_leviCivitaConnection.torsion)
      (gwCounterSM.contMDiff_ξ.mdifferentiable (by simp) x₀)
      (hX.mdifferentiable (by simp) x₀)
    rw [hbr, sub_eq_zero] at htor
    rw [hξ_eq, htor, gwCounterSM.leviCivita_ξ_eq_α_smul_φ] at hdiff
    have hφX_x₀ : gwCounterSM.φ x₀ (X x₀) = X x₀ := by
      have hηX' : gwCounterSM.η x₀ (X x₀) = 0 := by
        rw [gwCounterSM.η_apply, ← hξ_eq, hinv.gM_ξ_right, ← hinv.inducedLCS_η_apply, hηX x₀]
      rw [gwCounterSM.φ_apply, hηX', zero_smul, add_zero]
    rw [hφX_x₀, gwCounterSM_α] at hdiff
    have hXx₀ : X x₀ = 0 := (smul_eq_zero.mp hdiff).resolve_left (by norm_num)
    have hprod_X : (tangentSpaceProdEquiv x₀ (X x₀)).2 = W x₀.2 :=
      congrArg Prod.snd (tangentSpaceProdEquiv_prodVectorField
        (0 : Π _ : (⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) _) W x₀)
    rw [hXx₀, map_zero] at hprod_X
    have hW0 : NormedSpace.fromTangentSpace x₀.2 (W x₀.2) (0 : Fin 1) = 0 := by
      rw [← hprod_X]; rfl
    have hW1 : NormedSpace.fromTangentSpace x₀.2 (W x₀.2) (0 : Fin 1) = 1 := by
      simp [W, TauCeti.constVectorField_apply]
    linarith

end GaussCounterexample

end Papers.arxiv_1706_09159

end
