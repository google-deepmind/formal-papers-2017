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

public import Papers.arxiv_1707_06815.LCSSubmanifold

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Ricci Solitons on Invariant and Anti-Invariant Submanifolds of $(LCS)_n$-Manifolds

This module formalizes Ricci solitons, Einstein and $\eta$-Einstein structures, the
pseudo-Riemannian twice-contracted second Bianchi identity, and the classification of Ricci
solitons $(g_M, \xi^\top, \lambda)$ on invariant and anti-invariant semi-Riemannian submanifolds of
$(LCS)_n$-manifolds with respect to both the Levi-Civita connection and the induced
quarter-symmetric metric connection under standard Lean axioms:

* **Ricci soliton, Einstein, and $\eta$-Einstein predicates**: general connection-relative Ricci
  solitons (`IsRicciSolitonFor`), Levi-Civita Ricci solitons (`IsRicciSoliton`), shrinking, steady,
  and expanding soliton regimes (`IsShrinkingSoliton`, `IsSteadySoliton`, `IsExpandingSoliton`),
  and Einstein and $\eta$-Einstein metrics (`IsEinsteinWith`, `IsEinstein`, `IsEtaEinsteinWith`,
  `IsEtaEinstein`).
* **Pseudo-Riemannian twice-contracted second Bianchi identity**: for any smooth torsion-free
  metric-compatible connection `cov` on a smooth nondegenerate metric `gM` (without positivity
  assumptions), $2\,\mathrm{div}_{g_M}(\mathrm{Ric}) = d\,\mathrm{Scal}_{g_M}$
  (`two_mul_divRicci_eq_mvfderiv_scalarCurvature`).
* **Levi-Civita Ricci solitons on invariant submanifolds**: explicit $\eta$-Einstein Ricci tensor
  formula, pointwise soliton-constant identity
  $\lambda = -(\dim M - 1)(\alpha^2 - \rho)$, $1$-dimensionality $\dim T_x M = 1$ via the
  twice-contracted second Bianchi identity along $\xi^\top$, total geodesicity and minimality of
  invariant Ricci-soliton submanifolds, and steadiness $\lambda = 0$ on nonempty invariant
  submanifolds (together with the algebraic sign equivalences for $\lambda = -(m - 1)\Delta$).
* **Levi-Civita Ricci solitons on anti-invariant submanifolds**: automatic $\xi$-tangency of
  positive-dimensional anti-invariant submanifolds in an ambient Lorentzian $(LCS)_n$-manifold
  (`isXiTangent_of_antiInvariant`), the Killing and Einstein properties without extra dimension or
  $\xi$-tangency hypotheses (`einstein_and_killing_of_antiInvariant_ricciSoliton`), and steadiness
  $\lambda = 0$ on nonempty positive-dimensional anti-invariant submanifolds
  (`isSteadySoliton_of_antiInvariant_ricciSoliton`).
* **Quarter-symmetric metric Ricci solitons and summary classification**: explicit Levi-Civita
  $\eta$-Einstein decomposition for quarter-symmetric metric Ricci solitons on invariant and
  anti-invariant submanifolds (`etaEinstein_of_invariant_qsmc_ricciSoliton`,
  `etaEinstein_of_antiInvariant_qsmc_ricciSoliton`) and the four-part summary table
  (`submanifold_ricciSoliton_summary`).

## Main declarations

* `IsRicciSolitonFor`, `IsRicciSoliton`, `IsShrinkingSoliton`, `IsSteadySoliton`,
  `IsExpandingSoliton`, `isShrinkingSoliton_or_isSteadySoliton_or_isExpandingSoliton`
* `IsEinsteinWith`, `IsEinstein`, `IsEtaEinsteinWith`, `IsEtaEinstein`,
  `IsEinsteinWith.isEtaEinsteinWith`, `IsEinstein.isEtaEinstein`
* `two_mul_divRicci_eq_mvfderiv_scalarCurvature`
* `ricciTensor_of_invariant_ricciSoliton`, `lambda_eq_of_invariant_ricciSoliton`,
  `finrank_tangentSpace_eq_one_of_lcs_ricciSoliton`,
  `isTotallyGeodesic_of_invariant_ricciSoliton`, `isMinimal_of_invariant_ricciSoliton`,
  `etaEinstein_and_minimal_of_invariant_ricciSoliton`,
  `finrank_eq_one_and_steady_of_invariant_ricciSoliton`, `soliton_sign_iff_of_lambda_eq`
* `isXiTangent_of_antiInvariant`, `einstein_and_killing_of_antiInvariant_ricciSoliton`,
  `isSteadySoliton_of_antiInvariant_ricciSoliton`
* `ricciTensor_of_invariant_qsmc_ricciSoliton`, `etaEinstein_of_invariant_qsmc_ricciSoliton`,
  `etaEinstein_of_antiInvariant_qsmc_ricciSoliton`, `submanifold_ricciSoliton_summary`

## Source correspondence

* Section 1, Eq. (1.1) and lines 60–72 of `arXiv:1707.06815v1`: `IsRicciSolitonFor`,
  `IsRicciSoliton`, `IsShrinkingSoliton`, `IsSteadySoliton`, `IsExpandingSoliton`,
  `IsEinsteinWith`, `IsEinstein`, `IsEtaEinsteinWith`, `IsEtaEinstein`.
* Section 3, Eqs. (3.1), (3.5) and Theorems 3.1–3.2: `ricciTensor_of_invariant_ricciSoliton`,
  `lambda_eq_of_invariant_ricciSoliton`, `finrank_tangentSpace_eq_one_of_lcs_ricciSoliton`,
  `isTotallyGeodesic_of_invariant_ricciSoliton`, `isMinimal_of_invariant_ricciSoliton`,
  `etaEinstein_and_minimal_of_invariant_ricciSoliton`,
  `finrank_eq_one_and_steady_of_invariant_ricciSoliton`, `soliton_sign_iff_of_lambda_eq`.
* Section 3, Theorems 3.3–3.4: `isXiTangent_of_antiInvariant`,
  `einstein_and_killing_of_antiInvariant_ricciSoliton`,
  `isSteadySoliton_of_antiInvariant_ricciSoliton`.
* Section 4, Eqs. (4.1), (4.8), (4.9) and Theorems 4.1–4.2:
  `ricciTensor_of_invariant_qsmc_ricciSoliton`, `etaEinstein_of_invariant_qsmc_ricciSoliton`,
  `etaEinstein_of_antiInvariant_qsmc_ricciSoliton`.
* Section 5, Theorem 5.1: `submanifold_ricciSoliton_summary`.

## Formalization notes

* Section 3, Theorem 3.2 (`arXiv:1707.06815v1`, lines 424–427): first, on any nonempty invariant
  submanifold $M$ carrying a Ricci soliton $(g_M, \xi^\top, \lambda)$, applying the
  twice-contracted second Bianchi identity $2\,\mathrm{div}_{g_M}(\mathrm{Ric}) =
  d\,\mathrm{Scal}_{g_M}$ along $\xi^\top$ forces $\dim M = 1$ and hence $\lambda = 0$
  (`finrank_eq_one_and_steady_of_invariant_ricciSoliton`), so shrinking and expanding regimes do
  not occur. Second, in the algebraic formula $\lambda = -(m - 1)(\alpha^2 - \rho)$ for $m > 1$,
  multiplying by $-(m - 1) < 0$ reverses strict inequalities, giving $\lambda < 0 \iff
  \alpha^2 - \rho > 0$ and $\lambda > 0 \iff \alpha^2 - \rho < 0$ (`soliton_sign_iff_of_lambda_eq`).
* Section 4, Eq. (4.8) (`arXiv:1707.06815v1`, line 485): propagating the omitted $-1$ in the
  $g(Y, Z)$ coefficient of Eq. (4.7), the exact $g_M(Y, Z)$ coefficient in $S(Y, Z)$ is
  $2\alpha(a - 1) + 2 - a - \lambda$ rather than $2\alpha(a - 1) + 1 - a - \lambda$
  (`ricciTensor_of_invariant_qsmc_ricciSoliton`); the qualitative conclusion of Theorem 4.1
  ($\eta$-Einstein with respect to the Levi-Civita connection) is unaffected.
* Section 4, lines 500–504 (`arXiv:1707.06815v1`): on an anti-invariant submanifold the induced
  quarter-symmetric connection coincides with the submanifold Levi-Civita connection
  ($\overline{\nabla} = \nabla$, $\overline{S} = S$) rather than satisfying the
  invariant-submanifold formula Eq. (4.7); thus $S = \overline{S} = -\lambda g_M$ directly yields
  Theorem 4.2 ($\eta$-Einstein with coefficients $a = -\lambda$ and $b = 0$,
  `etaEinstein_of_antiInvariant_qsmc_ricciSoliton`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold Module Set TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1707_06815

/-! ### 1. Ricci Soliton, Einstein, and $\eta$-Einstein Predicates -/

section SolitonPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- A triple `(gM, V, c)` is a **Ricci soliton** with respect to a smooth tangent-bundle connection
`cov` if $(\mathcal{L}_V^{\mathrm{cov}} g_M)(u, v) + 2\,\mathrm{Ric}^{\mathrm{cov}}(u, v) +
2 c\, g_M(u, v) = 0$ for all $x \in M$ and $u, v \in T_x M$. -/
def IsRicciSolitonFor (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (V : Π x : M, TangentSpace I x) (c : ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    gM.lieDerivMetric cov V x u v + 2 * cov.ricciTensor x u v + 2 * c * gM x u v = 0

/-- Unfolding lemma for `IsRicciSolitonFor`. -/
theorem isRicciSolitonFor_def (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (V : Π x : M, TangentSpace I x) (c : ℝ) :
    IsRicciSolitonFor gM cov V c ↔
      ∀ (x : M) (u v : TangentSpace I x),
        gM.lieDerivMetric cov V x u v + 2 * cov.ricciTensor x u v + 2 * c * gM x u v = 0 := by
  unfold IsRicciSolitonFor; rfl

/-- Simp characterization of `IsRicciSolitonFor`. -/
@[simp, grind =]
theorem isRicciSolitonFor_iff (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (V : Π x : M, TangentSpace I x) (c : ℝ) :
    IsRicciSolitonFor gM cov V c ↔
      ∀ (x : M) (u v : TangentSpace I x),
        gM.lieDerivMetric cov V x u v + 2 * cov.ricciTensor x u v + 2 * c * gM x u v = 0 :=
  isRicciSolitonFor_def gM cov V c

/-- A triple `(gM, V, c)` is a **Ricci soliton** on `(M, gM)` if it is a Ricci soliton with respect
to the Levi-Civita connection `gM.leviCivitaConnection`. -/
def IsRicciSoliton (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : Π x : M, TangentSpace I x) (c : ℝ) : Prop :=
  IsRicciSolitonFor gM gM.leviCivitaConnection V c

/-- Unfolding lemma for `IsRicciSoliton`. -/
theorem isRicciSoliton_def (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : Π x : M, TangentSpace I x) (c : ℝ) :
    IsRicciSoliton gM V c ↔ IsRicciSolitonFor gM gM.leviCivitaConnection V c := by
  unfold IsRicciSoliton; rfl

/-- Simp characterization of `IsRicciSoliton`. -/
@[simp, grind =]
theorem isRicciSoliton_iff (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : Π x : M, TangentSpace I x) (c : ℝ) :
    IsRicciSoliton gM V c ↔ IsRicciSolitonFor gM gM.leviCivitaConnection V c :=
  isRicciSoliton_def gM V c

/-- Pointwise tensor characterization of `IsRicciSoliton`. -/
theorem isRicciSoliton_iff_forall (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : Π x : M, TangentSpace I x) (c : ℝ) :
    IsRicciSoliton gM V c ↔
      ∀ (x : M) (u v : TangentSpace I x),
        gM.lieDerivMetric gM.leviCivitaConnection V x u v +
          2 * gM.leviCivitaConnection.ricciTensor x u v + 2 * c * gM x u v = 0 :=
  isRicciSolitonFor_def gM gM.leviCivitaConnection V c

/-- A Ricci soliton constant `c` is **shrinking** if `c < 0`. -/
def IsShrinkingSoliton (c : ℝ) : Prop := c < 0

/-- Unfolding lemma for `IsShrinkingSoliton`. -/
theorem isShrinkingSoliton_def (c : ℝ) : IsShrinkingSoliton c ↔ c < 0 := by
  unfold IsShrinkingSoliton; rfl

/-- Simp characterization of `IsShrinkingSoliton`. -/
@[simp, grind =]
theorem isShrinkingSoliton_iff (c : ℝ) : IsShrinkingSoliton c ↔ c < 0 :=
  isShrinkingSoliton_def c

/-- A Ricci soliton constant `c` is **steady** if `c = 0`. -/
def IsSteadySoliton (c : ℝ) : Prop := c = 0

/-- Unfolding lemma for `IsSteadySoliton`. -/
theorem isSteadySoliton_def (c : ℝ) : IsSteadySoliton c ↔ c = 0 := by
  unfold IsSteadySoliton; rfl

/-- Simp characterization of `IsSteadySoliton`. -/
@[simp, grind =]
theorem isSteadySoliton_iff (c : ℝ) : IsSteadySoliton c ↔ c = 0 :=
  isSteadySoliton_def c

/-- A Ricci soliton constant `c` is **expanding** if `0 < c`. -/
def IsExpandingSoliton (c : ℝ) : Prop := 0 < c

/-- Unfolding lemma for `IsExpandingSoliton`. -/
theorem isExpandingSoliton_def (c : ℝ) : IsExpandingSoliton c ↔ 0 < c := by
  unfold IsExpandingSoliton; rfl

/-- Simp characterization of `IsExpandingSoliton`. -/
@[simp, grind =]
theorem isExpandingSoliton_iff (c : ℝ) : IsExpandingSoliton c ↔ 0 < c :=
  isExpandingSoliton_def c

/-- Trichotomy of Ricci soliton regimes: every soliton constant `c : ℝ` is shrinking, steady, or
expanding. -/
theorem isShrinkingSoliton_or_isSteadySoliton_or_isExpandingSoliton (c : ℝ) :
    IsShrinkingSoliton c ∨ IsSteadySoliton c ∨ IsExpandingSoliton c :=
  lt_trichotomy c 0

/-- A manifold `(M, gM)` is **Einstein with constant `c`** with respect to a smooth connection
`cov` if $\mathrm{Ric}^{\mathrm{cov}}(u, v) = c\, g_M(u, v)$ everywhere. -/
def IsEinsteinWith (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (c : ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), cov.ricciTensor x u v = c * gM x u v

/-- Unfolding lemma for `IsEinsteinWith`. -/
theorem isEinsteinWith_def (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (c : ℝ) :
    IsEinsteinWith gM cov c ↔
      ∀ (x : M) (u v : TangentSpace I x), cov.ricciTensor x u v = c * gM x u v := by
  unfold IsEinsteinWith; rfl

/-- Simp characterization of `IsEinsteinWith`. -/
@[simp, grind =]
theorem isEinsteinWith_iff (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (c : ℝ) :
    IsEinsteinWith gM cov c ↔
      ∀ (x : M) (u v : TangentSpace I x), cov.ricciTensor x u v = c * gM x u v :=
  isEinsteinWith_def gM cov c

/-- A manifold `(M, gM)` is **Einstein** with respect to `cov` if it is Einstein with some real
constant `c`. -/
def IsEinstein (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] : Prop :=
  ∃ c : ℝ, IsEinsteinWith gM cov c

/-- Unfolding lemma for `IsEinstein`. -/
theorem isEinstein_def (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    IsEinstein gM cov ↔ ∃ c : ℝ, IsEinsteinWith gM cov c := by
  unfold IsEinstein; rfl

/-- Simp characterization of `IsEinstein`. -/
@[simp, grind =]
theorem isEinstein_iff (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    IsEinstein gM cov ↔ ∃ c : ℝ, IsEinsteinWith gM cov c :=
  isEinstein_def gM cov

/-- `IsEinsteinWith` implies `IsEinstein`. -/
theorem IsEinsteinWith.isEinstein {gM : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] {c : ℝ} (h : IsEinsteinWith gM cov c) :
    IsEinstein gM cov :=
  ⟨c, h⟩

/-- A manifold `(M, gM)` is **$\eta$-Einstein with smooth scalar functions `a, b`** with respect to
a smooth connection `cov` and $1$-form `η` if `a` and `b` are smooth and
$\mathrm{Ric}^{\mathrm{cov}}(u, v) = a(x)\, g_M(u, v) + b(x)\, \eta_x(u)\eta_x(v)$ everywhere. -/
def IsEtaEinsteinWith (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) (a b : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ a ∧
    ContMDiff I 𝓘(ℝ) ∞ b ∧
    ∀ (x : M) (u v : TangentSpace I x),
      cov.ricciTensor x u v = a x * gM x u v + b x * η x u * η x v

/-- Unfolding lemma for `IsEtaEinsteinWith`. -/
theorem isEtaEinsteinWith_def (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) (a b : M → ℝ) :
    IsEtaEinsteinWith gM cov η a b ↔
      ContMDiff I 𝓘(ℝ) ∞ a ∧
        ContMDiff I 𝓘(ℝ) ∞ b ∧
        ∀ (x : M) (u v : TangentSpace I x),
          cov.ricciTensor x u v = a x * gM x u v + b x * η x u * η x v := by
  unfold IsEtaEinsteinWith; rfl

/-- Simp characterization of `IsEtaEinsteinWith`. -/
@[simp, grind =]
theorem isEtaEinsteinWith_iff (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) (a b : M → ℝ) :
    IsEtaEinsteinWith gM cov η a b ↔
      ContMDiff I 𝓘(ℝ) ∞ a ∧
        ContMDiff I 𝓘(ℝ) ∞ b ∧
        ∀ (x : M) (u v : TangentSpace I x),
          cov.ricciTensor x u v = a x * gM x u v + b x * η x u * η x v :=
  isEtaEinsteinWith_def gM cov η a b

/-- A manifold `(M, gM)` is **$\eta$-Einstein** with respect to `cov` and `η` if it is
$\eta$-Einstein with some pair of smooth scalar functions `a, b : M → ℝ`. -/
def IsEtaEinstein (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∃ a b : M → ℝ, IsEtaEinsteinWith gM cov η a b

/-- Unfolding lemma for `IsEtaEinstein`. -/
theorem isEtaEinstein_def (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsEtaEinstein gM cov η ↔ ∃ a b : M → ℝ, IsEtaEinsteinWith gM cov η a b := by
  unfold IsEtaEinstein; rfl

/-- Simp characterization of `IsEtaEinstein`. -/
@[simp, grind =]
theorem isEtaEinstein_iff (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsEtaEinstein gM cov η ↔ ∃ a b : M → ℝ, IsEtaEinsteinWith gM cov η a b :=
  isEtaEinstein_def gM cov η

/-- `IsEtaEinsteinWith` implies `IsEtaEinstein`. -/
theorem IsEtaEinsteinWith.isEtaEinstein {gM : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞]
    {η : (x : M) → TangentSpace I x →L[ℝ] ℝ} {a b : M → ℝ}
    (h : IsEtaEinsteinWith gM cov η a b) :
    IsEtaEinstein gM cov η :=
  ⟨a, b, h⟩

/-- Every Einstein metric with constant `c` is $\eta$-Einstein with constant coefficients
`a = fun _ ↦ c` and `b = fun _ ↦ 0`. -/
theorem IsEinsteinWith.isEtaEinsteinWith {gM : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] {c : ℝ} (h : IsEinsteinWith gM cov c)
    (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsEtaEinsteinWith gM cov η (fun _ ↦ c) (fun _ ↦ 0) :=
  ⟨contMDiff_const, contMDiff_const, fun x u v ↦ by rw [h x u v]; ring⟩

/-- Every Einstein metric is $\eta$-Einstein for any $1$-form `η`. -/
theorem IsEinstein.isEtaEinstein {gM : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (h : IsEinstein gM cov)
    (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsEtaEinstein gM cov η := by
  obtain ⟨c, hc⟩ := h
  exact (hc.isEtaEinsteinWith η).isEtaEinstein

/-- Whenever the soliton vector field `V` is a Killing field of `(gM, cov)`, a Ricci soliton
`(gM, V, c)` for `cov` is Einstein with constant `-c`. -/
theorem isEinsteinWith_neg_of_isRicciSolitonFor_of_isKillingField
    {gM : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞]
    {V : Π x : M, TangentSpace I x} {c : ℝ}
    (hsol : IsRicciSolitonFor gM cov V c) (hkill : gM.IsKillingField cov V) :
    IsEinsteinWith gM cov (-c) := by
  rw [isEinsteinWith_def]
  rw [gM.isKillingField_def] at hkill
  intro x u v
  have h1 := hsol x u v
  have h2 : gM.lieDerivMetric cov V x u v = 0 := by
    rw [hkill x]; simp
  linarith

end SolitonPredicates

/-! ### 2. Pseudo-Riemannian Twice-Contracted Second Bianchi Identity -/

section PseudoRiemannianBianchi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Last-pair skew-symmetry of the metric-lowered covariant derivative of curvature for any smooth
connection compatible with a nondegenerate metric `gM`. -/
private theorem apply_derivCurvatureTensor_eq_neg
    {gM : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : gM.IsMetricCompatible cov)
    (x : M) (z u v q p : TangentSpace I x) :
    gM x (cov.derivCurvatureTensor cov x z u v q) p =
      -gM x q (cov.derivCurvatureTensor cov x z u v p) := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Q, hQ, rfl⟩ := exists_contMDiff_section_eq I E ∞ q
  obtain ⟨P, hP, rfl⟩ := exists_contMDiff_section_eq I E ∞ p
  have hfun : (fun y ↦ gM y (cov.curvatureOperator U V Q y) (P y)) =
      fun y ↦ -gM y (Q y) (cov.curvatureOperator U V P y) :=
    funext fun y ↦ hcov.apply_curvatureOperator_eq_neg hU hV hQ hP y
  have hd := congrArg (fun f ↦ mvfderiv I f x z) hfun
  rw [hcov.mvfderiv_eq ((cov.contMDiff_curvatureOperator hU hV hQ).mdifferentiableAt (by simp))
      (hP.mdifferentiableAt (by simp)) z,
    mvfderiv_fun_neg, neg_apply,
    hcov.mvfderiv_eq (hQ.mdifferentiableAt (by simp))
      ((cov.contMDiff_curvatureOperator hU hV hP).mdifferentiableAt (by simp)) z] at hd
  rw [← cov.curvatureTensor_apply x hU hV hQ, ← cov.curvatureTensor_apply x hU hV hP] at hd
  rw [cov.derivCurvatureTensor_apply cov x z hU hV hQ,
    cov.derivCurvatureTensor_apply cov x z hU hV hP]
  simp only [map_sub, sub_apply, hcov.apply_curvatureTensor_eq_neg] at hd ⊢
  linarith

/-- Covariant differentiation commutes with the indefinite metric trace on `ricciTensor`: in any
basis `b` of `TangentSpace I x` with `gM`-dual basis `d`,
`∑ j, (∇_w Ric)(b j, d j) = d(Scal_{gM})(w)`. -/
private theorem sum_derivRicciTensor_dualBasis_eq_mvfderiv_scalarCurvature
    {gM : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : gM.IsMetricCompatible cov) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (w : TangentSpace I x) :
    ∑ j, cov.derivRicciTensor x (b j) ((gM x).toBilinForm.dualBasis (gM.nondegenerate x) b j) w =
      mvfderiv I (gM.scalarCurvature cov) x w := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let b₀ := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hU : e.baseSet ∈ 𝓝 x := e.open_baseSet.mem_nhds hx
  let F : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y :=
    fun i y ↦ e.localFrame b₀ i y
  let Φ : Fin (Module.finrank ℝ E) → (y : M) → TangentSpace I y →L[ℝ] ℝ :=
    fun i y ↦ (b₀.coord i).toContinuousLinearMap.comp (e.continuousLinearMapAt ℝ y)
  let D : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y :=
    fun i y ↦ gM.sharp y (Φ i y)
  have hF (i : Fin (Module.finrank ℝ E)) : MDiffAt (T% (F i)) x :=
    (contMDiffAt_localFrame_of_mem (n := ∞) e b₀ i hx).mdifferentiableAt (by simp)
  have hΦ_smooth (i : Fin (Module.finrank ℝ E)) :
      ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (Φ i y)) x := by
    have hon : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun z : M ↦ TangentSpace I z →L[ℝ] Bundle.Trivial M ℝ z) y (Φ i y)) e.baseSet := by
      refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (e := e)
        (e' := trivializationAt ℝ (Bundle.Trivial M ℝ) x) b₀ (f := id) (u := e.baseSet)
        contMDiffOn_id (fun y hy ↦ ⟨hy, by simp [Trivial.eq_trivialization]⟩) fun j ↦ ?_
      have hconst : ContMDiffOn I (I.prod 𝓘(ℝ, ℝ)) ∞
          (fun y : M ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y ((b₀.coord i) (b₀ j)))
          e.baseSet := fun y _ ↦ by
        rw [contMDiffWithinAt_totalSpace_iff]
        exact ⟨contMDiffWithinAt_id,
          by simpa [Trivial.eq_trivialization] using contMDiffWithinAt_const⟩
      refine hconst.congr fun y hy ↦ ?_
      change TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y (Φ i y (e.localFrame b₀ j y)) =
        TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y ((b₀.coord i) (b₀ j))
      refine congrArg (TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y) ?_
      change (b₀.coord i) (e.continuousLinearMapAt ℝ y (e.localFrame b₀ j y)) =
        (b₀.coord i) (b₀ j)
      rw [TauCeti.Manifold.continuousLinearMapAt_localFrame b₀ hy j]
    exact hon.contMDiffAt hU
  have hD (i : Fin (Module.finrank ℝ E)) : MDiffAt (T% (D i)) x :=
    (gM.contMDiffAt_sharp le_rfl (hΦ_smooth i)).mdifferentiableAt (by simp)
  have hFD_dual {y : M} (hy : y ∈ e.baseSet) (i j : Fin (Module.finrank ℝ E)) :
      gM y (F i y) (D j y) = if i = j then 1 else 0 := by
    change gM y (e.localFrame b₀ i y) (gM.sharp y (Φ j y)) = _
    rw [gM.apply_apply_sharp]
    change (b₀.coord j) (e.continuousLinearMapAt ℝ y (e.localFrame b₀ i y)) = _
    rw [TauCeti.Manifold.continuousLinearMapAt_localFrame b₀ hy i,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hScal : gM.scalarCurvature cov =ᶠ[𝓝 x]
      fun y ↦ ∑ i, cov.ricciTensor y (F i y) (D i y) := by
    filter_upwards [hU] with y hy
    rw [gM.scalarCurvature_def,
      LinearMap.BilinForm.metricTrace_eq_sum_of_dual (gM.symm y) (gM.nondegenerate y)
        (cov.ricciTensor y) (e.basisAt b₀ hy) (fun j ↦ D j y) fun i j ↦ by
          rw [← e.localFrame_apply_of_mem_baseSet b₀ hy]; exact hFD_dual hy i j]
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [F]
      rw [e.localFrame_apply_of_mem_baseSet b₀ hy]
  let bx := e.basisAt b₀ hx
  let dx := (gM x).toBilinForm.dualBasis (gM.nondegenerate x) bx
  have hFx (i : Fin (Module.finrank ℝ E)) : F i x = bx i :=
    e.localFrame_apply_of_mem_baseSet b₀ hx
  have hDx_eq : (fun j ↦ D j x) = dx := by
    symm
    refine (LinearMap.BilinForm.dualBasis_eq_iff (gM.nondegenerate x) bx (fun j ↦ D j x)).2
      fun i j ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, gM.apply_comm, ← hFx, hFD_dual hx j i]
  have hDx (i : Fin (Module.finrank ℝ E)) : D i x = dx i := congrFun hDx_eq i
  have hexpF (u : TangentSpace I x) : u = ∑ i, gM x u (D i x) • F i x := by
    conv_lhs => rw [← bx.sum_repr u]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrep : gM x u (D i x) = bx.repr u i := by
      conv_lhs => rw [← bx.sum_repr u]
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, ← hFx,
        hFD_dual hx, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hrep, hFx]
  have hexpD (u : TangentSpace I x) : u = ∑ j, gM x (F j x) u • D j x := by
    conv_lhs => rw [← dx.sum_repr u]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrep : dx.repr u j = gM x (F j x) u := by
      rw [LinearMap.BilinForm.dualBasis_repr_apply, ContinuousLinearMap.toBilinForm_apply,
        gM.apply_comm, hFx]
    rw [hrep, hDx]
  have hpair_deriv (j i : Fin (Module.finrank ℝ E)) :
      gM x (F j x) (cov (D i) x w) = -gM x (cov (F j) x w) (D i x) := by
    have hconst : (fun y ↦ gM y (F j y) (D i y)) =ᶠ[𝓝 x]
        fun _ ↦ if j = i then (1 : ℝ) else 0 :=
      Filter.eventually_of_mem hU fun y hy ↦ hFD_dual hy j i
    have hm := hcov.mvfderiv_eq (hF j) (hD i) w
    rw [hconst.mvfderiv_eq, mvfderiv_const, zero_apply] at hm
    linarith
  have hcancel : ∑ i, cov.ricciTensor x (F i x) (cov (D i) x w) =
      -∑ j, cov.ricciTensor x (cov (F j) x w) (D j x) := by
    have hterm (i : Fin (Module.finrank ℝ E)) :
        cov.ricciTensor x (F i x) (cov (D i) x w) =
          -∑ j, gM x (cov (F j) x w) (D i x) * cov.ricciTensor x (F i x) (D j x) := by
      conv_lhs => rw [hexpD (cov (D i) x w)]
      simp only [map_sum, map_smul, smul_eq_mul, hpair_deriv, neg_mul, Finset.sum_neg_distrib]
    simp_rw [hterm]
    rw [Finset.sum_neg_distrib, neg_inj, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_rhs => rw [hexpF (cov (F j) x w)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hsum_deriv : mvfderiv I (fun y ↦ ∑ i, cov.ricciTensor y (F i y) (D i y)) x w =
      ∑ i, mvfderiv I (fun y ↦ cov.ricciTensor y (F i y) (D i y)) x w := by
    have hfun : (fun y ↦ ∑ i, cov.ricciTensor y (F i y) (D i y)) =
        ∑ i, fun y ↦ cov.ricciTensor y (F i y) (D i y) := by ext y; simp
    have hH : HasMFDerivAt I 𝓘(ℝ)
        (∑ i, fun y ↦ cov.ricciTensor y (F i y) (D i y)) x
        (∑ i, mvfderiv I (fun y ↦ cov.ricciTensor y (F i y) (D i y)) x) :=
      HasMFDerivAt.sum fun i _ ↦
        (cov.mdifferentiableAt_ricciTensor_apply (hF i) (hD i)).hasMFDerivAt
    rw [hfun, mvfderiv_apply_eq_mfderiv_apply, hH.mfderiv]
    exact _root_.sum_apply ..
  let β : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun u v ↦ cov.derivRicciTensor x u v w)
      (fun u₁ u₂ v ↦ by simp) (fun c u v ↦ by simp)
      (fun u v₁ v₂ ↦ by simp) (fun c u v ↦ by simp)
  have hβ_bx : (gM x).toBilinForm.metricTrace (gM.nondegenerate x) β =
      ∑ i, cov.derivRicciTensor x (F i x) (D i x) w := by
    rw [LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (gM.symm x) (gM.nondegenerate x) β bx]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← hFx, ← hDx]; rfl
  have hβ_b : (gM x).toBilinForm.metricTrace (gM.nondegenerate x) β =
      ∑ j, cov.derivRicciTensor x (b j)
        ((gM x).toBilinForm.dualBasis (gM.nondegenerate x) b j) w :=
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (gM.symm x) (gM.nondegenerate x) β b
  rw [← hβ_b, hβ_bx, hScal.mvfderiv_eq, hsum_deriv]
  have hstep (i : Fin (Module.finrank ℝ E)) := cov.derivRicciTensor_apply (hF i) (hD i) w
  simp only [hstep, Finset.sum_sub_distrib, hcancel]
  ring

/-- **Twice-contracted second Bianchi identity** on a smooth manifold with nondegenerate metric
`gM` (without positivity assumptions): for any smooth torsion-free `gM`-compatible connection `cov`,
$2\,\mathrm{div}_{g_M}(\mathrm{Ric})(w) = d(\mathrm{Scal}_{g_M})(w)$. -/
theorem two_mul_divRicci_eq_mvfderiv_scalarCurvature
    {gM : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : gM.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (w : TangentSpace I x) :
    2 * gM.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x w =
      mvfderiv I (gM.scalarCurvature cov) x w := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (gM x).toBilinForm.dualBasis (gM.nondegenerate x) b
  let RicB : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap
  have hsym_deriv (u v z : TangentSpace I x) :
      cov.derivRicciTensor x u v z = cov.derivRicciTensor x v u z := by
    have hcomm : cov.derivRicciTensor x u v = cov.derivRicciTensor x v u := by
      simp only [cov.derivRicciTensor_def]
      exact cov.derivBilinearTensor_apply_comm
        (fun y p q ↦ hcov.ricciTensor_comm ht y p q) u v
    exact DFunLike.congr_fun hcomm z
  have hdiv_b : gM.divBilin cov RicB x w = ∑ i, cov.derivRicciTensor x (b i) w (d i) := by
    rw [gM.divBilin_eq_sum_dualBasis cov RicB x b w]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [cov.derivRicciTensor_def]
  have hdiv_d : gM.divBilin cov RicB x w = ∑ j, cov.derivRicciTensor x w (d j) (b j) := by
    rw [gM.divBilin_eq_sum_dualBasis cov RicB x d w]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdd : (gM x).toBilinForm.dualBasis (gM.nondegenerate x) d j = b j :=
      DFunLike.congr_fun
        (LinearMap.BilinForm.dualBasis_dualBasis (gM.nondegenerate x) (gM.symm x) b) j
    rw [hdd, ← cov.derivRicciTensor_def, hsym_deriv]
  have htrace_lhs (j : Fin (Module.finrank ℝ (TangentSpace I x))) :
      ∑ i, gM x (cov.derivCurvatureTensor cov x (d i) (b j) w (d j)) (b i) =
        cov.derivRicciTensor x w (d j) (b j) - cov.derivRicciTensor x (b j) (d j) w := by
    let L := (((cov.derivCurvatureTensor cov x).flip (b j)).flip w).flip (d j)
    have htr := cov.trace_derivCurvatureTensor_eq_sub ht x (b j) w (d j)
    rw [← LinearMap.BilinForm.metricTrace_compLeft (gM x).toBilinForm (gM.nondegenerate x) L,
      LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (gM.nondegenerate x) _ b] at htr
    exact htr
  have hsum_j :
      ∑ j, ∑ i, gM x (cov.derivCurvatureTensor cov x (d i) (b j) w (d j)) (b i) =
        gM.divBilin cov RicB x w - mvfderiv I (gM.scalarCurvature cov) x w := by
    simp_rw [htrace_lhs]
    rw [Finset.sum_sub_distrib, ← hdiv_d,
      sum_derivRicciTensor_dualBasis_eq_mvfderiv_scalarCurvature hcov x b w]
  have hsum_swap :
      ∑ j, ∑ i, gM x (cov.derivCurvatureTensor cov x (d i) (b j) w (d j)) (b i) =
        -gM.divBilin cov RicB x w := by
    have hskew (j i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        gM x (cov.derivCurvatureTensor cov x (d i) (b j) w (d j)) (b i) =
          -gM x (cov.derivCurvatureTensor cov x (d i) (b j) w (b i)) (d j) := by
      rw [apply_derivCurvatureTensor_eq_neg hcov x (d i) (b j) w (d j) (b i),
        gM.apply_comm x (d j)]
    simp_rw [hskew, Finset.sum_neg_distrib]
    rw [neg_inj, Finset.sum_comm, hdiv_b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let M_i := ((cov.derivCurvatureTensor cov x (d i)).flip w).flip (b i)
    have htr_i : ∑ j, gM x (cov.derivCurvatureTensor cov x (d i) (b j) w (b i)) (d j) =
        LinearMap.trace ℝ (TangentSpace I x) M_i := by
      rw [← LinearMap.BilinForm.metricTrace_compLeft (gM x).toBilinForm (gM.nondegenerate x) M_i,
        LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (gM.symm x) (gM.nondegenerate x) _ b]
      rfl
    rw [htr_i, ← cov.derivRicciTensor_eq_trace x w (b i) (d i), hsym_deriv]
  linarith

end PseudoRiemannianBianchi

/-! ### 3. Levi-Civita Ricci Solitons on Invariant and Anti-Invariant Submanifolds -/

section IntrinsicLCSSoliton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {gM : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- On any manifold carrying an `LCSBaseStructure` `B₀`, a Ricci soliton `(gM, B₀.ξ, c)` has
Levi-Civita Ricci tensor $\mathrm{Ric}(u, v) = -(\alpha(x) + c)\, g_M(u, v) -
\alpha(x)\,\eta(u)\eta(v)$. -/
theorem LCSBaseStructure.ricciTensor_of_ricciSoliton (B₀ : LCSBaseStructure gM) {c : ℝ}
    (hsol : IsRicciSoliton gM B₀.ξ c) (x : M) (u v : TangentSpace I x) :
    gM.leviCivitaConnection.ricciTensor x u v =
      -(B₀.α x + c) * gM x u v - B₀.α x * B₀.η x u * B₀.η x v := by
  have h1 := hsol x u v
  rw [B₀.lieDerivMetric_ξ x u v] at h1
  linarith

/-- On any manifold carrying an `LCSBaseStructure` `B₀`, a Ricci soliton `(gM, B₀.ξ, c)` is
$\eta$-Einstein with smooth coefficients `x ↦ -(B₀.α x + c)` and `x ↦ -B₀.α x`. -/
theorem LCSBaseStructure.isEtaEinsteinWith_of_ricciSoliton (B₀ : LCSBaseStructure gM) {c : ℝ}
    (hsol : IsRicciSoliton gM B₀.ξ c) :
    IsEtaEinsteinWith gM gM.leviCivitaConnection B₀.η
      (fun x ↦ -(B₀.α x + c)) (fun x ↦ -B₀.α x) := by
  refine ⟨(B₀.contMDiff_α.add contMDiff_const).neg, B₀.contMDiff_α.neg, fun x u v ↦ ?_⟩
  rw [B₀.ricciTensor_of_ricciSoliton hsol x u v]
  ring

/-- Pointwise soliton-constant formula on an `LCSBaseStructure` `B₀` carrying a Ricci soliton
`(gM, B₀.ξ, c)`: $c = -(\dim M - 1)(\alpha(x)^2 - \rho(x))$ at every point $x \in M$. -/
theorem LCSBaseStructure.lambda_eq_of_ricciSoliton (B₀ : LCSBaseStructure gM) {c : ℝ}
    (hsol : IsRicciSoliton gM B₀.ξ c) (x : M) :
    c = -(((Module.finrank ℝ E : ℝ) - 1) * (B₀.α x ^ 2 - B₀.ρ x)) := by
  have h1 := B₀.ricciTensor_of_ricciSoliton hsol x (B₀.ξ x) (B₀.ξ x)
  rw [B₀.ricciTensor_ξ_right x (B₀.ξ x), B₀.metric_ξ_self x, B₀.η_ξ x] at h1
  linarith

/-- Scalar curvature of a Ricci soliton `(gM, B₀.ξ, c)` on an `LCSBaseStructure` `B₀`:
$\mathrm{Scal}_{g_M}(y) = -(\dim M - 1)\alpha(y) - (\dim M)\,c$. -/
theorem LCSBaseStructure.scalarCurvature_of_ricciSoliton (B₀ : LCSBaseStructure gM) {c : ℝ}
    (hsol : IsRicciSoliton gM B₀.ξ c) (y : M) :
    gM.scalarCurvature gM.leviCivitaConnection y =
      -((Module.finrank ℝ E : ℝ) - 1) * B₀.α y - (Module.finrank ℝ E : ℝ) * c := by
  have hRic : gM.leviCivitaConnection.ricciTensor y =
      (-(B₀.α y + c)) • (gM y).toBilinForm -
        B₀.α y • (B₀.η y).toLinearMap.smulRight (B₀.η y).toLinearMap := by
    ext u v
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
      LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, smul_eq_mul, mul_assoc] using
      B₀.ricciTensor_of_ricciSoliton hsol y u v
  have hsharp : (gM y).toBilinForm.metricSharp (gM.nondegenerate y) (B₀.η y).toLinearMap =
      B₀.ξ y :=
    ((LinearMap.BilinForm.eq_metricSharp_iff (gM.nondegenerate y) (B₀.ξ y)
      (B₀.η y).toLinearMap).2 fun w ↦ B₀.metric_ξ_left y w).symm
  rw [gM.scalarCurvature_def, hRic, LinearMap.BilinForm.metricTrace_sub,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smulRight,
    TauCeti.finrank_tangentSpace, hsharp]
  simp only [ContinuousLinearMap.coe_coe, B₀.η_ξ y]
  ring

/-- Directional derivative of `scalarCurvature` along `B₀.ξ x` for a Ricci soliton `(gM, B₀.ξ, c)`
on an `LCSBaseStructure` `B₀`. -/
theorem LCSBaseStructure.mvfderiv_scalarCurvature_ξ_of_ricciSoliton (B₀ : LCSBaseStructure gM)
    {c : ℝ} (hsol : IsRicciSoliton gM B₀.ξ c) (x : M) :
    mvfderiv I (gM.scalarCurvature gM.leviCivitaConnection) x (B₀.ξ x) =
      ((Module.finrank ℝ E : ℝ) - 1) * B₀.ρ x := by
  have hfun : gM.scalarCurvature gM.leviCivitaConnection =
      fun y ↦ (-((Module.finrank ℝ E : ℝ) - 1)) • B₀.α y - (Module.finrank ℝ E : ℝ) * c :=
    funext fun y ↦ B₀.scalarCurvature_of_ricciSoliton hsol y
  have hm : MDiffAt (fun y ↦ (-((Module.finrank ℝ E : ℝ) - 1)) • B₀.α y) x :=
    (B₀.mdifferentiableAt_α x).const_smul _
  rw [hfun, mvfderiv_fun_sub hm mdifferentiableAt_const, sub_apply, mvfderiv_const, zero_apply,
    sub_zero, TauCeti.mvfderiv_const_smul (B₀.mdifferentiableAt_α x),
    smul_apply, B₀.mvfderiv_α_ξ x, smul_eq_mul]
  ring

private theorem derivRicciTensor_ξ_of_ricciSoliton (B₀ : LCSBaseStructure gM) {c : ℝ}
    (hsol : IsRicciSoliton gM B₀.ξ c) (x : M) (u v : TangentSpace I x) :
    gM.leviCivitaConnection.derivRicciTensor x v (B₀.ξ x) u =
      B₀.α x ^ 2 * gM x (B₀.φ x u) v := by
  let cov := gM.leviCivitaConnection
  have hV : MDiffAt (T% (extend E v)) x := mdifferentiableAt_extend I E v
  have hVx : extend E v x = v := extend_apply_self E v
  have hRic_ξ (y : M) (w : TangentSpace I y) :
      cov.ricciTensor y w (B₀.ξ y) = -c * B₀.η y w := by
    rw [B₀.ricciTensor_of_ricciSoliton hsol y w (B₀.ξ y), ← B₀.η_apply, B₀.η_ξ y]
    ring
  have hfun : (fun y ↦ cov.ricciTensor y (extend E v y) (B₀.ξ y)) =
      fun y ↦ (-c) • B₀.η y (extend E v y) :=
    funext fun y ↦ hRic_ξ y (extend E v y)
  have hd : mvfderiv I (fun y ↦ cov.ricciTensor y (extend E v y) (B₀.ξ y)) x u =
      (-c) * (B₀.α x * gM x (B₀.φ x u) v + B₀.η x (cov (extend E v) x u)) := by
    rw [hfun, TauCeti.mvfderiv_const_smul (B₀.mdifferentiableAt_η_apply hV),
      smul_apply, B₀.mvfderiv_η_apply hV u, hVx, smul_eq_mul]
  have hRic_φ : cov.ricciTensor x v (cov B₀.ξ x u) =
      -B₀.α x * (B₀.α x + c) * gM x (B₀.φ x u) v := by
    rw [B₀.covDeriv_ξ_eq_smul_φ x u, map_smul, smul_eq_mul,
      B₀.ricciTensor_of_ricciSoliton hsol x v (B₀.φ x u), B₀.η_φ x u,
      gM.apply_comm x v (B₀.φ x u)]
    ring
  have hderiv := cov.derivRicciTensor_apply hV (B₀.mdifferentiableAt_ξ x) u
  rw [hVx] at hderiv
  rw [hderiv, hd, hRic_ξ x (cov (extend E v) x u), hRic_φ]
  ring

/-- Ricci divergence along `B₀.ξ x` for a Ricci soliton `(gM, B₀.ξ, c)` on an `LCSBaseStructure`
`B₀`: $\mathrm{div}_{g_M}(\mathrm{Ric})(\xi_x) = (\dim M - 1)\alpha(x)^2$. -/
theorem LCSBaseStructure.divRicci_ξ_of_ricciSoliton (B₀ : LCSBaseStructure gM) {c : ℝ}
    (hsol : IsRicciSoliton gM B₀.ξ c) (x : M) :
    gM.divBilin gM.leviCivitaConnection
      (fun y ↦ (gM.leviCivitaConnection.ricciTensor y).toContinuousBilinearMap) x (B₀.ξ x) =
      ((Module.finrank ℝ E : ℝ) - 1) * B₀.α x ^ 2 := by
  let cov := gM.leviCivitaConnection
  have hslice : LinearMap.mk₂ ℝ
      (fun u v ↦ cov.derivBilinearTensor
        (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x v (B₀.ξ x) u)
      (fun u₁ u₂ v ↦ map_add _ u₁ u₂) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) =
      (B₀.α x ^ 2) • (gM x).toBilinForm.compLeft (B₀.φ x).toLinearMap := by
    ext u v
    simpa only [LinearMap.mk₂_apply, ← cov.derivRicciTensor_def, LinearMap.smul_apply,
      LinearMap.BilinForm.compLeft_apply, ContinuousLinearMap.toBilinForm_apply,
      ContinuousLinearMap.coe_coe, smul_eq_mul] using
      derivRicciTensor_ξ_of_ricciSoliton B₀ hsol x u v
  rw [gM.divBilin_def, hslice, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_compLeft, B₀.trace_φ x]
  ring

/-- **Bianchi $1$-dimensionality theorem for `LCSBaseStructure` Ricci solitons**: if `(gM, B₀.ξ, c)`
is a Levi-Civita Ricci soliton for an `LCSBaseStructure` `B₀`, then every tangent space of `M` has
dimension $1$. -/
theorem finrank_tangentSpace_eq_one_of_lcs_ricciSoliton (B₀ : LCSBaseStructure gM) {c : ℝ}
    (hsol : IsRicciSoliton gM B₀.ξ c) (x : M) :
    Module.finrank ℝ (TangentSpace I x) = 1 := by
  by_contra hne
  have hm_ne : ((Module.finrank ℝ E : ℝ) - 1) ≠ 0 := by
    rw [← TauCeti.finrank_tangentSpace (I := I) (x := x)]
    intro h0
    have h1 : (Module.finrank ℝ (TangentSpace I x) : ℝ) = (1 : ℕ) := by push_cast; linarith
    exact hne (Nat.cast_injective h1)
  have hρ_eq (y : M) : B₀.ρ y = 2 * B₀.α y ^ 2 := by
    have hbianchi := two_mul_divRicci_eq_mvfderiv_scalarCurvature
      gM.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
      gM.isLeviCivitaConnection_leviCivitaConnection.torsion y (B₀.ξ y)
    rw [B₀.divRicci_ξ_of_ricciSoliton hsol y,
      B₀.mvfderiv_scalarCurvature_ξ_of_ricciSoliton hsol y] at hbianchi
    have hmul : ((Module.finrank ℝ E : ℝ) - 1) * (B₀.ρ y - 2 * B₀.α y ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | hsub
    · exact (hm_ne h0).elim
    · linarith
  have hconst_sq : (fun y ↦ B₀.α y * B₀.α y) = fun _ ↦ B₀.α x * B₀.α x := by
    funext y
    have hlam_y := B₀.lambda_eq_of_ricciSoliton hsol y
    have hlam_x := B₀.lambda_eq_of_ricciSoliton hsol x
    rw [hρ_eq y] at hlam_y
    rw [hρ_eq x] at hlam_x
    have hmul : ((Module.finrank ℝ E : ℝ) - 1) * (B₀.α y * B₀.α y - B₀.α x * B₀.α x) = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul with h0 | hsub
    · exact (hm_ne h0).elim
    · linarith
  have hd := congrArg (fun f ↦ mvfderiv I f x (B₀.ξ x)) hconst_sq
  rw [mvfderiv_fun_mul (B₀.mdifferentiableAt_α x) (B₀.mdifferentiableAt_α x),
    mvfderiv_const, zero_apply] at hd
  simp only [add_apply, smul_apply, B₀.mvfderiv_α_ξ x, smul_eq_mul, hρ_eq x] at hd
  have hcube : B₀.α x * (B₀.α x * B₀.α x) = 0 := by linarith
  rcases mul_eq_zero.mp hcube with h0 | h2
  · exact B₀.α_ne_zero x h0
  · exact B₀.α_ne_zero x (mul_self_eq_zero.mp h2)

end IntrinsicLCSSoliton

section SubmanifoldLeviCivitaSolitons

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {g : ContMDiffNondegenerateMetric (I := I') (M := M')}
  {gM : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {ι : M → M'}

/-! #### Invariant Submanifolds under the Levi-Civita Connection -/

/-- Explicit Levi-Civita Ricci tensor formula on an invariant submanifold carrying a Ricci soliton
`(gM, S.xiSub B, c)`:
$S(u, v) = -(\alpha(\iota(x)) + c)\,g_M(u, v) - \alpha(\iota(x))\,\eta_M(u)\eta_M(v)$. -/
theorem ricciTensor_of_invariant_ricciSoliton [T2Space M] {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) {c : ℝ}
    (hsol : IsRicciSoliton gM (S.xiSub B) c) (x : M) (u v : TangentSpace I x) :
    gM.leviCivitaConnection.ricciTensor x u v =
      -(B.α (ι x) + c) * gM x u v - B.α (ι x) * S.etaSub B x u * S.etaSub B x v := by
  have hsol' : IsRicciSoliton gM (hinv.inducedLCSBase).ξ c := by
    rwa [inducedLCSBase_ξ]
  simpa only [inducedLCSBase_α, inducedLCSBase_η] using
    (hinv.inducedLCSBase).ricciTensor_of_ricciSoliton hsol' x u v

/-- Explicit $\eta$-Einstein decomposition on an invariant submanifold carrying a Levi-Civita Ricci
soliton `(gM, S.xiSub B, c)`. -/
theorem isEtaEinsteinWith_of_invariant_ricciSoliton [T2Space M] {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) {c : ℝ}
    (hsol : IsRicciSoliton gM (S.xiSub B) c) :
    IsEtaEinsteinWith gM gM.leviCivitaConnection (S.etaSub B)
      (fun x ↦ -(B.α (ι x) + c)) (fun x ↦ -B.α (ι x)) := by
  refine ⟨((B.contMDiff_α.comp S.contMDiff_ι).add contMDiff_const).neg,
    (B.contMDiff_α.comp S.contMDiff_ι).neg, fun x u v ↦ ?_⟩
  rw [ricciTensor_of_invariant_ricciSoliton hinv hsol x u v]
  ring

/-- Pointwise soliton-constant relation on a Hausdorff invariant submanifold carrying a Levi-Civita
Ricci soliton `(gM, S.xiSub B, c)`:
$c = -(\dim M - 1)(\alpha(\iota(x))^2 - \rho(\iota(x)))$. -/
theorem lambda_eq_of_invariant_ricciSoliton [T2Space M] {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) {c : ℝ}
    (hsol : IsRicciSoliton gM (S.xiSub B) c) (x : M) :
    c = -(((Module.finrank ℝ E : ℝ) - 1) * (B.α (ι x) ^ 2 - B.ρ (ι x))) := by
  have hsol' : IsRicciSoliton gM (hinv.inducedLCSBase).ξ c := by
    rwa [inducedLCSBase_ξ]
  simpa only [inducedLCSBase_α, inducedLCSBase_ρ] using
    (hinv.inducedLCSBase).lambda_eq_of_ricciSoliton hsol' x

/-- Every Hausdorff invariant submanifold carrying a Levi-Civita Ricci soliton `(gM, S.xiSub B, c)`
is totally geodesic ($h = 0$). -/
theorem isTotallyGeodesic_of_invariant_ricciSoliton [T2Space M] {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) {c : ℝ}
    (hsol : IsRicciSoliton gM (S.xiSub B) c) :
    S.IsTotallyGeodesic := by
  intro x u v
  have hsol' : IsRicciSoliton gM (hinv.inducedLCSBase).ξ c := by
    rwa [inducedLCSBase_ξ]
  have hdim : Module.finrank ℝ (TangentSpace I x) = 1 :=
    finrank_tangentSpace_eq_one_of_lcs_ricciSoliton hinv.inducedLCSBase hsol' x
  have hspan : Submodule.span ℝ ({S.xiSub B x} : Set (TangentSpace I x)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_span_singleton (xiSub_ne_zero hinv.isXiTangent x)).trans hdim.symm)
  have hv : v ∈ Submodule.span ℝ ({S.xiSub B x} : Set (TangentSpace I x)) := by
    rw [hspan]; trivial
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [map_smul, secondFundForm_xiSub_right hinv x u, smul_zero]

/-- Every Hausdorff invariant submanifold carrying a Levi-Civita Ricci soliton `(gM, S.xiSub B, c)`
is minimal ($H = 0$). -/
theorem isMinimal_of_invariant_ricciSoliton [T2Space M] {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) {c : ℝ}
    (hsol : IsRicciSoliton gM (S.xiSub B) c) :
    S.IsMinimal :=
  (isTotallyGeodesic_of_invariant_ricciSoliton hinv hsol).isMinimal

/-- If `(gM, S.xiSub L.toLCSBaseStructure, c)` is a Levi-Civita Ricci soliton on a Hausdorff
invariant submanifold `M` of an $(LCS)_n$-manifold, then `M` is $\eta$-Einstein and minimal. -/
theorem etaEinstein_and_minimal_of_invariant_ricciSoliton [T2Space M]
    (L : LCSStructure g) (S : SemiRiemannianSubmanifold g gM ι)
    (hinv : IsInvariantSubmanifold L.toLCSBaseStructure S) {c : ℝ}
    (hsol : IsRicciSoliton gM (S.xiSub L.toLCSBaseStructure) c) :
    IsEtaEinstein gM gM.leviCivitaConnection (S.etaSub L.toLCSBaseStructure) ∧ S.IsMinimal :=
  ⟨(isEtaEinsteinWith_of_invariant_ricciSoliton hinv hsol).isEtaEinstein,
   isMinimal_of_invariant_ricciSoliton hinv hsol⟩

/-- On any nonempty Hausdorff invariant submanifold `M` of an $(LCS)_n$-manifold, a Levi-Civita
Ricci soliton `(gM, S.xiSub L.toLCSBaseStructure, c)` forces $\dim M = 1$ and is steady
($c = 0$). -/
theorem finrank_eq_one_and_steady_of_invariant_ricciSoliton [T2Space M] [Nonempty M]
    (L : LCSStructure g) (S : SemiRiemannianSubmanifold g gM ι)
    (hinv : IsInvariantSubmanifold L.toLCSBaseStructure S) {c : ℝ}
    (hsol : IsRicciSoliton gM (S.xiSub L.toLCSBaseStructure) c) :
    Module.finrank ℝ E = 1 ∧ IsSteadySoliton c := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hsol' : IsRicciSoliton gM (hinv.inducedLCSBase).ξ c := by
    rwa [inducedLCSBase_ξ]
  have hdim : Module.finrank ℝ E = 1 := by
    rw [← TauCeti.finrank_tangentSpace (I := I) (x := x)]
    exact finrank_tangentSpace_eq_one_of_lcs_ricciSoliton hinv.inducedLCSBase hsol' x
  refine ⟨hdim, ?_⟩
  rw [isSteadySoliton_iff, lambda_eq_of_invariant_ricciSoliton hinv hsol x, hdim]
  norm_num

/-- Algebraic soliton-regime sign comparison for $c = -(m - 1)\Delta$ when $1 < m$: multiplying by
$-(m - 1) < 0$ reverses strict inequalities, so `c` is shrinking iff `0 < Δ`, steady iff `Δ = 0`,
and expanding iff `Δ < 0`. -/
theorem soliton_sign_iff_of_lambda_eq {m : ℕ} (hm : 1 < m) {c Δ : ℝ}
    (hc : c = -(((m : ℝ) - 1) * Δ)) :
    (IsShrinkingSoliton c ↔ 0 < Δ) ∧
      (IsSteadySoliton c ↔ Δ = 0) ∧
      (IsExpandingSoliton c ↔ Δ < 0) := by
  have hm_pos : 0 < (m : ℝ) - 1 := by
    have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    linarith
  subst hc
  simp only [isShrinkingSoliton_iff, isSteadySoliton_iff, isExpandingSoliton_iff]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ring⟩,
    ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · nlinarith
  · nlinarith
  · have hmul : ((m : ℝ) - 1) * Δ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hm_pos.ne'
  · nlinarith
  · nlinarith

/-! #### Anti-Invariant Submanifolds under the Levi-Civita Connection -/

/-- **Automatic $\xi$-tangency of positive-dimensional anti-invariant submanifolds**: in an ambient
$(LCS)_n$-manifold `L`, every anti-invariant semi-Riemannian submanifold modelled on a nontrivial
space `E` automatically contains $\xi$ in its tangent bundle everywhere. -/
theorem isXiTangent_of_antiInvariant [Nontrivial E]
    (L : LCSStructure g) (S : SemiRiemannianSubmanifold g gM ι)
    (hanti : IsAntiInvariantSubmanifold L.toLCSBaseStructure S) :
    IsXiTangent L.toLCSBaseStructure S := by
  let B := L.toLCSBaseStructure
  rw [isXiTangent_def]
  intro x
  have hgM_eq (u v : TangentSpace I x) :
      gM x u v = -(S.etaSub B x u * S.etaSub B x v) := by
    have h0 := metric_φ_mfderiv_eq_zero_of_antiInvariant hanti x u v
    rw [B.metric_φ_left, ← S.metric_pullback, ← etaSub_apply_eq_η (S := S),
      ← etaSub_apply_eq_η (S := S)] at h0
    linarith
  have hTx_nt : Nontrivial (TangentSpace I x) := by
    have hpos : 0 < Module.finrank ℝ (TangentSpace I x) := by
      rw [TauCeti.finrank_tangentSpace]
      exact Module.finrank_pos
    exact Module.nontrivial_of_finrank_pos hpos
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : TangentSpace I x)
  have hxi_ne : S.xiSub B x ≠ 0 := by
    intro hzero
    refine hu₀ ((gM.nondegenerate x).1 u₀ fun v ↦ ?_)
    change gM x u₀ v = 0
    rw [hgM_eq u₀ v, S.etaSub_apply, hzero, map_zero, zero_mul, neg_zero]
  let t : ℝ := S.etaSub B x (S.xiSub B x)
  have ht_eq : t = -(t * t) := by
    dsimp only [t]
    conv_lhs => rw [S.etaSub_apply]
    exact hgM_eq (S.xiSub B x) (S.xiSub B x)
  have ht_ne : t ≠ 0 := by
    intro ht0
    refine hxi_ne ((gM.nondegenerate x).1 (S.xiSub B x) fun v ↦ ?_)
    change gM x (S.xiSub B x) v = 0
    rw [hgM_eq (S.xiSub B x) v]
    change -(t * S.etaSub B x v) = 0
    rw [ht0, zero_mul, neg_zero]
  have ht_neg_one : t = -1 := by
    have hfac : t * (t + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact (ht_ne h0).elim
    · linarith
  have hxi_norm : gM x (S.xiSub B x) (S.xiSub B x) = -1 := by
    rw [← S.etaSub_apply]
    exact ht_neg_one
  let w : TangentSpace I' (ι x) := S.normProj x (B.ξ (ι x))
  have hw_mem : w ∈ S.normalSubspace x := S.normProj_mem_normalSubspace x (B.ξ (ι x))
  have hdecomp : mfderiv I I' ι x (S.xiSub B x) + w = B.ξ (ι x) := by
    rw [S.xiSub_def]
    exact S.mfderiv_tanProj_add_normProj x (B.ξ (ι x))
  have hortho_tan : g (ι x) (mfderiv I I' ι x (S.xiSub B x)) w = 0 := hw_mem (S.xiSub B x)
  have hortho_tan' : g (ι x) w (mfderiv I I' ι x (S.xiSub B x)) = 0 :=
    S.metric_eq_zero_of_mem_normalSubspace hw_mem (S.xiSub B x)
  have hww : g (ι x) w w = 0 := by
    have hself : g (ι x) (B.ξ (ι x)) (B.ξ (ι x)) = -1 := B.metric_ξ_self (ι x)
    simp only [← hdecomp, map_add, add_apply, hortho_tan, hortho_tan', ← S.metric_pullback,
      hxi_norm] at hself
    linarith
  have hortho_ξ : g (ι x) (B.ξ (ι x)) w = 0 := by
    rw [← hdecomp, map_add, add_apply, hortho_tan, hww, add_zero]
  have hT_time : g (ι x) (B.ξ (ι x)) (B.ξ (ι x)) < 0 := by
    rw [B.metric_ξ_self]; norm_num
  have hw_zero : w = 0 := by
    by_contra hw_ne
    have hpos := L.isLorentzian.pos_of_ortho_timelike hT_time hortho_ξ hw_ne
    linarith
  rw [← hdecomp, hw_zero, add_zero]
  exact S.mfderiv_mem_tangentSubspace x (S.xiSub B x)

/-- On any anti-invariant submanifold of an $(LCS)_n$-manifold (without extra dimension or
$\xi$-tangency hypotheses), `S.xiSub L.toLCSBaseStructure` is a Levi-Civita Killing field. -/
theorem isKillingField_of_antiInvariant
    (L : LCSStructure g) (S : SemiRiemannianSubmanifold g gM ι)
    (hanti : IsAntiInvariantSubmanifold L.toLCSBaseStructure S) :
    gM.IsKillingField gM.leviCivitaConnection (S.xiSub L.toLCSBaseStructure) := by
  by_cases hE : Nontrivial E
  · exact isKillingField_xiSub_of_antiInvariant hanti (isXiTangent_of_antiInvariant L S hanti)
  · rw [not_nontrivial_iff_subsingleton] at hE
    rw [gM.isKillingField_def]
    intro x
    have hsub : Subsingleton (TangentSpace I x) := (tangentSpaceCastModel I x).toEquiv.subsingleton
    ext u v
    rw [Subsingleton.elim u 0]
    simp

/-- On any Hausdorff anti-invariant submanifold of an $(LCS)_n$-manifold, a Levi-Civita Ricci
soliton `(gM, S.xiSub L.toLCSBaseStructure, c)` is Einstein with constant `-c`. -/
theorem isEinsteinWith_of_antiInvariant_ricciSoliton [T2Space M]
    (L : LCSStructure g) (S : SemiRiemannianSubmanifold g gM ι)
    (hanti : IsAntiInvariantSubmanifold L.toLCSBaseStructure S) {c : ℝ}
    (hsol : IsRicciSoliton gM (S.xiSub L.toLCSBaseStructure) c) :
    IsEinsteinWith gM gM.leviCivitaConnection (-c) :=
  isEinsteinWith_neg_of_isRicciSolitonFor_of_isKillingField hsol
    (isKillingField_of_antiInvariant L S hanti)

/-- If `(gM, S.xiSub L.toLCSBaseStructure, c)` is a Levi-Civita Ricci soliton on a Hausdorff
anti-invariant submanifold `M` of an $(LCS)_n$-manifold, then `M` is Einstein and
`S.xiSub L.toLCSBaseStructure` is a Killing vector field. -/
theorem einstein_and_killing_of_antiInvariant_ricciSoliton [T2Space M]
    (L : LCSStructure g) (S : SemiRiemannianSubmanifold g gM ι)
    (hanti : IsAntiInvariantSubmanifold L.toLCSBaseStructure S) {c : ℝ}
    (hsol : IsRicciSoliton gM (S.xiSub L.toLCSBaseStructure) c) :
    IsEinstein gM gM.leviCivitaConnection ∧
      gM.IsKillingField gM.leviCivitaConnection (S.xiSub L.toLCSBaseStructure) :=
  ⟨(isEinsteinWith_of_antiInvariant_ricciSoliton L S hanti hsol).isEinstein,
   isKillingField_of_antiInvariant L S hanti⟩

/-- Every Levi-Civita Ricci soliton `(gM, S.xiSub L.toLCSBaseStructure, c)` on a nonempty
positive-dimensional Hausdorff anti-invariant submanifold of an $(LCS)_n$-manifold is steady
($c = 0$). -/
theorem isSteadySoliton_of_antiInvariant_ricciSoliton [T2Space M] [Nonempty M] [Nontrivial E]
    (L : LCSStructure g) (S : SemiRiemannianSubmanifold g gM ι)
    (hanti : IsAntiInvariantSubmanifold L.toLCSBaseStructure S) {c : ℝ}
    (hsol : IsRicciSoliton gM (S.xiSub L.toLCSBaseStructure) c) :
    IsSteadySoliton c := by
  let B := L.toLCSBaseStructure
  have hξ := isXiTangent_of_antiInvariant L S hanti
  obtain ⟨x⟩ := ‹Nonempty M›
  have heinst := isEinsteinWith_of_antiInvariant_ricciSoliton L S hanti hsol x
    (S.xiSub B x) (S.xiSub B x)
  rw [ricciTensor_xiSub_of_antiInvariant hanti hξ x (S.xiSub B x),
    metric_xiSub_self hξ x] at heinst
  rw [isSteadySoliton_iff]
  linarith

end SubmanifoldLeviCivitaSolitons

/-! ### 4. Quarter-Symmetric Metric Connection Ricci Solitons -/

section SubmanifoldQSMCSolitons

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [T2Space M'] [IsManifold I' ∞ M']
  {g : ContMDiffNondegenerateMetric (I := I') (M := M')}
  {gM : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {ι : M → M'}

/-- Explicit Levi-Civita Ricci tensor formula on an invariant submanifold carrying a Ricci soliton
`(gM, S.xiSub B, c)` with respect to the induced quarter-symmetric metric connection
`S.inducedConnection B.qsmcConnection`: writing $a = \dim M - 1 = \mathrm{tr}(\phi_{M, x})$,
$S(v, w) = (2\alpha(\iota(x))(a - 1) + 2 - a - c)\,g_M(v, w) +
(\alpha(\iota(x))(2a - \dim M - 1) + 2 - a)\,\eta_M(v)\eta_M(w)$. -/
theorem ricciTensor_of_invariant_qsmc_ricciSoliton {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) {c : ℝ}
    (hsol : IsRicciSolitonFor gM (S.inducedConnection B.qsmcConnection) (S.xiSub B) c)
    (x : M) (v w : TangentSpace I x) :
    let a := (Module.finrank ℝ E : ℝ) - 1
    gM.leviCivitaConnection.ricciTensor x v w =
      (2 * B.α (ι x) * (a - 1) + 2 - a - c) * gM x v w +
        (B.α (ι x) * (2 * a - (Module.finrank ℝ E : ℝ) - 1) + 2 - a) *
          S.etaSub B x v * S.etaSub B x w := by
  intro a
  have h1 := hsol x v w
  have hric := ricciTensor_inducedQsmc_expanded hinv x v w
  dsimp only at hric
  rw [trace_inducedLCSBase_φ hinv x] at hric
  rw [lieDerivMetric_inducedQsmc_xiSub hinv x v w, hric] at h1
  dsimp only [a]
  linarith

/-- Explicit Levi-Civita $\eta$-Einstein decomposition on an invariant submanifold carrying a Ricci
soliton with respect to `S.inducedConnection B.qsmcConnection`. -/
theorem isEtaEinsteinWith_of_invariant_qsmc_ricciSoliton {B : LCSBaseStructure g}
    {S : SemiRiemannianSubmanifold g gM ι} (hinv : IsInvariantSubmanifold B S) {c : ℝ}
    (hsol : IsRicciSolitonFor gM (S.inducedConnection B.qsmcConnection) (S.xiSub B) c) :
    let a := (Module.finrank ℝ E : ℝ) - 1
    IsEtaEinsteinWith gM gM.leviCivitaConnection (S.etaSub B)
      (fun x ↦ 2 * B.α (ι x) * (a - 1) + 2 - a - c)
      (fun x ↦ B.α (ι x) * (2 * a - (Module.finrank ℝ E : ℝ) - 1) + 2 - a) := by
  intro a
  have hα : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ B.α (ι x)) := B.contMDiff_α.comp S.contMDiff_ι
  refine ⟨(((contMDiff_const.mul hα).mul contMDiff_const).add contMDiff_const).sub
      contMDiff_const |>.sub contMDiff_const,
    ((hα.mul contMDiff_const).add contMDiff_const).sub contMDiff_const,
    fun x v w ↦ ricciTensor_of_invariant_qsmc_ricciSoliton hinv hsol x v w⟩

/-- If `(gM, S.xiSub L.toLCSBaseStructure, c)` is a Ricci soliton on an invariant submanifold `M`
of an $(LCS)_n$-manifold with respect to the induced quarter-symmetric metric connection, then `M`
is $\eta$-Einstein with respect to its Levi-Civita connection. -/
theorem etaEinstein_of_invariant_qsmc_ricciSoliton
    (L : LCSStructure g) (S : SemiRiemannianSubmanifold g gM ι)
    (hinv : IsInvariantSubmanifold L.toLCSBaseStructure S) {c : ℝ}
    (hsol : IsRicciSolitonFor gM (S.inducedConnection L.qsmcConnection)
      (S.xiSub L.toLCSBaseStructure) c) :
    IsEtaEinstein gM gM.leviCivitaConnection (S.etaSub L.toLCSBaseStructure) :=
  (isEtaEinsteinWith_of_invariant_qsmc_ricciSoliton hinv hsol).isEtaEinstein

omit [T2Space M] [T2Space M'] in
/-- On any anti-invariant submanifold of an $(LCS)_n$-manifold, `S.xiSub L.toLCSBaseStructure` is a
Killing field with respect to the induced quarter-symmetric metric connection. -/
theorem isKillingField_inducedQsmc_of_antiInvariant
    (L : LCSStructure g) (S : SemiRiemannianSubmanifold g gM ι)
    (hanti : IsAntiInvariantSubmanifold L.toLCSBaseStructure S) :
    gM.IsKillingField (S.inducedConnection L.qsmcConnection) (S.xiSub L.toLCSBaseStructure) := by
  by_cases hE : Nontrivial E
  · exact isKillingField_inducedQsmc_xiSub_of_antiInvariant hanti
      (isXiTangent_of_antiInvariant L S hanti)
  · rw [not_nontrivial_iff_subsingleton] at hE
    rw [gM.isKillingField_def]
    intro x
    have hsub : Subsingleton (TangentSpace I x) := (tangentSpaceCastModel I x).toEquiv.subsingleton
    ext u v
    rw [Subsingleton.elim u 0]
    simp

/-- On an anti-invariant submanifold of an $(LCS)_n$-manifold, a Ricci soliton
`(gM, S.xiSub L.toLCSBaseStructure, c)` with respect to `S.inducedConnection L.qsmcConnection` is
Einstein with constant `-c` for `gM.leviCivitaConnection`. -/
theorem isEinsteinWith_of_antiInvariant_qsmc_ricciSoliton
    (L : LCSStructure g) (S : SemiRiemannianSubmanifold g gM ι)
    (hanti : IsAntiInvariantSubmanifold L.toLCSBaseStructure S) {c : ℝ}
    (hsol : IsRicciSolitonFor gM (S.inducedConnection L.qsmcConnection)
      (S.xiSub L.toLCSBaseStructure) c) :
    IsEinsteinWith gM gM.leviCivitaConnection (-c) := by
  have heq := isEinsteinWith_neg_of_isRicciSolitonFor_of_isKillingField hsol
    (isKillingField_inducedQsmc_of_antiInvariant L S hanti)
  rw [isEinsteinWith_def] at heq ⊢
  intro x v w
  rw [← ricciTensor_inducedQsmc_eq_leviCivita_of_antiInvariant hanti x v w]
  exact heq x v w

/-- If `(gM, S.xiSub L.toLCSBaseStructure, c)` is a Ricci soliton on an anti-invariant submanifold
`M` of an $(LCS)_n$-manifold with respect to the induced quarter-symmetric metric connection, then
`M` is $\eta$-Einstein with respect to its Levi-Civita connection. -/
theorem etaEinstein_of_antiInvariant_qsmc_ricciSoliton
    (L : LCSStructure g) (S : SemiRiemannianSubmanifold g gM ι)
    (hanti : IsAntiInvariantSubmanifold L.toLCSBaseStructure S) {c : ℝ}
    (hsol : IsRicciSolitonFor gM (S.inducedConnection L.qsmcConnection)
      (S.xiSub L.toLCSBaseStructure) c) :
    IsEtaEinstein gM gM.leviCivitaConnection (S.etaSub L.toLCSBaseStructure) :=
  (isEinsteinWith_of_antiInvariant_qsmc_ricciSoliton L S hanti hsol).isEinstein.isEtaEinstein
    (S.etaSub L.toLCSBaseStructure)

/-! ### 5. Summary Classification of Submanifold Ricci Solitons -/

/-- Four-part summary of the induced Levi-Civita Ricci geometry of invariant and anti-invariant
submanifolds of an $(LCS)_n$-manifold carrying a Ricci soliton along $\xi^\top$ with respect to the
Levi-Civita connection or the induced quarter-symmetric metric connection. -/
theorem submanifold_ricciSoliton_summary
    (L : LCSStructure g) (S : SemiRiemannianSubmanifold g gM ι) {c : ℝ} :
    (IsInvariantSubmanifold L.toLCSBaseStructure S →
      IsRicciSoliton gM (S.xiSub L.toLCSBaseStructure) c →
      IsEtaEinstein gM gM.leviCivitaConnection (S.etaSub L.toLCSBaseStructure)) ∧
    (IsAntiInvariantSubmanifold L.toLCSBaseStructure S →
      IsRicciSoliton gM (S.xiSub L.toLCSBaseStructure) c →
      IsEinstein gM gM.leviCivitaConnection) ∧
    (IsInvariantSubmanifold L.toLCSBaseStructure S →
      IsRicciSolitonFor gM (S.inducedConnection L.qsmcConnection)
        (S.xiSub L.toLCSBaseStructure) c →
      IsEtaEinstein gM gM.leviCivitaConnection (S.etaSub L.toLCSBaseStructure)) ∧
    (IsAntiInvariantSubmanifold L.toLCSBaseStructure S →
      IsRicciSolitonFor gM (S.inducedConnection L.qsmcConnection)
        (S.xiSub L.toLCSBaseStructure) c →
      IsEtaEinstein gM gM.leviCivitaConnection (S.etaSub L.toLCSBaseStructure)) :=
  ⟨fun hinv hsol ↦ (etaEinstein_and_minimal_of_invariant_ricciSoliton L S hinv hsol).1,
   fun hanti hsol ↦ (einstein_and_killing_of_antiInvariant_ricciSoliton L S hanti hsol).1,
   fun hinv hsol ↦ etaEinstein_of_invariant_qsmc_ricciSoliton L S hinv hsol,
   fun hanti hsol ↦ etaEinstein_of_antiInvariant_qsmc_ricciSoliton L S hanti hsol⟩

end SubmanifoldQSMCSolitons

end Papers.arxiv_1707_06815
