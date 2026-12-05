module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson L. A. de Araujo, "Asymptotic
   behavior for the radial eigenvalues of p-Laplacian in certain annular domains",
   arXiv:1705.05182v1, https://arxiv.org/abs/1705.05182v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HalfLinearDirichlet.Spectrum
public import Papers.arxiv_1705_05182.AnnularPDE
public import Papers.arxiv_1705_05182.ChangeOfVariables

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Radial Eigenvalue Sequences, Spectral Identifications, and Zhang's Estimate

This module formalizes the three genuine Dirichlet eigenvalue sequences appearing in Section 1 of
`main.tex` (`arXiv:1705.05182v1`), proves their non-tautological
spectral identifications via the radial Sobolev PDE–ODE equivalence and the radial-to-unit-interval
change of variables, establishes the fundamental spectral properties of the transformed problem on
$(0, 1)$, and derives Zhang's two-sided eigenvalue inequality in terms of the truncated integral
means $\bar{q}_-(R, \overline{R})$ and $\bar{q}_+(R, \overline{R})$ under standard Lean axioms.

## Main declarations

* `IsRadialWeakAnnularEigenpair` (with `_def`, `_iff`, `.const_mul`),
  `isRadialWeakAnnularEigenpair_iff_isRadialODEEigenpair`,
  `isRadialWeakAnnularEigenpair_iff_isHalfLinearDirichletEigenpair`,
  `radialPDEEigenvalue`, `radialPDEEigenvalue_spec`,
  `eq_radialPDEEigenvalue_of_isRadialWeakAnnularEigenpair`: radial weak Sobolev eigenpairs on
  $\Omega_{R,\overline{R}}$, regularity bridge to the $1$-dimensional weighted half-linear ODE,
  and the radial PDE eigenvalue sequence $\lambda_k^{\mathrm{rad}}(R, \overline{R})$.
* `radialODEEigenvalue` (with `_def`, `_spec`),
  `eq_radialODEEigenvalue_of_isHalfLinearDirichletEigenpair`,
  `radialODEEigenvalue_eq_radialPDEEigenvalue`, `radialPDEEigenvalue_pos`,
  `strictMono_radialPDEEigenvalue`, `tendsto_radialPDEEigenvalue_atTop`,
  `setOf_exists_isRadialODESolOn_eq`, `setOf_exists_weakAnnularRadial_eq`,
  `ncard_zeros_of_radialPDEEigenvalue_sol`: the $1$-dimensional radial ODE eigenvalue sequence on
  $(R, \overline{R})$, $\lambda_k = \lambda_k^{\mathrm{rad}}$, unindexed spectral exhaustion, and
  nodal count characterization.
* `isHalfLinearDirichletEigenpair_annularWeight_of_radial`,
  `isHalfLinearDirichletEigenpair_radial_of_annularWeight`,
  `isHalfLinearDirichletEigenpair_radial_iff_annularWeight`,
  `annularEigenvalue` (with `_def`, `_spec`, `_pos`),
  `eq_annularEigenvalue_of_isHalfLinearDirichletEigenpair`,
  `annularEigenvalue_eq_radialODEEigenvalue`, `annularEigenvalue_eq_radialPDEEigenvalue`,
  `strictMono_annularEigenvalue`, `tendsto_annularEigenvalue_atTop`,
  `setOf_exists_unitAnnularDirichlet_eq`, `ncard_zeros_of_annularEigenvalue_sol`: unit-interval
  Dirichlet eigenvalues, change-of-variables spectral identifications, unindexed exhaustion, and
  nodal count characterization for $1 < p \le N$.
* `qBarMinus_eq_zhangMeanNeg`, `qBarPlus_eq_zhangMeanPos`, `qBarMinus_pos`, `qBarPlus_pos`,
  `qBarMinus_eq_integral_abs`, `qBarPlus_eq_integral_abs`, `zhang_bounds_annularEigenvalue`,
  `zhang_bounds_radialPDEEigenvalue`: integral mean identities and Zhang's two-sided eigenvalue
  bounds in terms of `Real.zhangPiP`.

## Source correspondence

* `main.tex` (`arXiv:1705.05182v1`), Section 1 and Section 2:
  - Eqs. (1.1), (1.3), and $\lambda_k = \lambda_k^{\mathrm{rad}}$
    (L106–116, L127–142): `IsRadialWeakAnnularEigenpair`,
    `isRadialWeakAnnularEigenpair_iff_isHalfLinearDirichletEigenpair`, `radialPDEEigenvalue`,
    `radialODEEigenvalue`, `radialODEEigenvalue_eq_radialPDEEigenvalue`,
    `setOf_exists_isRadialODESolOn_eq`, `setOf_exists_weakAnnularRadial_eq`,
    `ncard_zeros_of_radialPDEEigenvalue_sol`.
  - Change of variables to Eq. (1.4) and spectral properties (L143–173):
    `isHalfLinearDirichletEigenpair_radial_iff_annularWeight`, `annularEigenvalue`,
    `annularEigenvalue_eq_radialODEEigenvalue`, `annularEigenvalue_eq_radialPDEEigenvalue`,
    `annularEigenvalue_spec`, `annularEigenvalue_pos`, `strictMono_annularEigenvalue`,
    `tendsto_annularEigenvalue_atTop`, `setOf_exists_unitAnnularDirichlet_eq`,
    `ncard_zeros_of_annularEigenvalue_sol`.
  - Generalized constant Eq. (1.7) (`Real.zhangPiP`), integral means $\bar{q}_\mp$, and
    Zhang's inequality Eq. (1.8) (L176–190, L367–385): `qBarMinus_eq_zhangMeanNeg`,
    `qBarPlus_eq_zhangMeanPos`, `qBarMinus_eq_integral_abs`, `qBarPlus_eq_integral_abs`,
    `zhang_bounds_annularEigenvalue`, `zhang_bounds_radialPDEEigenvalue`.
-/

public section

noncomputable section

namespace Papers.arxiv_1705_05182

open Filter MeasureTheory ODE Real Set TauCeti TauCeti.Manifold
open scoped ENNReal Topology

/-! ### Section 1: Radial Weak Annular Eigenpairs and PDE–ODE Regularity Bridge -/

section RadialWeakEigenpairs

/-- A pair $(\lambda, w)$ is a $k$-th radial weak $p$-Laplacian eigenpair on the annulus
$\Omega_{R,\overline{R}} \subset \mathbb{R}^N$ if $0 < R < \overline{R}$, $1 < p$, $k \ge 1$,
$w \in C^1([R, \overline{R}])$ vanishes at $R$ and $\overline{R}$ with finitely many zeros in
$(R, \overline{R})$ of exact count $k - 1$, and its radial Sobolev lift in
$W^{1,p}_0(\Omega_{R,\overline{R}})$ is a weak $p$-Laplacian eigenpair with eigenvalue $\lambda$.
-/
def IsRadialWeakAnnularEigenpair (N : ℕ) (p R Rbar : ℝ) (k : ℕ) (lam : ℝ) (w : ℝ → ℝ) : Prop :=
  ∃ (hR : 0 < R) (hRbar : R < Rbar) (hp : 1 < p)
    (hw : ContDiffOn ℝ 1 w (Icc R Rbar)) (hwR : w R = 0) (hwRbar : w Rbar = 0),
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
    0 < k ∧ {r ∈ Ioo R Rbar | w r = 0}.Finite ∧
      {r ∈ Ioo R Rbar | w r = 0}.ncard = k - 1 ∧
      IsWeakAnnularPLaplaceEigenpair N R Rbar (ENNReal.ofReal p) lam
        (annularRadialW1p0 (p := ENNReal.ofReal p) N hR hRbar ENNReal.ofReal_ne_top
          hw hwR hwRbar : W1p volume (annularDomain N R Rbar) (ENNReal.ofReal p))

/-- Definitional unfolding of `IsRadialWeakAnnularEigenpair`. -/
theorem isRadialWeakAnnularEigenpair_def (N : ℕ) (p R Rbar : ℝ) (k : ℕ) (lam : ℝ) (w : ℝ → ℝ) :
    IsRadialWeakAnnularEigenpair N p R Rbar k lam w =
      ∃ (hR : 0 < R) (hRbar : R < Rbar) (hp : 1 < p)
        (hw : ContDiffOn ℝ 1 w (Icc R Rbar)) (hwR : w R = 0) (hwRbar : w Rbar = 0),
        let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
        0 < k ∧ {r ∈ Ioo R Rbar | w r = 0}.Finite ∧
          {r ∈ Ioo R Rbar | w r = 0}.ncard = k - 1 ∧
          IsWeakAnnularPLaplaceEigenpair N R Rbar (ENNReal.ofReal p) lam
            (annularRadialW1p0 (p := ENNReal.ofReal p) N hR hRbar ENNReal.ofReal_ne_top
              hw hwR hwRbar : W1p volume (annularDomain N R Rbar) (ENNReal.ofReal p)) := by
  rfl

/-- Characterization of `IsRadialWeakAnnularEigenpair`. -/
theorem isRadialWeakAnnularEigenpair_iff {N : ℕ} {p R Rbar : ℝ} {k : ℕ} {lam : ℝ} {w : ℝ → ℝ} :
    IsRadialWeakAnnularEigenpair N p R Rbar k lam w ↔
      ∃ (hR : 0 < R) (hRbar : R < Rbar) (hp : 1 < p)
        (hw : ContDiffOn ℝ 1 w (Icc R Rbar)) (hwR : w R = 0) (hwRbar : w Rbar = 0),
        let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
        0 < k ∧ {r ∈ Ioo R Rbar | w r = 0}.Finite ∧
          {r ∈ Ioo R Rbar | w r = 0}.ncard = k - 1 ∧
          IsWeakAnnularPLaplaceEigenpair N R Rbar (ENNReal.ofReal p) lam
            (annularRadialW1p0 (p := ENNReal.ofReal p) N hR hRbar ENNReal.ofReal_ne_top
              hw hwR hwRbar : W1p volume (annularDomain N R Rbar) (ENNReal.ofReal p)) :=
  Iff.rfl

private lemma radialWeight_continuousOn (N : ℕ) (R Rbar : ℝ) :
    ContinuousOn (fun r : ℝ ↦ r ^ (N - 1)) (Icc R Rbar) :=
  (continuous_pow (N - 1)).continuousOn

private lemma radialWeight_pos {N : ℕ} {R Rbar : ℝ} (hR : 0 < R) :
    ∀ r ∈ Icc R Rbar, 0 < r ^ (N - 1) :=
  fun _ hr ↦ pow_pos (hR.trans_le hr.1) (N - 1)

/-- Automatic $C^1([R, \overline{R}])$ regularity of any solution to the $1$-dimensional radial
weighted half-linear ODE on $[R, \overline{R}]$ when $p > 1$ and $0 < R < \overline{R}$. -/
theorem contDiffOn_one_of_isHalfLinearWeightSolOn_radial {N : ℕ} {p lam R Rbar : ℝ} (hp : 1 < p)
    (hR : 0 < R) (hRbar : R < Rbar) {w : ℝ → ℝ}
    (hw : ODE.IsHalfLinearWeightSolOn p lam (fun r : ℝ ↦ r ^ (N - 1))
      (fun r : ℝ ↦ r ^ (N - 1)) (Icc R Rbar) w) :
    ContDiffOn ℝ 1 w (Icc R Rbar) := by
  refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hRbar)).mpr
    ⟨(ODE.isHalfLinearWeightSolOn_iff.mp hw).1, ?_⟩
  exact hw.continuousOn_derivWithin hp (radialWeight_continuousOn N R Rbar)
    fun r hr ↦ (radialWeight_pos hR r hr).ne'

/-- Equivalence between `IsRadialODEEigenpair` and `ODE.IsHalfLinearDirichletEigenpair` with radial
weights $r^{N-1}$ whenever $k \ge 1$. -/
theorem isRadialODEEigenpair_iff_isHalfLinearDirichletEigenpair {N : ℕ} {p R Rbar : ℝ} {k : ℕ}
    (hk : 0 < k) {lam : ℝ} {w : ℝ → ℝ} :
    IsRadialODEEigenpair N p R Rbar k lam w ↔
      ODE.IsHalfLinearDirichletEigenpair p (fun r : ℝ ↦ r ^ (N - 1))
        (fun r : ℝ ↦ r ^ (N - 1)) R Rbar k lam w := by
  rw [isRadialODEEigenpair_iff, isRadialODESolOn_iff,
    ODE.isHalfLinearDirichletEigenpair_iff, ODE.isHalfLinearDirichletSolOn_iff]
  exact ⟨fun ⟨_, ⟨hsol, hwR, hwRbar, hne⟩, hfin, hcard⟩ ↦
      ⟨⟨hsol, hwR, hwRbar⟩, hne, hfin, hcard⟩,
    fun ⟨⟨hsol, hwR, hwRbar⟩, hne, hfin, hcard⟩ ↦
      ⟨hk, ⟨hsol, hwR, hwRbar, hne⟩, hfin, hcard⟩⟩

/-- Bidirectional equivalence between radial weak $p$-Laplacian eigenpairs on
$\Omega_{R,\overline{R}}$ and $1$-dimensional radial ODE eigenpairs on $[R, \overline{R}]$ for
$N \ge 1$, $p > 1$, $0 < R < \overline{R}$, and $k \ge 1$. -/
theorem isRadialWeakAnnularEigenpair_iff_isRadialODEEigenpair {N : ℕ} (hN : 1 ≤ N)
    {p R Rbar : ℝ} (hp : 1 < p) (hR : 0 < R) (hRbar : R < Rbar) {k : ℕ} (hk : 0 < k)
    {lam : ℝ} {w : ℝ → ℝ} :
    IsRadialWeakAnnularEigenpair N p R Rbar k lam w ↔
      IsRadialODEEigenpair N p R Rbar k lam w := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have hp1 : 1 < ENNReal.ofReal p := (ENNReal.one_lt_ofReal).mpr hp
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_lt_one.trans hp).le
  constructor
  · rintro ⟨hR', hRbar', hp', hw, hwR, hwRbar, _, hfin, hcard, hweak⟩
    have hode : IsRadialODESolOn N (ENNReal.ofReal p).toReal R Rbar lam w :=
      (isWeakAnnularPLaplaceEigenpair_annularRadialW1p0_iff hN hR' hRbar' hp1
        ENNReal.ofReal_ne_top hw hwR hwRbar).mp hweak
    rw [hp_toReal] at hode
    rw [isRadialODEEigenpair_iff]
    exact ⟨hk, hode, hfin, hcard⟩
  · intro hrad
    rw [isRadialODEEigenpair_iff] at hrad
    obtain ⟨_, hode, hfin, hcard⟩ := hrad
    have hode_iff := isRadialODESolOn_iff.mp hode
    have hw := contDiffOn_one_of_isHalfLinearWeightSolOn_radial hp hR hRbar hode_iff.1
    have hode' : IsRadialODESolOn N (ENNReal.ofReal p).toReal R Rbar lam w := by rwa [hp_toReal]
    refine ⟨hR, hRbar, hp, hw, hode_iff.2.1, hode_iff.2.2.1, hk, hfin, hcard, ?_⟩
    exact (isWeakAnnularPLaplaceEigenpair_annularRadialW1p0_iff hN hR hRbar hp1
      ENNReal.ofReal_ne_top hw hode_iff.2.1 hode_iff.2.2.1).mpr hode'

/-- Bidirectional equivalence between `IsRadialWeakAnnularEigenpair` and
`ODE.IsHalfLinearDirichletEigenpair` with radial weights $r^{N-1}$ for $N \ge 1$, $p > 1$,
$0 < R < \overline{R}$, and $k \ge 1$. -/
theorem isRadialWeakAnnularEigenpair_iff_isHalfLinearDirichletEigenpair {N : ℕ} (hN : 1 ≤ N)
    {p R Rbar : ℝ} (hp : 1 < p) (hR : 0 < R) (hRbar : R < Rbar) {k : ℕ} (hk : 0 < k)
    {lam : ℝ} {w : ℝ → ℝ} :
    IsRadialWeakAnnularEigenpair N p R Rbar k lam w ↔
      ODE.IsHalfLinearDirichletEigenpair p (fun r : ℝ ↦ r ^ (N - 1))
        (fun r : ℝ ↦ r ^ (N - 1)) R Rbar k lam w :=
  (isRadialWeakAnnularEigenpair_iff_isRadialODEEigenpair hN hp hR hRbar hk).trans
    (isRadialODEEigenpair_iff_isHalfLinearDirichletEigenpair hk)

/-- Nonzero scalar multiplication preserves `IsRadialWeakAnnularEigenpair` for $N \ge 1$. -/
theorem IsRadialWeakAnnularEigenpair.const_mul {N : ℕ} (hN : 1 ≤ N) {p R Rbar : ℝ} {k : ℕ}
    {lam : ℝ} {w : ℝ → ℝ} (h : IsRadialWeakAnnularEigenpair N p R Rbar k lam w) {c : ℝ}
    (hc : c ≠ 0) : IsRadialWeakAnnularEigenpair N p R Rbar k lam (fun r ↦ c * w r) := by
  have h' := h
  obtain ⟨hR, hRbar, hp, _, _, _, hk, _, _, _⟩ := h'
  rw [isRadialWeakAnnularEigenpair_iff_isRadialODEEigenpair hN hp hR hRbar hk] at h ⊢
  exact h.const_mul hc

/-- The $k$-th radial weak $p$-Laplacian eigenvalue $\lambda_k^{\mathrm{rad}}(R, \overline{R})$ on
$\Omega_{R,\overline{R}}$, selected from `IsRadialWeakAnnularEigenpair` when a radial weak
eigenpair exists and equal to `0` otherwise. -/
def radialPDEEigenvalue (N : ℕ) (p R Rbar : ℝ) (k : ℕ) : ℝ := by
  classical
  exact if h : ∃ lam w, IsRadialWeakAnnularEigenpair N p R Rbar k lam w then
    Classical.choose h
  else 0

/-- Definitional unfolding of `radialPDEEigenvalue`. -/
theorem radialPDEEigenvalue_def (N : ℕ) (p R Rbar : ℝ) (k : ℕ) :
    radialPDEEigenvalue N p R Rbar k =
      @dite ℝ (∃ lam w, IsRadialWeakAnnularEigenpair N p R Rbar k lam w)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl

/-- Existence of a $k$-th radial weak $p$-Laplacian eigenfunction corresponding to
`radialPDEEigenvalue N p R Rbar k` for $N \ge 1$, $p > 1$, $0 < R < \overline{R}$, and $k \ge 1$. -/
theorem radialPDEEigenvalue_spec {N : ℕ} (hN : 1 ≤ N) {p R Rbar : ℝ} (hp : 1 < p) (hR : 0 < R)
    (hRbar : R < Rbar) {k : ℕ} (hk : 0 < k) :
    ∃ w : ℝ → ℝ,
      IsRadialWeakAnnularEigenpair N p R Rbar k (radialPDEEigenvalue N p R Rbar k) w := by
  classical
  obtain ⟨w₀, hw₀⟩ := ODE.halfLinearDirichletEig_spec hp hRbar hk
    (radialWeight_continuousOn N R Rbar) (radialWeight_continuousOn N R Rbar)
    (radialWeight_pos hR) (radialWeight_pos hR)
  have hex : ∃ lam w, IsRadialWeakAnnularEigenpair N p R Rbar k lam w :=
    ⟨_, w₀,
      (isRadialWeakAnnularEigenpair_iff_isHalfLinearDirichletEigenpair hN hp hR hRbar hk).mpr hw₀⟩
  have heq : radialPDEEigenvalue N p R Rbar k = Classical.choose hex := by
    dsimp only [radialPDEEigenvalue]; split_ifs; rfl
  exact heq ▸ Classical.choose_spec hex

/-- Uniqueness of the $k$-th radial weak $p$-Laplacian eigenvalue: any $\lambda$ admitting a
$k$-th radial weak eigenpair on $\Omega_{R,\overline{R}}$ ($N \ge 1$) equals
`radialPDEEigenvalue N p R Rbar k`. -/
theorem eq_radialPDEEigenvalue_of_isRadialWeakAnnularEigenpair {N : ℕ} (hN : 1 ≤ N)
    {p R Rbar : ℝ} {k : ℕ} {lam : ℝ} {w : ℝ → ℝ}
    (hpair : IsRadialWeakAnnularEigenpair N p R Rbar k lam w) :
    lam = radialPDEEigenvalue N p R Rbar k := by
  have hpair' := hpair
  obtain ⟨hR, hRbar, hp, _, _, _, hk, _, _, _⟩ := hpair'
  obtain ⟨w₀, hw₀⟩ := radialPDEEigenvalue_spec hN hp hR hRbar hk
  have h1 :=
    (isRadialWeakAnnularEigenpair_iff_isHalfLinearDirichletEigenpair hN hp hR hRbar hk).mp hpair
  have h2 :=
    (isRadialWeakAnnularEigenpair_iff_isHalfLinearDirichletEigenpair hN hp hR hRbar hk).mp hw₀
  exact (ODE.eq_halfLinearDirichletEig_of_isHalfLinearDirichletEigenpair hp hRbar hk
      (radialWeight_continuousOn N R Rbar) (radialWeight_continuousOn N R Rbar)
      (radialWeight_pos hR) (radialWeight_pos hR) h1).trans
    (ODE.eq_halfLinearDirichletEig_of_isHalfLinearDirichletEigenpair hp hRbar hk
      (radialWeight_continuousOn N R Rbar) (radialWeight_continuousOn N R Rbar)
      (radialWeight_pos hR) (radialWeight_pos hR) h2).symm

end RadialWeakEigenpairs

/-! ### Section 2: 1D Radial ODE Eigenvalues and PDE Identification -/

section RadialODEEigenvalues

/-- The $k$-th eigenvalue of the $1$-dimensional radial half-linear Dirichlet boundary value
problem $(r^{N-1}|u'(r)|^{p-2}u'(r))' + \lambda r^{N-1}|u(r)|^{p-2}u(r) = 0$ on $[R, \overline{R}]$
with $u(R) = u(\overline{R}) = 0$. -/
def radialODEEigenvalue (N : ℕ) (p R Rbar : ℝ) (k : ℕ) : ℝ :=
  ODE.halfLinearDirichletEig p (fun r : ℝ ↦ r ^ (N - 1)) (fun r : ℝ ↦ r ^ (N - 1)) R Rbar k

/-- Definitional unfolding of `radialODEEigenvalue`. -/
theorem radialODEEigenvalue_def (N : ℕ) (p R Rbar : ℝ) (k : ℕ) :
    radialODEEigenvalue N p R Rbar k =
      ODE.halfLinearDirichletEig p (fun r : ℝ ↦ r ^ (N - 1))
        (fun r : ℝ ↦ r ^ (N - 1)) R Rbar k := by
  rw [radialODEEigenvalue]

/-- Existence of a $k$-th radial ODE eigenfunction for `radialODEEigenvalue N p R Rbar k` when
$p > 1$, $0 < R < \overline{R}$, and $k \ge 1$. -/
theorem radialODEEigenvalue_spec {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hR : 0 < R)
    (hRbar : R < Rbar) {k : ℕ} (hk : 0 < k) :
    ∃ w : ℝ → ℝ, ODE.IsHalfLinearDirichletEigenpair p (fun r : ℝ ↦ r ^ (N - 1))
      (fun r : ℝ ↦ r ^ (N - 1)) R Rbar k (radialODEEigenvalue N p R Rbar k) w := by
  rw [radialODEEigenvalue_def]
  exact ODE.halfLinearDirichletEig_spec hp hRbar hk
    (radialWeight_continuousOn N R Rbar) (radialWeight_continuousOn N R Rbar)
    (radialWeight_pos hR) (radialWeight_pos hR)

/-- Uniqueness of `radialODEEigenvalue N p R Rbar k` among eigenvalues admitting a $k$-th nodal
radial ODE eigenfunction on $[R, \overline{R}]$. -/
theorem eq_radialODEEigenvalue_of_isHalfLinearDirichletEigenpair {N : ℕ} {p R Rbar : ℝ}
    (hp : 1 < p) (hR : 0 < R) (hRbar : R < Rbar) {k : ℕ} (hk : 0 < k) {lam : ℝ} {w : ℝ → ℝ}
    (heig : ODE.IsHalfLinearDirichletEigenpair p (fun r : ℝ ↦ r ^ (N - 1))
      (fun r : ℝ ↦ r ^ (N - 1)) R Rbar k lam w) :
    lam = radialODEEigenvalue N p R Rbar k := by
  rw [radialODEEigenvalue_def]
  exact ODE.eq_halfLinearDirichletEig_of_isHalfLinearDirichletEigenpair hp hRbar hk
    (radialWeight_continuousOn N R Rbar) (radialWeight_continuousOn N R Rbar)
    (radialWeight_pos hR) (radialWeight_pos hR) heig

/-- Exact identification of the $k$-th $1$-dimensional radial ODE eigenvalue with the $k$-th radial
weak $p$-Laplacian PDE eigenvalue on $\Omega_{R,\overline{R}}$ for $N \ge 1$, $p > 1$,
$0 < R < \overline{R}$, and $k \ge 1$. -/
theorem radialODEEigenvalue_eq_radialPDEEigenvalue {N : ℕ} (hN : 1 ≤ N) {p R Rbar : ℝ}
    (hp : 1 < p) (hR : 0 < R) (hRbar : R < Rbar) {k : ℕ} (hk : 0 < k) :
    radialODEEigenvalue N p R Rbar k = radialPDEEigenvalue N p R Rbar k := by
  obtain ⟨w, hw⟩ := radialPDEEigenvalue_spec hN hp hR hRbar hk
  have heig :=
    (isRadialWeakAnnularEigenpair_iff_isHalfLinearDirichletEigenpair hN hp hR hRbar hk).mp hw
  exact (eq_radialODEEigenvalue_of_isHalfLinearDirichletEigenpair hp hR hRbar hk heig).symm

/-- Positivity of `radialPDEEigenvalue N p R Rbar k` for $N \ge 1$, $p > 1$,
$0 < R < \overline{R}$, and $k \ge 1$. -/
theorem radialPDEEigenvalue_pos {N : ℕ} (hN : 1 ≤ N) {p R Rbar : ℝ} (hp : 1 < p) (hR : 0 < R)
    (hRbar : R < Rbar) {k : ℕ} (hk : 0 < k) :
    0 < radialPDEEigenvalue N p R Rbar k := by
  rw [← radialODEEigenvalue_eq_radialPDEEigenvalue hN hp hR hRbar hk, radialODEEigenvalue_def]
  exact ODE.halfLinearDirichletEig_pos hp hRbar hk
    (radialWeight_continuousOn N R Rbar) (radialWeight_continuousOn N R Rbar)
    (radialWeight_pos hR) (radialWeight_pos hR)

/-- Strict monotonicity of `radialPDEEigenvalue N p R Rbar` in the nodal index $k \ge 1$ for
$N \ge 1$, $p > 1$, and $0 < R < \overline{R}$. -/
theorem strictMono_radialPDEEigenvalue {N : ℕ} (hN : 1 ≤ N) {p R Rbar : ℝ} (hp : 1 < p)
    (hR : 0 < R) (hRbar : R < Rbar) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk : k₁ < k₂) :
    radialPDEEigenvalue N p R Rbar k₁ < radialPDEEigenvalue N p R Rbar k₂ := by
  rw [← radialODEEigenvalue_eq_radialPDEEigenvalue hN hp hR hRbar hk₁,
    ← radialODEEigenvalue_eq_radialPDEEigenvalue hN hp hR hRbar (hk₁.trans hk),
    radialODEEigenvalue_def, radialODEEigenvalue_def]
  exact ODE.strictMono_halfLinearDirichletEig hp hRbar hk₁ hk
    (radialWeight_continuousOn N R Rbar) (radialWeight_continuousOn N R Rbar)
    (radialWeight_pos hR) (radialWeight_pos hR)

/-- Unbounded growth $\lim_{k \to \infty} \lambda_k^{\mathrm{rad}}(R, \overline{R}) = +\infty$ for
$N \ge 1$, $p > 1$, and $0 < R < \overline{R}$. -/
theorem tendsto_radialPDEEigenvalue_atTop {N : ℕ} (hN : 1 ≤ N) {p R Rbar : ℝ} (hp : 1 < p)
    (hR : 0 < R) (hRbar : R < Rbar) :
    Tendsto (fun k : ℕ ↦ radialPDEEigenvalue N p R Rbar k) atTop atTop := by
  refine (ODE.tendsto_halfLinearDirichletEig_atTop hp hRbar
    (radialWeight_continuousOn N R Rbar) (radialWeight_continuousOn N R Rbar)
    (radialWeight_pos hR) (radialWeight_pos hR)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [← radialODEEigenvalue_def]
  exact radialODEEigenvalue_eq_radialPDEEigenvalue hN hp hR hRbar hk

/-- Unindexed spectral exhaustion for the $1$-dimensional radial half-linear Dirichlet ODE on
$[R, \overline{R}]$: for $p > 1$ and $0 < R < \overline{R}$, the set of parameters $\lambda$
admitting a solution to `IsRadialODESolOn N p R Rbar lam w` coincides with
`{radialODEEigenvalue N p R Rbar k | k ≥ 1}`. -/
theorem setOf_exists_isRadialODESolOn_eq {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hR : 0 < R)
    (hRbar : R < Rbar) :
    {lam : ℝ | ∃ w, IsRadialODESolOn N p R Rbar lam w} =
      radialODEEigenvalue N p R Rbar '' Ici 1 := by
  have heq : ∀ lam w, IsRadialODESolOn N p R Rbar lam w ↔
      ODE.IsHalfLinearDirichletSolOn p lam (fun r : ℝ ↦ r ^ (N - 1))
        (fun r : ℝ ↦ r ^ (N - 1)) R Rbar w ∧ ∃ r ∈ Icc R Rbar, w r ≠ 0 := fun lam w ↦ by
    rw [isRadialODESolOn_iff, ODE.isHalfLinearDirichletSolOn_iff]
    tauto
  simp only [heq]
  exact ODE.setOf_exists_isHalfLinearDirichletSolOn_eq hp hRbar
    (radialWeight_continuousOn N R Rbar) (radialWeight_continuousOn N R Rbar)
    (radialWeight_pos hR) (radialWeight_pos hR)

/-- Unindexed spectral exhaustion for radial weak $p$-Laplacian eigenfunctions on
$\Omega_{R,\overline{R}}$: for $N \ge 1$, $p > 1$, and $0 < R < \overline{R}$, the set of
eigenvalues $\lambda$ admitting a $C^1([R, \overline{R}])$ Dirichlet radial weak eigenpair
coincides with `{radialPDEEigenvalue N p R Rbar k | k ≥ 1}`. -/
theorem setOf_exists_weakAnnularRadial_eq {N : ℕ} (hN : 1 ≤ N) {p R Rbar : ℝ} (hp : 1 < p)
    (hR : 0 < R) (hRbar : R < Rbar) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
    {lam : ℝ | ∃ (w : ℝ → ℝ) (hw : ContDiffOn ℝ 1 w (Icc R Rbar))
      (hwR : w R = 0) (hwRbar : w Rbar = 0),
      IsWeakAnnularPLaplaceEigenpair N R Rbar (ENNReal.ofReal p) lam
        (annularRadialW1p0 (p := ENNReal.ofReal p) N hR hRbar ENNReal.ofReal_ne_top
          hw hwR hwRbar : W1p volume (annularDomain N R Rbar) (ENNReal.ofReal p))} =
      radialPDEEigenvalue N p R Rbar '' Ici 1 := by
  intro _
  have hp1 : 1 < ENNReal.ofReal p := ENNReal.one_lt_ofReal.mpr hp
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_lt_one.trans hp).le
  have hset :
      {lam : ℝ | ∃ (w : ℝ → ℝ) (hw : ContDiffOn ℝ 1 w (Icc R Rbar))
        (hwR : w R = 0) (hwRbar : w Rbar = 0),
        IsWeakAnnularPLaplaceEigenpair N R Rbar (ENNReal.ofReal p) lam
          (annularRadialW1p0 (p := ENNReal.ofReal p) N hR hRbar ENNReal.ofReal_ne_top
            hw hwR hwRbar : W1p volume (annularDomain N R Rbar) (ENNReal.ofReal p))} =
        {lam : ℝ | ∃ w, IsRadialODESolOn N p R Rbar lam w} := by
    ext lam
    constructor
    · rintro ⟨w, hw, hwR, hwRbar, hweak⟩
      have hode := (isWeakAnnularPLaplaceEigenpair_annularRadialW1p0_iff hN hR hRbar hp1
        ENNReal.ofReal_ne_top hw hwR hwRbar).mp hweak
      rw [hp_toReal] at hode
      exact ⟨w, hode⟩
    · rintro ⟨w, hode⟩
      have hode_iff := isRadialODESolOn_iff.mp hode
      have hw := contDiffOn_one_of_isHalfLinearWeightSolOn_radial hp hR hRbar hode_iff.1
      have hode' : IsRadialODESolOn N (ENNReal.ofReal p).toReal R Rbar lam w := by rwa [hp_toReal]
      exact ⟨w, hw, hode_iff.2.1, hode_iff.2.2.1,
        (isWeakAnnularPLaplaceEigenpair_annularRadialW1p0_iff hN hR hRbar hp1
          ENNReal.ofReal_ne_top hw hode_iff.2.1 hode_iff.2.2.1).mpr hode'⟩
  rw [hset, setOf_exists_isRadialODESolOn_eq hp hR hRbar]
  exact image_congr fun k hk ↦ radialODEEigenvalue_eq_radialPDEEigenvalue hN hp hR hRbar hk

/-- Non-tautological nodal characterization for radial weak $p$-Laplacian eigenfunctions: for
$N \ge 1$, $p > 1$, $0 < R < \overline{R}$, and $k \ge 1$, every $C^1([R, \overline{R}])$ radial
profile whose lift is a weak annular $p$-Laplacian eigenfunction at
`radialPDEEigenvalue N p R Rbar k` has finitely many interior zeros in $(R, \overline{R})$, with
exact count $k - 1$. -/
theorem ncard_zeros_of_radialPDEEigenvalue_sol {N : ℕ} (hN : 1 ≤ N) {p R Rbar : ℝ}
    (hp : 1 < p) (hR : 0 < R) (hRbar : R < Rbar) {k : ℕ} (hk : 0 < k) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Icc R Rbar)) (hwR : w R = 0) (hwRbar : w Rbar = 0)
    (hweak :
      let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
      IsWeakAnnularPLaplaceEigenpair N R Rbar (ENNReal.ofReal p)
        (radialPDEEigenvalue N p R Rbar k)
        (annularRadialW1p0 (p := ENNReal.ofReal p) N hR hRbar ENNReal.ofReal_ne_top
          hw hwR hwRbar : W1p volume (annularDomain N R Rbar) (ENNReal.ofReal p))) :
    {r ∈ Ioo R Rbar | w r = 0}.Finite ∧ {r ∈ Ioo R Rbar | w r = 0}.ncard = k - 1 := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have hp1 : 1 < ENNReal.ofReal p := ENNReal.one_lt_ofReal.mpr hp
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_lt_one.trans hp).le
  have hode := (isWeakAnnularPLaplaceEigenpair_annularRadialW1p0_iff hN hR hRbar hp1
    ENNReal.ofReal_ne_top hw hwR hwRbar).mp hweak
  rw [hp_toReal, ← radialODEEigenvalue_eq_radialPDEEigenvalue hN hp hR hRbar hk,
    radialODEEigenvalue_def, isRadialODESolOn_iff] at hode
  exact ODE.ncard_zeros_of_isHalfLinearDirichletSolOn_eig hp hRbar hk
    (radialWeight_continuousOn N R Rbar) (radialWeight_continuousOn N R Rbar)
    (radialWeight_pos hR) (radialWeight_pos hR)
    (ODE.isHalfLinearDirichletSolOn_iff.mpr ⟨hode.1, hode.2.1, hode.2.2.1⟩) hode.2.2.2

end RadialODEEigenvalues

/-! ### Section 3: Transformed Unit-Interval Eigenvalues and Spectral Identifications -/

section UnitIntervalSpectrum

private lemma one_le_dim_of_one_lt_le {N : ℕ} {p : ℝ} (hp : 1 < p) (hpN : p ≤ (N : ℝ)) :
    1 ≤ N := by
  have hlt : (1 : ℝ) < (N : ℝ) := hp.trans_le hpN
  exact Nat.one_le_of_lt (Nat.one_lt_cast.mp hlt)

private lemma radialToUnit_radialToUnitInv_mem_Ioo {N : ℕ} {p R Rbar t : ℝ} (hp : 1 < p)
    (hpN : p ≤ (N : ℝ)) (hR : 0 < R) (hRbar : R < Rbar) (ht : t ∈ Ioo 0 1) :
    radialToUnitInv N p R Rbar t ∈ Ioo R Rbar ∧
      radialToUnit N p R Rbar (radialToUnitInv N p R Rbar t) = t := by
  rcases eq_or_lt_of_le hpN with rfl | hlt
  · rw [radialToUnitInv_of_eq rfl, radialToUnit_of_eq rfl]
    obtain ⟨r, hr, htr⟩ := (bijOn_critT_Ioo hR hRbar).2.2 ht
    have hcr : critR R Rbar t = r := by
      rw [← htr, critR_critT hR hRbar (hR.trans hr.1)]
    exact ⟨hcr ▸ hr, critT_critR hR hRbar⟩
  · rw [radialToUnitInv_of_lt hlt, radialToUnit_of_lt hlt]
    obtain ⟨r, hr, htr⟩ := (bijOn_subcritT_Ioo hp hlt hR hRbar).2.2 ht
    have hsr : subcritR N p R Rbar t = r := by
      rw [← htr, subcritR_subcritT hp hlt hR hRbar (hR.trans hr.1)]
    exact ⟨hsr ▸ hr, by rw [hsr, htr]⟩

/-- Forward eigenpair transport from the radial Dirichlet ODE on $[R, \overline{R}]$ to the
weighted unit-interval Dirichlet ODE on $[0, 1]$ for $1 < p \le N$ and $0 < R < \overline{R}$. -/
theorem isHalfLinearDirichletEigenpair_annularWeight_of_radial {N : ℕ} {p R Rbar : ℝ}
    (hp : 1 < p) (hpN : p ≤ (N : ℝ)) (hR : 0 < R) (hRbar : R < Rbar) {k : ℕ} {lam : ℝ}
    {u : ℝ → ℝ}
    (hu : ODE.IsHalfLinearDirichletEigenpair p (fun r : ℝ ↦ r ^ (N - 1))
      (fun r : ℝ ↦ r ^ (N - 1)) R Rbar k lam u) :
    ODE.IsHalfLinearDirichletEigenpair p (fun _ : ℝ ↦ 1) (annularWeight N p R Rbar) 0 1 k lam
      (fun t ↦ u (radialToUnitInv N p R Rbar t)) := by
  rw [ODE.isHalfLinearDirichletEigenpair_iff, ODE.isHalfLinearDirichletSolOn_iff] at hu ⊢
  obtain ⟨⟨hsol, huR, huRbar⟩, hne, hfin, hcard⟩ := hu
  obtain ⟨hv_sol, hv0, hv1, hv_ne, hv_card⟩ :=
    radial_to_unit_dirichlet hp hpN hR hRbar k hsol huR huRbar hne hcard
  have hv_fin : {t ∈ Ioo 0 1 | u (radialToUnitInv N p R Rbar t) = 0}.Finite := by
    refine (hfin.image (radialToUnit N p R Rbar)).subset fun t ⟨ht_ioo, hvt⟩ ↦ ?_
    obtain ⟨hr_ioo, hinv⟩ := radialToUnit_radialToUnitInv_mem_Ioo hp hpN hR hRbar ht_ioo
    exact ⟨radialToUnitInv N p R Rbar t, ⟨hr_ioo, hvt⟩, hinv⟩
  exact ⟨⟨hv_sol, hv0, hv1⟩, hv_ne, hv_fin, hv_card⟩

/-- Backward eigenpair transport from the weighted unit-interval Dirichlet ODE on $[0, 1]$ to the
radial Dirichlet ODE on $[R, \overline{R}]$ for $1 < p \le N$ and $0 < R < \overline{R}$. -/
theorem isHalfLinearDirichletEigenpair_radial_of_annularWeight {N : ℕ} {p R Rbar : ℝ}
    (hp : 1 < p) (hpN : p ≤ (N : ℝ)) (hR : 0 < R) (hRbar : R < Rbar) {k : ℕ} {lam : ℝ}
    {v : ℝ → ℝ}
    (hv : ODE.IsHalfLinearDirichletEigenpair p (fun _ : ℝ ↦ 1) (annularWeight N p R Rbar)
      0 1 k lam v) :
    ODE.IsHalfLinearDirichletEigenpair p (fun r : ℝ ↦ r ^ (N - 1))
      (fun r : ℝ ↦ r ^ (N - 1)) R Rbar k lam (fun r ↦ v (radialToUnit N p R Rbar r)) := by
  rw [ODE.isHalfLinearDirichletEigenpair_iff, ODE.isHalfLinearDirichletSolOn_iff] at hv ⊢
  obtain ⟨⟨hsol, hv0, hv1⟩, hne, hfin, hcard⟩ := hv
  obtain ⟨hu_sol, huR, huRbar, hu_ne, hu_card⟩ :=
    unit_to_radial_dirichlet hp hpN hR hRbar k hsol hv0 hv1 hne hcard
  have hu_fin : {r ∈ Ioo R Rbar | v (radialToUnit N p R Rbar r) = 0}.Finite := by
    refine (hfin.image (radialToUnitInv N p R Rbar)).subset fun r ⟨hr_ioo, hur⟩ ↦ ?_
    rcases eq_or_lt_of_le hpN with rfl | hlt
    · rw [radialToUnit_of_eq rfl] at hur
      exact ⟨critT R Rbar r, ⟨(bijOn_critT_Ioo hR hRbar).1 hr_ioo, hur⟩, by
        rw [radialToUnitInv_of_eq rfl, critR_critT hR hRbar (hR.trans hr_ioo.1)]⟩
    · rw [radialToUnit_of_lt hlt] at hur
      exact ⟨subcritT N p R Rbar r, ⟨(bijOn_subcritT_Ioo hp hlt hR hRbar).1 hr_ioo, hur⟩, by
        rw [radialToUnitInv_of_lt hlt, subcritR_subcritT hp hlt hR hRbar (hR.trans hr_ioo.1)]⟩
  exact ⟨⟨hu_sol, huR, huRbar⟩, hu_ne, hu_fin, hu_card⟩

/-- Bidirectional equivalence between $k$-th radial Dirichlet eigenpairs on $[R, \overline{R}]$
and $k$-th weighted unit-interval Dirichlet eigenpairs on $[0, 1]$ under composition with
`radialToUnitInv` ($1 < p \le N$, $0 < R < \overline{R}$). -/
theorem isHalfLinearDirichletEigenpair_radial_iff_annularWeight {N : ℕ} {p R Rbar : ℝ}
    (hp : 1 < p) (hpN : p ≤ (N : ℝ)) (hR : 0 < R) (hRbar : R < Rbar) {k : ℕ} {lam : ℝ}
    {u : ℝ → ℝ} :
    ODE.IsHalfLinearDirichletEigenpair p (fun r : ℝ ↦ r ^ (N - 1))
        (fun r : ℝ ↦ r ^ (N - 1)) R Rbar k lam u ↔
      ODE.IsHalfLinearDirichletEigenpair p (fun _ : ℝ ↦ 1) (annularWeight N p R Rbar) 0 1 k lam
        (fun t ↦ u (radialToUnitInv N p R Rbar t)) := by
  refine ⟨isHalfLinearDirichletEigenpair_annularWeight_of_radial hp hpN hR hRbar, fun hv ↦ ?_⟩
  have hv_iff := (ODE.isHalfLinearDirichletEigenpair_iff.mp hv)
  have hv_sol := ODE.isHalfLinearDirichletSolOn_iff.mp hv_iff.1
  have hu_all := (radial_unit_dirichlet_iff hp hpN hR hRbar k).mpr
    ⟨hv_sol.1, hv_sol.2.1, hv_sol.2.2, hv_iff.2.1, hv_iff.2.2.2⟩
  have hu_back := isHalfLinearDirichletEigenpair_radial_of_annularWeight hp hpN hR hRbar hv
  have hfin_eq : {r ∈ Ioo R Rbar |
      u (radialToUnitInv N p R Rbar (radialToUnit N p R Rbar r)) = 0} =
      {r ∈ Ioo R Rbar | u r = 0} := by
    ext r
    refine and_congr_right fun hr ↦ ?_
    rcases eq_or_lt_of_le hpN with rfl | hlt
    · rw [radialToUnit_of_eq rfl, radialToUnitInv_of_eq rfl,
        critR_critT hR hRbar (hR.trans hr.1)]
    · rw [radialToUnit_of_lt hlt, radialToUnitInv_of_lt hlt,
        subcritR_subcritT hp hlt hR hRbar (hR.trans hr.1)]
  have hu_fin : {r ∈ Ioo R Rbar | u r = 0}.Finite := by
    rw [← hfin_eq]
    exact (ODE.isHalfLinearDirichletEigenpair_iff.mp hu_back).2.2.1
  rw [ODE.isHalfLinearDirichletEigenpair_iff, ODE.isHalfLinearDirichletSolOn_iff]
  exact ⟨⟨hu_all.1, hu_all.2.1, hu_all.2.2.1⟩, hu_all.2.2.2.1, hu_fin, hu_all.2.2.2.2⟩

/-- The $k$-th Dirichlet eigenvalue $\lambda_k(R, \overline{R})$ of the transformed unit-interval
half-linear boundary value problem $(|v'(t)|^{p-2}v'(t))' + \lambda q_{R,\overline{R}}(t)
|v(t)|^{p-2}v(t) = 0$ on $(0, 1)$ with $v(0) = v(1) = 0$. -/
def annularEigenvalue (N : ℕ) (p R Rbar : ℝ) (k : ℕ) : ℝ :=
  ODE.halfLinearDirichletEig p (fun _ : ℝ ↦ 1) (annularWeight N p R Rbar) 0 1 k

/-- Definitional unfolding of `annularEigenvalue`. -/
theorem annularEigenvalue_def (N : ℕ) (p R Rbar : ℝ) (k : ℕ) :
    annularEigenvalue N p R Rbar k =
      ODE.halfLinearDirichletEig p (fun _ : ℝ ↦ 1) (annularWeight N p R Rbar) 0 1 k := by
  rw [annularEigenvalue]

/-- Existence of an eigenfunction $\varphi_k$ on $[0, 1]$ with $k - 1$ zeros in $(0, 1)$
corresponding to `annularEigenvalue N p R Rbar k` for $1 < p \le N$, $0 < R < \overline{R}$, and
$k \ge 1$. -/
theorem annularEigenvalue_spec {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p ≤ (N : ℝ))
    (hR : 0 < R) (hRbar : R < Rbar) {k : ℕ} (hk : 0 < k) :
    ∃ φ : ℝ → ℝ, ODE.IsHalfLinearDirichletEigenpair p (fun _ : ℝ ↦ 1) (annularWeight N p R Rbar)
      0 1 k (annularEigenvalue N p R Rbar k) φ := by
  rw [annularEigenvalue_def]
  exact ODE.halfLinearDirichletEig_spec hp zero_lt_one hk continuousOn_const
    (continuousOn_annularWeight hp hpN hR hRbar) (fun _ _ ↦ zero_lt_one)
    (fun t ht ↦ annularWeight_pos hp hpN hR hRbar ht)

/-- Uniqueness of `annularEigenvalue N p R Rbar k` among eigenvalues admitting a $k$-th nodal
eigenfunction of the transformed problem on $[0, 1]$. -/
theorem eq_annularEigenvalue_of_isHalfLinearDirichletEigenpair {N : ℕ} {p R Rbar : ℝ}
    (hp : 1 < p) (hpN : p ≤ (N : ℝ)) (hR : 0 < R) (hRbar : R < Rbar) {k : ℕ} (hk : 0 < k)
    {lam : ℝ} {φ : ℝ → ℝ}
    (heig : ODE.IsHalfLinearDirichletEigenpair p (fun _ : ℝ ↦ 1) (annularWeight N p R Rbar)
      0 1 k lam φ) : lam = annularEigenvalue N p R Rbar k := by
  rw [annularEigenvalue_def]
  exact ODE.eq_halfLinearDirichletEig_of_isHalfLinearDirichletEigenpair hp zero_lt_one hk
    continuousOn_const (continuousOn_annularWeight hp hpN hR hRbar) (fun _ _ ↦ zero_lt_one)
    (fun t ht ↦ annularWeight_pos hp hpN hR hRbar ht) heig

/-- Change-of-variables spectral identity identifying `annularEigenvalue N p R Rbar k` with
`radialODEEigenvalue N p R Rbar k` for $1 < p \le N$, $0 < R < \overline{R}$, and $k \ge 1$. -/
theorem annularEigenvalue_eq_radialODEEigenvalue {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p)
    (hpN : p ≤ (N : ℝ)) (hR : 0 < R) (hRbar : R < Rbar) {k : ℕ} (hk : 0 < k) :
    annularEigenvalue N p R Rbar k = radialODEEigenvalue N p R Rbar k := by
  obtain ⟨u, hu⟩ := radialODEEigenvalue_spec (N := N) hp hR hRbar hk
  exact (eq_annularEigenvalue_of_isHalfLinearDirichletEigenpair hp hpN hR hRbar hk
    (isHalfLinearDirichletEigenpair_annularWeight_of_radial hp hpN hR hRbar hu)).symm

/-- Change-of-variables spectral identity identifying `annularEigenvalue N p R Rbar k` with
`radialPDEEigenvalue N p R Rbar k` for $1 < p \le N$, $0 < R < \overline{R}$, and $k \ge 1$. -/
theorem annularEigenvalue_eq_radialPDEEigenvalue {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p)
    (hpN : p ≤ (N : ℝ)) (hR : 0 < R) (hRbar : R < Rbar) {k : ℕ} (hk : 0 < k) :
    annularEigenvalue N p R Rbar k = radialPDEEigenvalue N p R Rbar k :=
  (annularEigenvalue_eq_radialODEEigenvalue hp hpN hR hRbar hk).trans
    (radialODEEigenvalue_eq_radialPDEEigenvalue (one_le_dim_of_one_lt_le hp hpN) hp hR hRbar hk)

/-- Strict positivity $0 < \lambda_k(R, \overline{R})$ of the transformed unit-interval Dirichlet
eigenvalues for $1 < p \le N$, $0 < R < \overline{R}$, and $k \ge 1$. -/
theorem annularEigenvalue_pos {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p ≤ (N : ℝ))
    (hR : 0 < R) (hRbar : R < Rbar) {k : ℕ} (hk : 0 < k) :
    0 < annularEigenvalue N p R Rbar k := by
  rw [annularEigenvalue_def]
  exact ODE.halfLinearDirichletEig_pos hp zero_lt_one hk continuousOn_const
    (continuousOn_annularWeight hp hpN hR hRbar) (fun _ _ ↦ zero_lt_one)
    (fun t ht ↦ annularWeight_pos hp hpN hR hRbar ht)

/-- Strict monotonicity $0 < \lambda_1 < \lambda_2 < \cdots < \lambda_k < \lambda_{k+1} < \cdots$
of `annularEigenvalue N p R Rbar` in $k \ge 1$ for $1 < p \le N$ and $0 < R < \overline{R}$. -/
theorem strictMono_annularEigenvalue {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p ≤ (N : ℝ))
    (hR : 0 < R) (hRbar : R < Rbar) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk : k₁ < k₂) :
    annularEigenvalue N p R Rbar k₁ < annularEigenvalue N p R Rbar k₂ := by
  rw [annularEigenvalue_def, annularEigenvalue_def]
  exact ODE.strictMono_halfLinearDirichletEig hp zero_lt_one hk₁ hk continuousOn_const
    (continuousOn_annularWeight hp hpN hR hRbar) (fun _ _ ↦ zero_lt_one)
    (fun t ht ↦ annularWeight_pos hp hpN hR hRbar ht)

/-- Unbounded growth $\lim_{k \to \infty} \lambda_k(R, \overline{R}) = +\infty$ of
`annularEigenvalue N p R Rbar` for $1 < p \le N$ and $0 < R < \overline{R}$. -/
theorem tendsto_annularEigenvalue_atTop {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p ≤ (N : ℝ))
    (hR : 0 < R) (hRbar : R < Rbar) :
    Tendsto (fun k : ℕ ↦ annularEigenvalue N p R Rbar k) atTop atTop := by
  simp only [annularEigenvalue_def]
  exact ODE.tendsto_halfLinearDirichletEig_atTop hp zero_lt_one continuousOn_const
    (continuousOn_annularWeight hp hpN hR hRbar) (fun _ _ ↦ zero_lt_one)
    (fun t ht ↦ annularWeight_pos hp hpN hR hRbar ht)

/-- Unindexed spectral exhaustion for the transformed unit-interval Dirichlet problem Eq. (1.4):
for $1 < p \le N$ and $0 < R < \overline{R}$, the set of parameters $\lambda$ admitting a
nontrivial Dirichlet solution on $[0, 1]$ coincides with
`{annularEigenvalue N p R Rbar k | k ≥ 1}`. -/
theorem setOf_exists_unitAnnularDirichlet_eq {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p)
    (hpN : p ≤ (N : ℝ)) (hR : 0 < R) (hRbar : R < Rbar) :
    {lam : ℝ | ∃ v,
      ODE.IsHalfLinearDirichletSolOn p lam (fun _ : ℝ ↦ 1) (annularWeight N p R Rbar) 0 1 v ∧
        ∃ t ∈ Icc 0 1, v t ≠ 0} =
      annularEigenvalue N p R Rbar '' Ici 1 :=
  ODE.setOf_exists_isHalfLinearDirichletSolOn_eq hp zero_lt_one continuousOn_const
    (continuousOn_annularWeight hp hpN hR hRbar) (fun _ _ ↦ zero_lt_one)
    (fun _ ht ↦ annularWeight_pos hp hpN hR hRbar ht)

/-- Non-tautological nodal characterization for the transformed unit-interval Dirichlet problem
Eq. (1.4): for $1 < p \le N$, $0 < R < \overline{R}$, and $k \ge 1$, every nontrivial Dirichlet
solution on $[0, 1]$ at `annularEigenvalue N p R Rbar k` has finitely many interior zeros in
$(0, 1)$, with exact count $k - 1$. -/
theorem ncard_zeros_of_annularEigenvalue_sol {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p)
    (hpN : p ≤ (N : ℝ)) (hR : 0 < R) (hRbar : R < Rbar) {k : ℕ} (hk : 0 < k) {v : ℝ → ℝ}
    (hv : ODE.IsHalfLinearDirichletSolOn p (annularEigenvalue N p R Rbar k)
      (fun _ : ℝ ↦ 1) (annularWeight N p R Rbar) 0 1 v)
    (hne : ∃ t ∈ Icc 0 1, v t ≠ 0) :
    {t ∈ Ioo 0 1 | v t = 0}.Finite ∧ {t ∈ Ioo 0 1 | v t = 0}.ncard = k - 1 := by
  rw [annularEigenvalue_def] at hv
  exact ODE.ncard_zeros_of_isHalfLinearDirichletSolOn_eig hp zero_lt_one hk continuousOn_const
    (continuousOn_annularWeight hp hpN hR hRbar) (fun _ _ ↦ zero_lt_one)
    (fun _ ht ↦ annularWeight_pos hp hpN hR hRbar ht) hv hne

end UnitIntervalSpectrum

/-! ### Section 4: Truncated Integral Means and Zhang's Inequality -/

section ZhangInequality

/-- Equality of `qBarMinus N p R Rbar` and `ODE.zhangMeanNeg (annularWeight N p R Rbar) 0 1`. -/
theorem qBarMinus_eq_zhangMeanNeg (N : ℕ) (p R Rbar : ℝ) :
    qBarMinus N p R Rbar = ODE.zhangMeanNeg (annularWeight N p R Rbar) 0 1 := by
  rw [qBarMinus_def, ODE.zhangMeanNeg_def]

/-- Equality of `qBarPlus N p R Rbar` and `ODE.zhangMeanPos (annularWeight N p R Rbar) 0 1`. -/
theorem qBarPlus_eq_zhangMeanPos (N : ℕ) (p R Rbar : ℝ) :
    qBarPlus N p R Rbar = ODE.zhangMeanPos (annularWeight N p R Rbar) 0 1 := by
  rw [qBarPlus_def, ODE.zhangMeanPos_def]

/-- Strict positivity of `qBarMinus N p R Rbar` for $1 < p \le N$ and $0 < R < \overline{R}$. -/
theorem qBarMinus_pos {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p ≤ (N : ℝ))
    (hR : 0 < R) (hRbar : R < Rbar) : 0 < qBarMinus N p R Rbar := by
  rw [qBarMinus_eq_zhangMeanNeg]
  exact ODE.zhangMeanNeg_pos zero_lt_one (continuousOn_annularWeight hp hpN hR hRbar)
    fun t ht ↦ annularWeight_pos hp hpN hR hRbar ht

/-- Strict positivity of `qBarPlus N p R Rbar` for $1 < p \le N$ and $0 < R < \overline{R}$. -/
theorem qBarPlus_pos {N : ℕ} {p R Rbar : ℝ} (hp : 1 < p) (hpN : p ≤ (N : ℝ))
    (hR : 0 < R) (hRbar : R < Rbar) : 0 < qBarPlus N p R Rbar := by
  rw [qBarPlus_eq_zhangMeanPos]
  exact ODE.zhangMeanPos_pos zero_lt_one (continuousOn_annularWeight hp hpN hR hRbar)

private lemma min_one_eq_sub_abs (x : ℝ) : min 1 x = (1 + x - |1 - x|) / 2 := by
  rcases le_total 1 x with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private lemma max_one_eq_add_abs (x : ℝ) : max 1 x = (1 + x + |1 - x|) / 2 := by
  rcases le_total 1 x with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Explicit absolute-value integral formula for $\bar{q}_-(R, \overline{R})$. -/
theorem qBarMinus_eq_integral_abs (N : ℕ) (p R Rbar : ℝ) :
    qBarMinus N p R Rbar = ∫ t in (0 : ℝ)..1,
      (1 + annularWeight N p R Rbar t - |1 - annularWeight N p R Rbar t|) / 2 := by
  rw [qBarMinus_def]
  exact intervalIntegral.integral_congr fun t _ ↦ min_one_eq_sub_abs (annularWeight N p R Rbar t)

/-- Explicit absolute-value integral formula for $\bar{q}_+(R, \overline{R})$. -/
theorem qBarPlus_eq_integral_abs (N : ℕ) (p R Rbar : ℝ) :
    qBarPlus N p R Rbar = ∫ t in (0 : ℝ)..1,
      (1 + annularWeight N p R Rbar t + |1 - annularWeight N p R Rbar t|) / 2 := by
  rw [qBarPlus_def]
  exact intervalIntegral.integral_congr fun t _ ↦ max_one_eq_add_abs (annularWeight N p R Rbar t)

/-- Zhang's two-sided eigenvalue inequality for `annularEigenvalue N p R Rbar k` ($1 < p \le N$,
$0 < R < \overline{R}$, $k \ge 1$). -/
theorem zhang_bounds_annularEigenvalue {N : ℕ} {p R Rbar : ℝ} {k : ℕ} (hp : 1 < p)
    (hpN : p ≤ (N : ℝ)) (hR : 0 < R) (hRbar : R < Rbar) (hk : 0 < k) :
    ((k : ℝ) * Real.zhangPiP p / qBarPlus N p R Rbar) ^ p ≤ annularEigenvalue N p R Rbar k ∧
      annularEigenvalue N p R Rbar k ≤
        ((k : ℝ) * Real.zhangPiP p / qBarMinus N p R Rbar) ^ p := by
  rw [annularEigenvalue_def, qBarPlus_eq_zhangMeanPos, qBarMinus_eq_zhangMeanNeg]
  exact ODE.zhang_bounds_halfLinearDirichletEig hp zero_lt_one hk
    (continuousOn_annularWeight hp hpN hR hRbar) fun t ht ↦ annularWeight_pos hp hpN hR hRbar ht

/-- Zhang's two-sided eigenvalue inequality for `radialPDEEigenvalue N p R Rbar k` on
$\Omega_{R,\overline{R}}$ ($1 < p \le N$, $0 < R < \overline{R}$, $k \ge 1$). -/
theorem zhang_bounds_radialPDEEigenvalue {N : ℕ} {p R Rbar : ℝ} {k : ℕ} (hp : 1 < p)
    (hpN : p ≤ (N : ℝ)) (hR : 0 < R) (hRbar : R < Rbar) (hk : 0 < k) :
    ((k : ℝ) * Real.zhangPiP p / qBarPlus N p R Rbar) ^ p ≤ radialPDEEigenvalue N p R Rbar k ∧
      radialPDEEigenvalue N p R Rbar k ≤
        ((k : ℝ) * Real.zhangPiP p / qBarMinus N p R Rbar) ^ p := by
  rw [← annularEigenvalue_eq_radialPDEEigenvalue hp hpN hR hRbar hk]
  exact zhang_bounds_annularEigenvalue hp hpN hR hRbar hk

end ZhangInequality

end Papers.arxiv_1705_05182

end
