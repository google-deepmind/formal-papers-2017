module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson L. A. de Araujo, "Asymptotic
   behavior for the radial eigenvalues of p-Laplacian in certain annular domains",
   arXiv:1705.05182v1, https://arxiv.org/abs/1705.05182v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakSolution
public import PaperLib.Analysis.ODE.HalfLinearDirichlet.Basic
public import PaperLib.Analysis.ODE.LinearDirichlet
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.Holder
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.Removable
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Annular Domains and Radial $p$-Laplacian PDE–ODE Equivalence

This module formalizes the annular domain $\Omega_{R,\overline{R}} = \{x \in \mathbb{R}^N :
R < \|x\| < \overline{R}\}$, the weak Dirichlet $p$-Laplacian eigenvalue problem on canonical
`TauCeti.PDE.pLaplacePairing` and `TauCeti.PDE.IsWeakPLaplaceDirichletSol` carriers, the Sobolev
lift of $C^1([R, \overline{R}])$ radial profiles to $W^{1,p}_0(\Omega_{R,\overline{R}})$, the
bidirectional equivalence between radial weak $p$-Laplacian eigenpairs and the one-dimensional
weighted half-linear Dirichlet ODE, and the classical $p = 2$ Dirichlet Laplacian equivalence.

## Main declarations

* `annularDomain`, `annularDomain_def`, `mem_annularDomain_iff`, `coe_annularDomain_eq_diff`,
  `isBounded_annularDomain`, `nonempty_annularDomain`, `closure_annularDomain_subset`,
  `frontier_annularDomain_subset`: geometric and topological properties of
  $\Omega_{R,\overline{R}}$.
* `IsWeakAnnularPLaplaceEigenpair` (with `_def`, `_iff`, `.const_mul`), `annularPLaplaceRhsW1pL`,
  `annularPLaplaceRhsL`, `isWeakAnnularPLaplaceEigenpair_iff_isWeakPLaplaceDirichletSol`: weak
  Dirichlet $p$-Laplacian eigenvalue problem on $\Omega_{R,\overline{R}}$ via
  `TauCeti.PDE.pLaplacePairing` and `TauCeti.PDE.IsWeakPLaplaceDirichletSol`.
* `annularRadialW1p0`, `value_annularRadialW1p0_ae`, `gradient_annularRadialW1p0_ae`: Sobolev
  lifting of $C^1([R, \overline{R}])$ Dirichlet radial profiles into
  $W^{1,p}_0(\Omega_{R,\overline{R}})$.
* `IsRadialODESolOn`, `IsRadialODEEigenpair` (with `_def`, `_iff`, `.const_mul`),
  `isWeakAnnularPLaplaceEigenpair_annularRadialW1p0_iff`: bidirectional equivalence between weak
  radial $p$-Laplacian eigenpairs and radial half-linear Dirichlet ODE solutions on
  $[R, \overline{R}]$.
* `IsClassicalAnnularLaplaceEigenpair`, `isClassicalAnnularLaplaceEigenpair_comp_norm_iff`,
  `isRadialLinearDirichletSolOn_zero_iff_isRadialODESolOn`,
  `isClassicalAnnularLaplaceEigenpair_comp_norm_iff_isRadialODESolOn`: classical $p = 2$
  equivalence.

## Source correspondence

* `main.tex` (`arXiv:1705.05182v1`), Section 1:
  - Eq. (1.1) (L106–116): `annularDomain`, `IsWeakAnnularPLaplaceEigenpair`,
    `isWeakAnnularPLaplaceEigenpair_iff_isWeakPLaplaceDirichletSol`.
  - Eq. (1.2) (L117–126): `IsClassicalAnnularLaplaceEigenpair`,
    `isClassicalAnnularLaplaceEigenpair_comp_norm_iff`.
  - Eq. (1.3) and radial equivalence (L127–142): `annularRadialW1p0`,
    `IsRadialODESolOn`, `IsRadialODEEigenpair`,
    `isWeakAnnularPLaplaceEigenpair_annularRadialW1p0_iff`,
    `isClassicalAnnularLaplaceEigenpair_comp_norm_iff_isRadialODESolOn`.
-/

public section

noncomputable section

namespace Papers.arxiv_1705_05182

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.Manifold TauCeti.PDE
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Section 1: Annular Domain Geometry and Topology -/

section AnnularDomain

/-- The open annular domain $\Omega_{R,\overline{R}} = \{x \in \mathbb{R}^N : R < \|x\| <
\overline{R}\}$ in `EuclideanSpace ℝ (Fin N)`. -/
def annularDomain (N : ℕ) (R Rbar : ℝ) : Opens (EuclideanSpace ℝ (Fin N)) :=
  ⟨{x | R < ‖x‖ ∧ ‖x‖ < Rbar},
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)⟩

/-- Definitional unfolding of `annularDomain`. -/
theorem annularDomain_def (N : ℕ) (R Rbar : ℝ) :
    (annularDomain N R Rbar : Set (EuclideanSpace ℝ (Fin N))) = {x | R < ‖x‖ ∧ ‖x‖ < Rbar} := by
  rfl

/-- Membership characterization for `annularDomain`. -/
@[simp, grind =]
theorem mem_annularDomain_iff {N : ℕ} {R Rbar : ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ annularDomain N R Rbar ↔ R < ‖x‖ ∧ ‖x‖ < Rbar :=
  Iff.rfl

/-- Set-theoretic representation of `annularDomain N R Rbar` as `ball 0 Rbar \ closedBall 0 R`. -/
theorem coe_annularDomain_eq_diff (N : ℕ) (R Rbar : ℝ) :
    (annularDomain N R Rbar : Set (EuclideanSpace ℝ (Fin N))) = ball 0 Rbar \ closedBall 0 R := by
  ext x
  simp only [annularDomain_def, mem_ofPred_eq, Set.mem_sdiff, mem_ball_zero_iff,
    mem_closedBall_zero_iff, not_le]
  exact and_comm

/-- Boundedness of `annularDomain N R Rbar`. -/
theorem isBounded_annularDomain (N : ℕ) (R Rbar : ℝ) :
    IsBounded (annularDomain N R Rbar : Set (EuclideanSpace ℝ (Fin N))) := by
  rw [coe_annularDomain_eq_diff]
  exact isBounded_ball.subset sdiff_subset

/-- Nonemptiness of `annularDomain N R Rbar` whenever `1 ≤ N`, `0 ≤ R`, and `R < Rbar`. -/
theorem nonempty_annularDomain {N : ℕ} (hN : 1 ≤ N) {R Rbar : ℝ} (hR : 0 ≤ R) (hRbar : R < Rbar) :
    (annularDomain N R Rbar : Set (EuclideanSpace ℝ (Fin N))).Nonempty := by
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨((R + Rbar) / 2) • e₀, ?_⟩
  change ((R + Rbar) / 2) • e₀ ∈ annularDomain N R Rbar
  rw [mem_annularDomain_iff, norm_smul, Real.norm_of_nonneg (by linarith), he₀, mul_one]
  exact ⟨by linarith, by linarith⟩

/-- Closure of `annularDomain N R Rbar` lies in `{x | R ≤ ‖x‖ ∧ ‖x‖ ≤ Rbar}`. -/
theorem closure_annularDomain_subset (N : ℕ) (R Rbar : ℝ) :
    closure (annularDomain N R Rbar : Set (EuclideanSpace ℝ (Fin N))) ⊆
      {x | R ≤ ‖x‖ ∧ ‖x‖ ≤ Rbar} := by
  refine closure_minimal (fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩) ?_
  exact (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

/-- Every point on the frontier of `annularDomain N R Rbar` has norm `R` or `Rbar`. -/
theorem frontier_annularDomain_subset (N : ℕ) (R Rbar : ℝ) :
    frontier (annularDomain N R Rbar : Set (EuclideanSpace ℝ (Fin N))) ⊆
      {x | ‖x‖ = R ∨ ‖x‖ = Rbar} := by
  intro x hx
  have hcl := closure_annularDomain_subset N R Rbar hx.1
  have hnot : ¬ (R < ‖x‖ ∧ ‖x‖ < Rbar) := fun h ↦ by
    have hx_in : x ∈ (annularDomain N R Rbar : Set _) := h
    rw [← (annularDomain N R Rbar).isOpen.interior_eq] at hx_in
    exact hx.2 hx_in
  rcases eq_or_lt_of_le hcl.1 with h1 | h1
  · exact Or.inl h1.symm
  · right
    rcases eq_or_lt_of_le hcl.2 with h2 | h2
    · exact h2
    · exact absurd ⟨h1, h2⟩ hnot

private lemma ne_zero_of_mem_annularDomain {N : ℕ} {R Rbar : ℝ} (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ annularDomain N R Rbar) : x ≠ 0 :=
  norm_pos_iff.mp (hR.trans_lt hx.1)

private lemma nontrivial_euclideanSpace {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  infer_instance

private lemma radial_volume_const_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < (N : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hvol_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  exact mul_pos hN_pos hvol_pos

private lemma indicator_annulus_comp_norm {α : Type*} [Zero α] {N : ℕ} (R Rbar : ℝ) (g : ℝ → α) :
    (ball (0 : EuclideanSpace ℝ (Fin N)) Rbar \ closedBall 0 R).indicator (fun x ↦ g ‖x‖) =
      fun x ↦ (Ioo R Rbar).indicator g ‖x‖ := by
  funext x
  by_cases hx : ‖x‖ ∈ Ioo R Rbar
  · have hmem : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) Rbar \ closedBall 0 R :=
      ⟨mem_ball_zero_iff.mpr hx.2, mt mem_closedBall_zero_iff.mp (not_le_of_gt hx.1)⟩
    rw [indicator_of_mem hmem, indicator_of_mem hx]
  · have hnot : x ∉ ball (0 : EuclideanSpace ℝ (Fin N)) Rbar \ closedBall 0 R := fun h ↦
      hx ⟨lt_of_not_ge (mt mem_closedBall_zero_iff.mpr h.2), mem_ball_zero_iff.mp h.1⟩
    rw [indicator_of_notMem hnot, indicator_of_notMem hx]

private lemma setIntegral_annularDomain_fun_norm {N : ℕ} (hN : 1 ≤ N) {R Rbar : ℝ}
    (hR : 0 ≤ R) (hRbar : R ≤ Rbar) (g : ℝ → ℝ) :
    ∫ x in (annularDomain N R Rbar : Set (EuclideanSpace ℝ (Fin N))), g ‖x‖ =
      (N : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal *
        ∫ r in R..Rbar, r ^ (N - 1) * g r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  rw [coe_annularDomain_eq_diff,
    ← integral_indicator (measurableSet_ball.diff measurableSet_closedBall),
    indicator_annulus_comp_norm,
    integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin N))),
    finrank_euclideanSpace_fin, Measure.real_def, nsmul_eq_mul, smul_eq_mul, mul_assoc]
  congr 1
  have hrad : ∀ r ∈ Ioi (0 : ℝ), r ^ (N - 1) • (Ioo R Rbar).indicator g r =
      (Ioo R Rbar).indicator (fun t ↦ t ^ (N - 1) * g t) r := fun r _ ↦ by
    by_cases hr : r ∈ Ioo R Rbar
    · rw [indicator_of_mem hr, indicator_of_mem hr, smul_eq_mul]
    · rw [indicator_of_notMem hr, indicator_of_notMem hr, smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hrad, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr (fun _ hr ↦ hR.trans_lt (mem_Ioo.mp hr).1),
    setIntegral_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le hRbar]

private lemma integral_eq_integral_toSphere_Ioi {N : ℕ} (hN : 1 ≤ N)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : Integrable F volume) :
    ∫ x, F x =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * F (r • (θ : EuclideanSpace ℝ (Fin N))))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  let E := EuclideanSpace ℝ (Fin N)
  let μ : Measure E := volume
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hmp
  let g : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ := fun p ↦ F (p.2.1 • p.1.1)
  have hcomp : g ∘ homeomorphUnitSphereProd E = fun x : ({(0 : E)}ᶜ : Set E) ↦ F x.1 := by
    funext x
    simp only [g, Function.comp_apply, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr x.2), one_smul]
  have hF_comap : Integrable (fun x : ({(0 : E)}ᶜ : Set E) ↦ F x.1) (μ.comap Subtype.val) := by
    change Integrable (F ∘ Subtype.val) (μ.comap Subtype.val)
    rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hF.integrableOn
  have hg_int : Integrable g (μ.toSphere.prod (Measure.volumeIoiPow (N - 1))) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _), hcomp]
    exact hF_comap
  calc ∫ x, F x ∂μ
      = ∫ x : ({(0 : E)}ᶜ : Set E), F x.1 ∂(μ.comap Subtype.val) := by
          rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
    _ = ∫ p, g p ∂(μ.toSphere.prod (Measure.volumeIoiPow (N - 1))) := by
          have h := hmp.integral_comp (Homeomorph.measurableEmbedding _) g
          simpa only [Function.comp_def, ← congrFun hcomp] using h
    _ = ∫ θ : sphere (0 : E) 1,
          (∫ r : Ioi (0 : ℝ), g (θ, r) ∂(Measure.volumeIoiPow (N - 1))) ∂μ.toSphere :=
          integral_prod g hg_int
    _ = ∫ θ : sphere (0 : E) 1,
          (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * F (r • (θ : E))) ∂μ.toSphere := by
          refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
          simp only [g, Measure.volumeIoiPow, ENNReal.ofReal]
          rw [integral_withDensity_eq_integral_smul
              ((measurable_subtype_coe.pow_const _).real_toNNReal),
            integral_subtype_comap measurableSet_Ioi
              fun r ↦ Real.toNNReal (r ^ (N - 1)) • F (r • (θ : E))]
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
          rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), smul_eq_mul]

end AnnularDomain

/-! ### Section 2: Weak Dirichlet $p$-Laplacian Problem and Radial $W^{1,p}_0$ Lift -/

section WeakAnnularPLaplacian

/-- Weak Dirichlet $p$-Laplacian eigenvalue problem (Eq. (1.1)) on $\Omega_{R,\overline{R}}$:
$u \in W^{1,p}_0(\Omega_{R,\overline{R}})$, $u \ne 0$, and
$\int_{\Omega_{R,\overline{R}}} \langle |\nabla u|^{p-2}\nabla u, \nabla \varphi \rangle\,dx
= \lambda \int_{\Omega_{R,\overline{R}}} |u|^{p-2}u\,\varphi\,dx$ for all
$\varphi \in W^{1,p}_0(\Omega_{R,\overline{R}})$. -/
def IsWeakAnnularPLaplaceEigenpair (N : ℕ) (R Rbar : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (lam : ℝ) (u : W1p volume (annularDomain N R Rbar) p) : Prop :=
  u ∈ w1p0Submodule volume (annularDomain N R Rbar) p ∧ u ≠ 0 ∧
    ∀ φ : W1p0 volume (annularDomain N R Rbar) p,
      TauCeti.PDE.pLaplacePairing u (φ : W1p volume (annularDomain N R Rbar) p) =
        lam * ∫ x in (annularDomain N R Rbar : Set (EuclideanSpace ℝ (Fin N))),
          signedPower p.toReal (W1p.value u x) *
            W1p.value (φ : W1p volume (annularDomain N R Rbar) p) x

/-- Definitional unfolding of `IsWeakAnnularPLaplaceEigenpair`. -/
theorem isWeakAnnularPLaplaceEigenpair_def (N : ℕ) (R Rbar : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (lam : ℝ) (u : W1p volume (annularDomain N R Rbar) p) :
    IsWeakAnnularPLaplaceEigenpair N R Rbar p lam u =
      (u ∈ w1p0Submodule volume (annularDomain N R Rbar) p ∧ u ≠ 0 ∧
        ∀ φ : W1p0 volume (annularDomain N R Rbar) p,
          TauCeti.PDE.pLaplacePairing u (φ : W1p volume (annularDomain N R Rbar) p) =
            lam * ∫ x in (annularDomain N R Rbar : Set (EuclideanSpace ℝ (Fin N))),
              signedPower p.toReal (W1p.value u x) *
                W1p.value (φ : W1p volume (annularDomain N R Rbar) p) x) := by
  rfl

/-- Characterization of `IsWeakAnnularPLaplaceEigenpair`. -/
@[simp, grind =]
theorem isWeakAnnularPLaplaceEigenpair_iff {N : ℕ} {R Rbar : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {lam : ℝ} {u : W1p volume (annularDomain N R Rbar) p} :
    IsWeakAnnularPLaplaceEigenpair N R Rbar p lam u ↔
      u ∈ w1p0Submodule volume (annularDomain N R Rbar) p ∧ u ≠ 0 ∧
        ∀ φ : W1p0 volume (annularDomain N R Rbar) p,
          TauCeti.PDE.pLaplacePairing u (φ : W1p volume (annularDomain N R Rbar) p) =
            lam * ∫ x in (annularDomain N R Rbar : Set (EuclideanSpace ℝ (Fin N))),
              signedPower p.toReal (W1p.value u x) *
                W1p.value (φ : W1p volume (annularDomain N R Rbar) p) x :=
  Iff.rfl

private lemma pLaplaceVec_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 1 < p) (c : ℝ) (ξ : E) :
    pLaplaceVec p (c • ξ) = signedPower p c • pLaplaceVec p ξ := by
  rcases le_or_gt 0 c with hc | hc
  · rw [signedPower_of_nonneg hp hc, pLaplaceVec_smul_of_nonneg hp hc]
  · have hneg : c • ξ = -((-c) • ξ) := by simp
    rw [hneg, pLaplaceVec_neg, pLaplaceVec_smul_of_nonneg hp (neg_pos.mpr hc).le,
      signedPower_of_neg p hc, neg_smul]

/-- Nonzero scalar multiplication preserves `IsWeakAnnularPLaplaceEigenpair` for `1 < p < ∞`. -/
theorem IsWeakAnnularPLaplaceEigenpair.const_mul {N : ℕ} {R Rbar : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {lam : ℝ} {u : W1p volume (annularDomain N R Rbar) p}
    (hu : IsWeakAnnularPLaplaceEigenpair N R Rbar p lam u) {c : ℝ} (hc : c ≠ 0) :
    IsWeakAnnularPLaplaceEigenpair N R Rbar p lam (c • u) := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  let Ω := annularDomain N R Rbar
  refine ⟨(w1p0Submodule volume Ω p).smul_mem c hu.1, ?_, fun φ ↦ ?_⟩
  · intro h0
    have hu0 : u = 0 := by simpa [hc] using congrArg (fun v ↦ c⁻¹ • v) h0
    exact hu.2.1 hu0
  · have hlhs : TauCeti.PDE.pLaplacePairing (c • u) (φ : W1p volume Ω p) =
        signedPower p.toReal c * TauCeti.PDE.pLaplacePairing u (φ : W1p volume Ω p) := by
      rw [TauCeti.PDE.pLaplacePairing_def, TauCeti.PDE.pLaplacePairing_def, ← integral_const_mul]
      have hgrad_smul : W1p.gradient (c • u) = c • W1p.gradient u := by
        rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
      refine integral_congr_ae ?_
      filter_upwards [hgrad_smul ▸ Lp.coeFn_smul c (W1p.gradient u)] with x hx
      rw [hx, Pi.smul_apply, pLaplaceVec_smul hp_gt, real_inner_smul_left]
    have hrhs : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          signedPower p.toReal (W1p.value (c • u) x) *
            W1p.value (φ : W1p volume Ω p) x =
        signedPower p.toReal c * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          signedPower p.toReal (W1p.value u x) *
            W1p.value (φ : W1p volume Ω p) x := by
      rw [← integral_const_mul]
      have hval_smul : W1p.value (c • u) = c • W1p.value u := by
        rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
      refine integral_congr_ae ?_
      filter_upwards [hval_smul ▸ Lp.coeFn_smul c (W1p.value u)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, signedPower_mul]
      ring
    rw [hlhs, hrhs, hu.2.2 φ]
    ring

private lemma conjExponent_props {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ENNReal.conjExponent p ≠ 0 ∧ ENNReal.conjExponent p ≠ ∞ ∧
      (ENNReal.conjExponent p).toReal = p.toReal / (p.toReal - 1) := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  exact ⟨ENNReal.HolderConjugate.ne_zero (ENNReal.conjExponent p) p,
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt (ENNReal.conjExponent p) p).mpr hp1).ne,
    (ENNReal.HolderConjugate.toReal (q := ENNReal.conjExponent p) hp_gt).conjugate_eq⟩

private lemma memLp_signedPower_value {N : ℕ} {R Rbar : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p volume (annularDomain N R Rbar) p) :
    MemLp (fun x ↦ signedPower p.toReal (W1p.value u x))
      (ENNReal.conjExponent p)
      (volume.restrict (annularDomain N R Rbar : Set (EuclideanSpace ℝ (Fin N)))) := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  obtain ⟨hq0, hq_top, hq_eq⟩ := conjExponent_props hp1 hp_top
  rw [← integrable_norm_rpow_iff ((continuous_signedPower hp_gt).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable (W1p.value u))) hq0 hq_top]
  have hnorm_eq : (fun x ↦ ‖signedPower p.toReal (W1p.value u x)‖ ^
        (ENNReal.conjExponent p).toReal) = fun x ↦ ‖W1p.value u x‖ ^ p.toReal := by
    funext x
    rw [Real.norm_eq_abs, abs_signedPower hp_gt, hq_eq, ← Real.rpow_mul (abs_nonneg _),
      mul_div_cancel₀ _ (sub_pos.mpr hp_gt).ne', Real.norm_eq_abs]
  rw [hnorm_eq]
  exact (Lp.memLp (W1p.value u)).integrable_norm_rpow (zero_lt_one.trans hp1).ne' hp_top

/-- Continuous linear functional `v ↦ lam * ∫_Ω signedPower p (u x) * v x` on
`W1p volume (annularDomain N R Rbar) p` for `1 < p < ∞`. -/
def annularPLaplaceRhsW1pL {N : ℕ} {R Rbar : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (lam : ℝ)
    (u : W1p volume (annularDomain N R Rbar) p) :
    W1p volume (annularDomain N R Rbar) p →L[ℝ] ℝ :=
  let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  lam • (((ContinuousLinearMap.mul ℝ ℝ).lpPairing
    (volume.restrict (annularDomain N R Rbar : Set (EuclideanSpace ℝ (Fin N))))
    (ENNReal.conjExponent p) p ((memLp_signedPower_value hp1 hp_top u).toLp _)).comp
    W1p.valueL)

/-- Pointwise evaluation of `annularPLaplaceRhsW1pL`. -/
@[simp, grind =]
theorem annularPLaplaceRhsW1pL_apply {N : ℕ} {R Rbar : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (lam : ℝ)
    (u v : W1p volume (annularDomain N R Rbar) p) :
    annularPLaplaceRhsW1pL hp1 hp_top lam u v =
      lam * ∫ x in (annularDomain N R Rbar : Set (EuclideanSpace ℝ (Fin N))),
        signedPower p.toReal (W1p.value u x) * W1p.value v x := by
  let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  simp only [annularPLaplaceRhsW1pL, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_mul_eq_integral,
    W1p.valueL_apply, smul_eq_mul]
  congr 1
  refine integral_congr_ae ((memLp_signedPower_value hp1 hp_top u).coeFn_toLp.mono fun x hx ↦ ?_)
  dsimp only
  rw [hx]

/-- Canonical dual functional `φ ↦ lam * ∫_Ω signedPower p (u x) * φ x` on
`W1p0 volume (annularDomain N R Rbar) p` for `1 < p < ∞`. -/
def annularPLaplaceRhsL {N : ℕ} {R Rbar : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (lam : ℝ)
    (u : W1p volume (annularDomain N R Rbar) p) :
    StrongDual ℝ (W1p0 volume (annularDomain N R Rbar) p) :=
  (annularPLaplaceRhsW1pL hp1 hp_top lam u).comp
    (w1p0Submodule volume (annularDomain N R Rbar) p).subtypeL

/-- Pointwise evaluation of `annularPLaplaceRhsL`. -/
@[simp, grind =]
theorem annularPLaplaceRhsL_apply {N : ℕ} {R Rbar : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (lam : ℝ)
    (u : W1p volume (annularDomain N R Rbar) p)
    (φ : W1p0 volume (annularDomain N R Rbar) p) :
    annularPLaplaceRhsL hp1 hp_top lam u φ =
      lam * ∫ x in (annularDomain N R Rbar : Set (EuclideanSpace ℝ (Fin N))),
        signedPower p.toReal (W1p.value u x) *
          W1p.value (φ : W1p volume (annularDomain N R Rbar) p) x :=
  annularPLaplaceRhsW1pL_apply hp1 hp_top lam u (φ : W1p volume (annularDomain N R Rbar) p)

/-- Characterization of `IsWeakAnnularPLaplaceEigenpair` via the canonical weak Dirichlet
solution predicate `TauCeti.PDE.IsWeakPLaplaceDirichletSol` with zero boundary data and
right-hand side `annularPLaplaceRhsL hp1 hp_top lam u` (`1 < p < ∞`). -/
theorem isWeakAnnularPLaplaceEigenpair_iff_isWeakPLaplaceDirichletSol
    {N : ℕ} {R Rbar : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {lam : ℝ} {u : W1p volume (annularDomain N R Rbar) p} :
    IsWeakAnnularPLaplaceEigenpair N R Rbar p lam u ↔
      u ≠ 0 ∧
        TauCeti.PDE.IsWeakPLaplaceDirichletSol 0 (annularPLaplaceRhsL hp1 hp_top lam u) u := by
  rw [isWeakAnnularPLaplaceEigenpair_iff, TauCeti.PDE.isWeakPLaplaceDirichletSol_iff, sub_zero]
  simp only [annularPLaplaceRhsL_apply]
  tauto

private lemma hasFDerivAt_comp_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → ℝ} {c : ℝ} {x : E} (hx : x ≠ 0) (hf : HasDerivAt f c ‖x‖) :
    HasFDerivAt (fun y : E ↦ f ‖y‖) (innerSL ℝ ((c / ‖x‖) • x)) x := by
  refine (hf.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx)).congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

private lemma memLp_radial_annular {N : ℕ} {R Rbar : ℝ} (p : ℝ≥0∞)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc R Rbar)) :
    MemLp (fun x : EuclideanSpace ℝ (Fin N) ↦ w ‖x‖) p
      (volume.restrict (annularDomain N R Rbar : Set (EuclideanSpace ℝ (Fin N)))) := by
  let Ω := annularDomain N R Rbar
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict.mpr (isBounded_annularDomain N R Rbar).measure_lt_top.ne
  have hu_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) ↦ w ‖x‖) (Ω : Set _) :=
    hw.comp continuous_norm.continuousOn fun _ hx ↦ Ioo_subset_Icc_self hx
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  refine MemLp.of_bound (hu_cont.aestronglyMeasurable Ω.isOpen.measurableSet) Mu ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact hMu ‖x‖ (Ioo_subset_Icc_self hx)

private lemma memLp_radialGrad_annular {N : ℕ} {R Rbar : ℝ} (hR : 0 < R) (p : ℝ≥0∞)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc R Rbar)) :
    MemLp (fun x : EuclideanSpace ℝ (Fin N) ↦ (g ‖x‖ / ‖x‖) • x) p
      (volume.restrict (annularDomain N R Rbar : Set (EuclideanSpace ℝ (Fin N)))) := by
  let E := EuclideanSpace ℝ (Fin N)
  let Ω := annularDomain N R Rbar
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr (isBounded_annularDomain N R Rbar).measure_lt_top.ne
  have hg_cont : ContinuousOn (fun x : E ↦ (g ‖x‖ / ‖x‖) • x) (Ω : Set E) := by
    have hg_comp : ContinuousOn (fun x : E ↦ g ‖x‖) (Ω : Set E) :=
      hg.comp continuous_norm.continuousOn fun _ hx ↦ Ioo_subset_Icc_self hx
    exact (hg_comp.div continuous_norm.continuousOn fun _ hx ↦
      (hR.trans hx.1).ne').smul continuous_id.continuousOn
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine MemLp.of_bound (hg_cont.aestronglyMeasurable Ω.isOpen.measurableSet) Mg ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  have hx0 : x ≠ 0 := ne_zero_of_mem_annularDomain hR.le hx
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (norm_pos_iff.mpr hx0),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx0)]
  exact hMg ‖x‖ (Ioo_subset_Icc_self hx)

/-- Lift a $C^1([R, \overline{R}])$ radial profile `w` vanishing at `R` and `Rbar` (`0 < R < Rbar`,
`1 ≤ p < ∞`) to a zero-boundary Sobolev function in `W1p0 volume (annularDomain N R Rbar) p`. -/
def annularRadialW1p0 (N : ℕ) {R Rbar : ℝ} (hR : 0 < R) (hRbar : R < Rbar)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc R Rbar)) (hwR : w R = 0) (hwRbar : w Rbar = 0) :
    W1p0 volume (annularDomain N R Rbar) p := by
  let E := EuclideanSpace ℝ (Fin N)
  let Ω := annularDomain N R Rbar
  let u_fn : E → ℝ := fun x ↦ w ‖x‖
  let w' : ℝ → ℝ := derivWithin w (Icc R Rbar)
  let g_fn : E → E := fun x ↦ (w' ‖x‖ / ‖x‖) • x
  have hU : UniqueDiffOn ℝ (Icc R Rbar) := uniqueDiffOn_Icc hRbar
  have hw'_cont : ContinuousOn w' (Icc R Rbar) := hw.continuousOn_derivWithin hU le_rfl
  have hd_on : ∀ x ∈ (Ω : Set E), HasFDerivAt u_fn (innerSL ℝ (g_fn x)) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_zero_of_mem_annularDomain hR.le hx
    have hr_ioo : ‖x‖ ∈ Ioo R Rbar := hx
    have hr_icc : ‖x‖ ∈ Icc R Rbar := Ioo_subset_Icc_self hr_ioo
    have hw_deriv : HasDerivAt w (w' ‖x‖) ‖x‖ :=
      ((hw.differentiableOn (by decide) ‖x‖ hr_icc).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hr_ioo.1 hr_ioo.2)
    exact hasFDerivAt_comp_norm hx0 hw_deriv
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr (isBounded_annularDomain N R Rbar).measure_lt_top.ne
  have hu_cont : ContinuousOn u_fn (Ω : Set E) :=
    hw.continuousOn.comp continuous_norm.continuousOn fun _ hx ↦ Ioo_subset_Icc_self hx
  have hu_mem : MemLp u_fn p (volume.restrict (Ω : Set E)) :=
    memLp_radial_annular p hw.continuousOn
  have hg_mem : MemLp g_fn p (volume.restrict (Ω : Set E)) :=
    memLp_radialGrad_annular hR p hw'_cont
  have hU_loc : LocallyIntegrableOn (fun x ↦ innerSL ℝ (g_fn x)) (Ω : Set E) volume :=
    IntegrableOn.locallyIntegrableOn
      ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).integrable_comp
        (memLp_one_iff_integrable.mp (hg_mem.mono_exponent Fact.out)))
  have hweak_raw : HasWeakFDerivOn volume Ω u_fn (fun x ↦ innerSL ℝ (g_fn x)) :=
    hasWeakFDerivOn_of_hasFDerivAt_off_countable countable_empty hu_cont hU_loc
      fun x hx ↦ hd_on x hx.1
  have hweak := (hweak_raw.congr_ae hu_mem.coeFn_toLp.symm).congr_ae_deriv
    (hg_mem.coeFn_toLp.mono fun _ hx ↦ congrArg (innerSL ℝ) hx.symm)
  let uW1p : W1p volume Ω p := W1p.mk (hu_mem.toLp _) (hg_mem.toLp _) hweak
  refine ⟨uW1p, W1p.mem_w1p0Submodule_of_continuousOn_closure hp_top
    (isBounded_annularDomain N R Rbar) (g := u_fn) ?_ ?_
    (by rw [W1p.value_mk]; exact hu_mem.coeFn_toLp)⟩
  · exact hw.continuousOn.comp continuous_norm.continuousOn fun x hx ↦
      closure_annularDomain_subset N R Rbar hx
  · intro x hx
    rcases frontier_annularDomain_subset N R Rbar hx with h1 | h2
    · simp [u_fn, h1, hwR]
    · simp [u_fn, h2, hwRbar]

/-- Almost-everywhere value representative of `annularRadialW1p0`. -/
theorem value_annularRadialW1p0_ae
    {N : ℕ} {R Rbar : ℝ} (hR : 0 < R) (hRbar : R < Rbar)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc R Rbar)) (hwR : w R = 0) (hwRbar : w Rbar = 0) :
    W1p.value (annularRadialW1p0 N hR hRbar hp_top hw hwR hwRbar :
        W1p volume (annularDomain N R Rbar) p)
      =ᵐ[volume.restrict (annularDomain N R Rbar : Set (EuclideanSpace ℝ (Fin N)))]
        fun x ↦ w ‖x‖ := by
  dsimp only [annularRadialW1p0]
  rw [W1p.value_mk]
  exact MemLp.coeFn_toLp _

/-- Almost-everywhere gradient representative of `annularRadialW1p0`. -/
theorem gradient_annularRadialW1p0_ae
    {N : ℕ} {R Rbar : ℝ} (hR : 0 < R) (hRbar : R < Rbar)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc R Rbar)) (hwR : w R = 0) (hwRbar : w Rbar = 0) :
    W1p.gradient (annularRadialW1p0 N hR hRbar hp_top hw hwR hwRbar :
        W1p volume (annularDomain N R Rbar) p)
      =ᵐ[volume.restrict (annularDomain N R Rbar : Set (EuclideanSpace ℝ (Fin N)))]
        fun x ↦ (derivWithin w (Icc R Rbar) ‖x‖ / ‖x‖) • x := by
  dsimp only [annularRadialW1p0]
  rw [W1p.gradient_mk]
  exact MemLp.coeFn_toLp _

end WeakAnnularPLaplacian

/-! ### Section 3: Bidirectional Equivalence Between Radial PDE and 1D Half-Linear ODE -/

section RadialPDEODEEquivalence

/-- Radial 1D half-linear Dirichlet ODE solution predicate (Eq. (1.3)) on `[R, Rbar]`:
`(r^{N-1} |w'(r)|^{p-2} w'(r))' + lam * r^{N-1} |w(r)|^{p-2} w(r) = 0` on `[R, Rbar]`,
`w R = 0`, `w Rbar = 0`, and `w` is not identically zero on `[R, Rbar]`. -/
def IsRadialODESolOn (N : ℕ) (p R Rbar lam : ℝ) (w : ℝ → ℝ) : Prop :=
  ODE.IsHalfLinearWeightSolOn p lam (fun r : ℝ ↦ r ^ (N - 1)) (fun r : ℝ ↦ r ^ (N - 1))
    (Icc R Rbar) w ∧ w R = 0 ∧ w Rbar = 0 ∧ ∃ r ∈ Icc R Rbar, w r ≠ 0

/-- Definitional unfolding of `IsRadialODESolOn`. -/
theorem isRadialODESolOn_def (N : ℕ) (p R Rbar lam : ℝ) (w : ℝ → ℝ) :
    IsRadialODESolOn N p R Rbar lam w =
      (ODE.IsHalfLinearWeightSolOn p lam (fun r : ℝ ↦ r ^ (N - 1)) (fun r : ℝ ↦ r ^ (N - 1))
          (Icc R Rbar) w ∧
        w R = 0 ∧ w Rbar = 0 ∧ ∃ r ∈ Icc R Rbar, w r ≠ 0) := by
  rfl

/-- Characterization of `IsRadialODESolOn`. -/
@[simp, grind =]
theorem isRadialODESolOn_iff {N : ℕ} {p R Rbar lam : ℝ} {w : ℝ → ℝ} :
    IsRadialODESolOn N p R Rbar lam w ↔
      ODE.IsHalfLinearWeightSolOn p lam (fun r : ℝ ↦ r ^ (N - 1)) (fun r : ℝ ↦ r ^ (N - 1))
          (Icc R Rbar) w ∧
        w R = 0 ∧ w Rbar = 0 ∧ ∃ r ∈ Icc R Rbar, w r ≠ 0 :=
  Iff.rfl

/-- Nonzero scalar multiplication preserves `IsRadialODESolOn`. -/
theorem IsRadialODESolOn.const_mul {N : ℕ} {p R Rbar lam : ℝ} {w : ℝ → ℝ}
    (h : IsRadialODESolOn N p R Rbar lam w) {c : ℝ} (hc : c ≠ 0) :
    IsRadialODESolOn N p R Rbar lam (fun r ↦ c * w r) := by
  obtain ⟨r₀, hr₀, hwr₀⟩ := h.2.2.2
  exact ⟨h.1.const_mul c, by simp [h.2.1], by simp [h.2.2.1],
    ⟨r₀, hr₀, mul_ne_zero hc hwr₀⟩⟩

/-- A pair `(lam, w)` is a `k`-th radial half-linear Dirichlet eigenpair (`k ≥ 1`) on `[R, Rbar]`
if `0 < k`, `w` solves `IsRadialODESolOn N p R Rbar lam w`, and its interior zero set
`{r ∈ Ioo R Rbar | w r = 0}` is finite of cardinality `k - 1`. -/
def IsRadialODEEigenpair (N : ℕ) (p R Rbar : ℝ) (k : ℕ) (lam : ℝ) (w : ℝ → ℝ) : Prop :=
  0 < k ∧ IsRadialODESolOn N p R Rbar lam w ∧
    {r ∈ Ioo R Rbar | w r = 0}.Finite ∧ {r ∈ Ioo R Rbar | w r = 0}.ncard = k - 1

/-- Definitional unfolding of `IsRadialODEEigenpair`. -/
theorem isRadialODEEigenpair_def (N : ℕ) (p R Rbar : ℝ) (k : ℕ) (lam : ℝ) (w : ℝ → ℝ) :
    IsRadialODEEigenpair N p R Rbar k lam w =
      (0 < k ∧ IsRadialODESolOn N p R Rbar lam w ∧
        {r ∈ Ioo R Rbar | w r = 0}.Finite ∧ {r ∈ Ioo R Rbar | w r = 0}.ncard = k - 1) := by
  rfl

/-- Characterization of `IsRadialODEEigenpair`. -/
@[simp, grind =]
theorem isRadialODEEigenpair_iff {N : ℕ} {p R Rbar : ℝ} {k : ℕ} {lam : ℝ} {w : ℝ → ℝ} :
    IsRadialODEEigenpair N p R Rbar k lam w ↔
      0 < k ∧ IsRadialODESolOn N p R Rbar lam w ∧
        {r ∈ Ioo R Rbar | w r = 0}.Finite ∧ {r ∈ Ioo R Rbar | w r = 0}.ncard = k - 1 :=
  Iff.rfl

/-- Nonzero scalar multiplication preserves `IsRadialODEEigenpair`. -/
theorem IsRadialODEEigenpair.const_mul {N : ℕ} {p R Rbar : ℝ} {k : ℕ} {lam : ℝ} {w : ℝ → ℝ}
    (h : IsRadialODEEigenpair N p R Rbar k lam w) {c : ℝ} (hc : c ≠ 0) :
    IsRadialODEEigenpair N p R Rbar k lam (fun r ↦ c * w r) := by
  have hzeros : {r ∈ Ioo R Rbar | c * w r = 0} = {r ∈ Ioo R Rbar | w r = 0} := by
    ext r
    simp [mul_eq_zero, hc]
  exact ⟨h.1, h.2.1.const_mul hc, hzeros ▸ h.2.2.1, hzeros ▸ h.2.2.2⟩

private lemma pLaplaceVec_radialGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 1 < p) (c : ℝ) {x : E} (hx : x ≠ 0) :
    pLaplaceVec p ((c / ‖x‖) • x) = (signedPower p c / ‖x‖) • x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hunit : pLaplaceVec p (‖x‖⁻¹ • x) = ‖x‖⁻¹ • x := by
    rw [pLaplaceVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le),
      inv_mul_cancel₀ hnx.ne', Real.one_rpow, one_smul]
  have hdecomp : (c / ‖x‖) • x = c • (‖x‖⁻¹ • x) := by
    rw [div_eq_mul_inv, smul_smul]
  rw [hdecomp, pLaplaceVec_smul hp, hunit, smul_smul, div_eq_mul_inv]

private lemma hasDerivWithinAt_primitive_Icc {f : ℝ → ℝ} {a b r : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hr : r ∈ Icc a b) :
    HasDerivWithinAt (fun x ↦ ∫ t in a..x, f t) (f r) (Icc a b) r := by
  have h1 : IntervalIntegrable f volume a r :=
    (hf.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
  rcases eq_or_lt_of_le hr.1 with har_eq | har
  · subst har_eq
    have hnhds : 𝓝[Ioo a b] a = 𝓝[>] a := nhdsWithin_Ioo_eq_nhdsGT hab
    exact (intervalIntegral.integral_hasDerivWithinAt_right h1
      (by rw [← hnhds]
          exact (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter_nhdsWithin
            measurableSet_Ioo a)
      (by rw [ContinuousWithinAt, ← hnhds]; exact (hf a hr).mono Ioo_subset_Icc_self)).mono
      Icc_subset_Ici_self
  · rcases eq_or_lt_of_le hr.2 with hrb_eq | hrb
    · subst hrb_eq
      have hnhds : 𝓝[Icc a r] r = 𝓝[≤] r := nhdsWithin_Icc_eq_nhdsLE hab
      exact (intervalIntegral.integral_hasDerivWithinAt_right h1
        (by rw [← hnhds]; exact hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
        (by rw [ContinuousWithinAt, ← hnhds]; exact hf r hr)).mono Icc_subset_Iic_self
    · have hmem : Icc a b ∈ 𝓝 r := Icc_mem_nhds har hrb
      exact (intervalIntegral.integral_hasDerivAt_right h1
        ⟨Icc a b, hmem, hf.aestronglyMeasurable measurableSet_Icc⟩
        (hf.continuousAt hmem)).hasDerivWithinAt

private lemma eq_zero_on_Icc_of_intervalIntegral_eq_zero {R Rbar : ℝ} (hRbar : R < Rbar)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc R Rbar))
    (hf_nn : ∀ r ∈ Icc R Rbar, 0 ≤ f r) (hint : ∫ r in R..Rbar, f r = 0) :
    ∀ r ∈ Icc R Rbar, f r = 0 := by
  have hint_ioo : ∫ r in Ioo R Rbar, f r = 0 := by
    rwa [intervalIntegral.integral_of_le hRbar.le,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hint
  have hae : f =ᵐ[volume.restrict (Ioo R Rbar)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ hf_nn r (Ioo_subset_Icc_self hr))
      ((hf_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self)).mp hint_ioo
  have heq_ioo : EqOn f 0 (Ioo R Rbar) := by
    intro r hr
    by_contra hne
    have hpos : 0 < f r := lt_of_le_of_ne (hf_nn r (Ioo_subset_Icc_self hr)) (Ne.symm hne)
    have hcont_at : ContinuousAt f r :=
      (hf_cont.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hr.1 hr.2)
    have hnhds : {x | 0 < f x} ∈ 𝓝 r :=
      hcont_at.preimage_mem_nhds ((isOpen_lt continuous_const continuous_id).mem_nhds hpos)
    rw [_root_.mem_nhds_iff] at hnhds
    obtain ⟨V, hV_sub, hV_open, hrV⟩ := hnhds
    have hmeas_pos : 0 < volume (V ∩ Ioo R Rbar) :=
      (hV_open.inter isOpen_Ioo).measure_pos volume ⟨r, hrV, hr⟩
    have hsub_ae : V ∩ Ioo R Rbar ⊆ {a | ¬ f a = 0} ∩ Ioo R Rbar := fun x hx ↦
      ⟨(hV_sub hx.1).ne', hx.2⟩
    have hae_zero : volume ({a | ¬ f a = 0} ∩ Ioo R Rbar) = 0 := by
      simp only [Filter.EventuallyEq, Pi.zero_apply, ae_iff,
        Measure.restrict_apply' measurableSet_Ioo] at hae
      exact hae
    exact hmeas_pos.ne' (nonpos_iff_eq_zero.mp (hae_zero ▸ measure_mono hsub_ae))
  exact heq_ioo.of_subset_closure hf_cont continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hRbar.ne])

private lemma ray_plaplace_ibp_annular
    {N : ℕ} {R Rbar : ℝ} (hR : 0 < R) (hRbar : R < Rbar)
    {p : ℝ} (hp_gt : 1 < p) {lam : ℝ}
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc R Rbar))
    (hode : ∀ r ∈ Icc R Rbar,
      HasDerivWithinAt (fun s ↦ s ^ (N - 1) * signedPower p (derivWithin w (Icc R Rbar) s))
        (-lam * r ^ (N - 1) * signedPower p (w r)) (Icc R Rbar) r)
    (ψ : 𝓓(annularDomain N R Rbar, ℝ)) (θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    let E := EuclideanSpace ℝ (Fin N)
    let w' : ℝ → ℝ := derivWithin w (Icc R Rbar)
    (∫ r in R..Rbar, r ^ (N - 1) *
      ⟪(signedPower p (w' ‖r • (θ : E)‖) / ‖r • (θ : E)‖) • (r • (θ : E)),
        ∇ (ψ : E → ℝ) (r • (θ : E))⟫_ℝ) =
    ∫ r in R..Rbar, r ^ (N - 1) * (lam * signedPower p (w ‖r • (θ : E)‖) *
      (ψ : E → ℝ) (r • (θ : E))) := by
  intro E w'
  let Ω := annularDomain N R Rbar
  let A : ℝ → ℝ := fun r ↦ r ^ (N - 1) * signedPower p (w' r)
  let B : ℝ → ℝ := fun r ↦ lam * r ^ (N - 1) * signedPower p (w r)
  have hθ_norm : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hnorm_smul : ∀ r : ℝ, 0 ≤ r → ‖r • (θ : E)‖ = r := fun r hr ↦ by
    rw [norm_smul, Real.norm_of_nonneg hr, hθ_norm, mul_one]
  have hA_cont : ContinuousOn A (Icc R Rbar) :=
    (continuous_pow (N - 1)).continuousOn.mul
      ((continuous_signedPower hp_gt).comp_continuousOn
        (hw.continuousOn_derivWithin (uniqueDiffOn_Icc hRbar) le_rfl))
  have hB_cont : ContinuousOn B (Icc R Rbar) :=
    (continuousOn_const.mul (continuous_pow (N - 1)).continuousOn).mul
      ((continuous_signedPower hp_gt).comp_continuousOn hw.continuousOn)
  have hψ_ray_cont : Continuous (fun s : ℝ ↦ (ψ : E → ℝ) (s • (θ : E))) :=
    ψ.contDiff.continuous.comp (continuous_id.smul continuous_const)
  have hψ'_ray_cont : Continuous (fun s : ℝ ↦ fderiv ℝ (ψ : E → ℝ) (s • (θ : E)) (θ : E)) :=
    ((ψ.contDiff.continuous_fderiv (by simp)).comp
      (continuous_id.smul continuous_const)).clm_apply continuous_const
  have hprod_cont : ContinuousOn (fun s : ℝ ↦ A s * (ψ : E → ℝ) (s • (θ : E))) (Icc R Rbar) :=
    hA_cont.mul hψ_ray_cont.continuousOn
  have hint_cont : ContinuousOn
      (fun r : ℝ ↦ -B r * (ψ : E → ℝ) (r • (θ : E)) +
        A r * fderiv ℝ (ψ : E → ℝ) (r • (θ : E)) (θ : E)) (Icc R Rbar) :=
    (hB_cont.neg.mul hψ_ray_cont.continuousOn).add (hA_cont.mul hψ'_ray_cont.continuousOn)
  have hprod_deriv : ∀ r ∈ Ioo R Rbar,
      HasDerivAt (fun s : ℝ ↦ A s * (ψ : E → ℝ) (s • (θ : E)))
        (-B r * (ψ : E → ℝ) (r • (θ : E)) +
          A r * fderiv ℝ (ψ : E → ℝ) (r • (θ : E)) (θ : E)) r := by
    intro r hr
    have hA_d : HasDerivAt A (-B r) r := by
      have hd := (hode r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
      refine hd.congr_deriv ?_
      dsimp only [B]
      ring
    have hψ_d : HasDerivAt (fun s : ℝ ↦ (ψ : E → ℝ) (s • (θ : E)))
        (fderiv ℝ (ψ : E → ℝ) (r • (θ : E)) (θ : E)) r :=
      ((ψ.contDiff.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt r
        (by simpa using (hasDerivAt_id r).smul_const (θ : E))
    exact hA_d.mul hψ_d
  have hψ_R : (ψ : E → ℝ) (R • (θ : E)) = 0 :=
    image_eq_zero_of_notMem_tsupport fun ht ↦ by
      have hmem : R • (θ : E) ∈ (Ω : Set E) := ψ.tsupport_subset ht
      change R • (θ : E) ∈ annularDomain N R Rbar at hmem
      rw [mem_annularDomain_iff, hnorm_smul R hR.le] at hmem
      exact lt_irrefl R hmem.1
  have hψ_Rbar : (ψ : E → ℝ) (Rbar • (θ : E)) = 0 :=
    image_eq_zero_of_notMem_tsupport fun ht ↦ by
      have hmem : Rbar • (θ : E) ∈ (Ω : Set E) := ψ.tsupport_subset ht
      change Rbar • (θ : E) ∈ annularDomain N R Rbar at hmem
      rw [mem_annularDomain_iff, hnorm_smul Rbar (hR.trans hRbar).le] at hmem
      exact lt_irrefl Rbar hmem.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hRbar.le hprod_cont
    hprod_deriv (hint_cont.intervalIntegrable_of_Icc hRbar.le)
  have hftc_add : (∫ r in R..Rbar, -B r * (ψ : E → ℝ) (r • (θ : E)) +
        A r * fderiv ℝ (ψ : E → ℝ) (r • (θ : E)) (θ : E)) =
      (∫ r in R..Rbar, -B r * (ψ : E → ℝ) (r • (θ : E))) +
        (∫ r in R..Rbar, A r * fderiv ℝ (ψ : E → ℝ) (r • (θ : E)) (θ : E)) :=
    intervalIntegral.integral_add
      ((hB_cont.neg.mul hψ_ray_cont.continuousOn).intervalIntegrable_of_Icc hRbar.le)
      ((hA_cont.mul hψ'_ray_cont.continuousOn).intervalIntegrable_of_Icc hRbar.le)
  have hneg_eq : (fun r ↦ -B r * (ψ : E → ℝ) (r • (θ : E))) =
      fun r ↦ -(B r * (ψ : E → ℝ) (r • (θ : E))) := by
    ext r
    ring
  rw [hψ_R, hψ_Rbar, mul_zero, mul_zero, sub_self, hftc_add, hneg_eq,
    intervalIntegral.integral_neg] at hftc
  have hcongr_F : EqOn
      (fun r ↦ r ^ (N - 1) *
        ⟪(signedPower p (w' ‖r • (θ : E)‖) / ‖r • (θ : E)‖) • (r • (θ : E)),
          ∇ (ψ : E → ℝ) (r • (θ : E))⟫_ℝ)
      (fun r ↦ A r * fderiv ℝ (ψ : E → ℝ) (r • (θ : E)) (θ : E)) (uIcc R Rbar) := by
    intro r hr
    rw [uIcc_of_le hRbar.le] at hr
    have hr_pos : 0 < r := hR.trans_le hr.1
    dsimp only [A]
    rw [hnorm_smul r hr_pos.le, smul_smul, real_inner_smul_left, real_inner_comm,
      inner_gradient_left]
    have hdiv : signedPower p (w' r) / r * r = signedPower p (w' r) :=
      div_mul_cancel₀ _ hr_pos.ne'
    rw [hdiv]
    ring
  exact calc (∫ r in R..Rbar, r ^ (N - 1) *
        ⟪(signedPower p (w' ‖r • (θ : E)‖) / ‖r • (θ : E)‖) • (r • (θ : E)),
          ∇ (ψ : E → ℝ) (r • (θ : E))⟫_ℝ)
      = ∫ r in R..Rbar, A r * fderiv ℝ (ψ : E → ℝ) (r • (θ : E)) (θ : E) :=
        intervalIntegral.integral_congr hcongr_F
    _ = ∫ r in R..Rbar, B r * (ψ : E → ℝ) (r • (θ : E)) := by linarith
    _ = ∫ r in R..Rbar, r ^ (N - 1) * (lam * signedPower p (w ‖r • (θ : E)‖) *
          (ψ : E → ℝ) (r • (θ : E))) := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hRbar.le] at hr
        dsimp only [B]
        rw [hnorm_smul r (hR.trans_le hr.1).le]
        ring

private lemma weakAnnularPLaplace_test_of_isRadialODESolOn
    {N : ℕ} (hN : 1 ≤ N) {R Rbar : ℝ} (hR : 0 < R) (hRbar : R < Rbar)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) {lam : ℝ}
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc R Rbar)) (hwR : w R = 0) (hwRbar : w Rbar = 0)
    (hode : IsRadialODESolOn N p.toReal R Rbar lam w)
    (ψ : 𝓓(annularDomain N R Rbar, ℝ)) :
    let u := (annularRadialW1p0 N hR hRbar hp_top hw hwR hwRbar :
      W1p volume (annularDomain N R Rbar) p)
    TauCeti.PDE.pLaplacePairing u (W1p.ofTestFunctionₗ volume (annularDomain N R Rbar) p ψ) =
      lam * ∫ x in (annularDomain N R Rbar : Set (EuclideanSpace ℝ (Fin N))),
        signedPower p.toReal (W1p.value u x) *
          W1p.value (W1p.ofTestFunctionₗ volume (annularDomain N R Rbar) p ψ) x := by
  intro u
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  let E := EuclideanSpace ℝ (Fin N)
  let Ω := annularDomain N R Rbar
  let w' : ℝ → ℝ := derivWithin w (Icc R Rbar)
  let F : E → ℝ := fun x ↦ ⟪(signedPower p.toReal (w' ‖x‖) / ‖x‖) • x, ∇ (ψ : E → ℝ) x⟫_ℝ
  let G : E → ℝ := fun x ↦ lam * signedPower p.toReal (w ‖x‖) * (ψ : E → ℝ) x
  have hF_zero_out : ∀ x ∉ (Ω : Set E), F x = 0 := fun x hx ↦ by
    have hxt : x ∉ tsupport (ψ : E → ℝ) := fun ht ↦ hx (ψ.tsupport_subset ht)
    simp [F, _root_.gradient, fderiv_of_notMem_tsupport ℝ hxt]
  have hG_zero_out : ∀ x ∉ (Ω : Set E), G x = 0 := fun x hx ↦ by
    have hψ0 : (ψ : E → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun ht ↦ hx (ψ.tsupport_subset ht)
    simp [G, hψ0]
  have hF_ind : (Ω : Set E).indicator F = F :=
    indicator_eq_self.mpr fun x hx ↦ by_contra fun hnot ↦ hx (hF_zero_out x hnot)
  have hG_ind : (Ω : Set E).indicator G = G :=
    indicator_eq_self.mpr fun x hx ↦ by_contra fun hnot ↦ hx (hG_zero_out x hnot)
  have hae_F : (fun x ↦ ⟪pLaplaceVec p.toReal (W1p.gradient u x),
        W1p.gradient (W1p.ofTestFunctionₗ volume Ω p ψ) x⟫_ℝ)
      =ᵐ[volume.restrict (Ω : Set E)] F := by
    filter_upwards [gradient_annularRadialW1p0_ae hR hRbar hp_top hw hwR hwRbar,
      gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) p ψ,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hxg hxψ hxΩ
    rw [hxg, W1p.gradient_ofTestFunctionₗ, hxψ,
      pLaplaceVec_radialGrad hp_gt _ (ne_zero_of_mem_annularDomain hR.le hxΩ)]
  have hae_G : (fun x ↦ lam * (signedPower p.toReal (W1p.value u x) *
        W1p.value (W1p.ofTestFunctionₗ volume Ω p ψ) x))
      =ᵐ[volume.restrict (Ω : Set E)] G := by
    filter_upwards [value_annularRadialW1p0_ae hR hRbar hp_top hw hwR hwRbar,
      testFunctionLp_apply_ae (mu := volume) (Omega := Ω) p ψ] with x hxu hxψ
    dsimp only [G]
    rw [hxu, W1p.value_ofTestFunctionₗ, hxψ]
    ring
  have hint_F_on : IntegrableOn F (Ω : Set E) volume :=
    (TauCeti.PDE.integrable_inner_pLaplaceVec_gradient hp1 hp_top u
      (W1p.ofTestFunctionₗ volume Ω p ψ)).congr hae_F
  have hint_G_on : IntegrableOn G (Ω : Set E) volume := by
    have hmem_ψ : MemLp (W1p.value (W1p.ofTestFunctionₗ volume Ω p ψ)) p
        (volume.restrict (Ω : Set E)) := Lp.memLp _
    have hint0 : Integrable (fun x ↦ signedPower p.toReal (W1p.value u x) *
        W1p.value (W1p.ofTestFunctionₗ volume Ω p ψ) x) (volume.restrict (Ω : Set E)) :=
      memLp_one_iff_integrable.mp <|
        (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1
          (memLp_signedPower_value hp1 hp_top u) hmem_ψ
    exact (hint0.const_mul lam).congr hae_G
  have hF_int : Integrable F volume := by
    rw [← hF_ind]
    exact hint_F_on.integrable_indicator Ω.isOpen.measurableSet
  have hG_int : Integrable G volume := by
    rw [← hG_ind]
    exact hint_G_on.integrable_indicator Ω.isOpen.measurableSet
  have hlhs_eq :
      TauCeti.PDE.pLaplacePairing u (W1p.ofTestFunctionₗ volume Ω p ψ) = ∫ x, F x := by
    rw [TauCeti.PDE.pLaplacePairing_def, integral_congr_ae hae_F,
      ← integral_indicator Ω.isOpen.measurableSet, hF_ind]
  have hrhs_eq : lam * ∫ x in (Ω : Set E),
      signedPower p.toReal (W1p.value u x) *
        W1p.value (W1p.ofTestFunctionₗ volume Ω p ψ) x = ∫ x, G x := by
    rw [← integral_const_mul, integral_congr_ae hae_G,
      ← integral_indicator Ω.isOpen.measurableSet, hG_ind]
  rw [hlhs_eq, hrhs_eq, integral_eq_integral_toSphere_Ioi hN hF_int,
    integral_eq_integral_toSphere_Ioi hN hG_int]
  refine integral_congr_ae (Eventually.of_forall fun θ : sphere (0 : E) 1 ↦ ?_)
  dsimp only
  have hθ_norm : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hnorm_smul : ∀ r : ℝ, 0 ≤ r → ‖r • (θ : E)‖ = r := fun r hr ↦ by
    rw [norm_smul, Real.norm_of_nonneg hr, hθ_norm, mul_one]
  have hF_ioo : ∀ r ∈ Ioi (0 : ℝ), r ^ (N - 1) * F (r • (θ : E)) =
      (Ioo R Rbar).indicator (fun t ↦ t ^ (N - 1) * F (t • (θ : E))) r := fun r hr ↦ by
    by_cases hmem : r ∈ Ioo R Rbar
    · rw [indicator_of_mem hmem]
    · have hnotΩ : r • (θ : E) ∉ (Ω : Set E) := by
        intro hΩ
        change r • (θ : E) ∈ annularDomain N R Rbar at hΩ
        rw [mem_annularDomain_iff, hnorm_smul r hr.out.le] at hΩ
        exact hmem hΩ
      rw [indicator_of_notMem hmem, hF_zero_out _ hnotΩ, mul_zero]
  have hG_ioo : ∀ r ∈ Ioi (0 : ℝ), r ^ (N - 1) * G (r • (θ : E)) =
      (Ioo R Rbar).indicator (fun t ↦ t ^ (N - 1) * G (t • (θ : E))) r := fun r hr ↦ by
    by_cases hmem : r ∈ Ioo R Rbar
    · rw [indicator_of_mem hmem]
    · have hnotΩ : r • (θ : E) ∉ (Ω : Set E) := by
        intro hΩ
        change r • (θ : E) ∈ annularDomain N R Rbar at hΩ
        rw [mem_annularDomain_iff, hnorm_smul r hr.out.le] at hΩ
        exact hmem hΩ
      rw [indicator_of_notMem hmem, hG_zero_out _ hnotΩ, mul_zero]
  have hsub_ioi : Ioo R Rbar ⊆ Ioi (0 : ℝ) := fun _ hr ↦ hR.trans hr.1
  rw [setIntegral_congr_fun measurableSet_Ioi hF_ioo, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr hsub_ioi, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hRbar.le,
    setIntegral_congr_fun measurableSet_Ioi hG_ioo, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr hsub_ioi, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hRbar.le]
  exact ray_plaplace_ibp_annular hR hRbar hp_gt hw
    (ODE.isHalfLinearWeightSolOn_iff.mp hode.1).2 ψ θ

/-- **Bidirectional PDE–ODE equivalence (Eq. (1.1) $\leftrightarrow$ Eq. (1.3))**:
for $N \ge 1$, $1 < p < \infty$, $0 < R < \overline{R}$, and $w \in C^1([R, \overline{R}])$
with $w(R) = w(\overline{R}) = 0$, the radial lift `annularRadialW1p0` is a weak annular
$p$-Laplacian eigenpair with eigenvalue $\lambda$ if and only if $w$ solves the one-dimensional
radial half-linear Dirichlet ODE on $[R, \overline{R}]$ with parameter $\lambda$. -/
theorem isWeakAnnularPLaplaceEigenpair_annularRadialW1p0_iff
    {N : ℕ} (hN : 1 ≤ N) {R Rbar : ℝ} (hR : 0 < R) (hRbar : R < Rbar)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) {lam : ℝ}
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc R Rbar)) (hwR : w R = 0) (hwRbar : w Rbar = 0) :
    IsWeakAnnularPLaplaceEigenpair N R Rbar p lam
        (annularRadialW1p0 N hR hRbar hp_top hw hwR hwRbar :
          W1p volume (annularDomain N R Rbar) p) ↔
      IsRadialODESolOn N p.toReal R Rbar lam w := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  let E := EuclideanSpace ℝ (Fin N)
  let Ω := annularDomain N R Rbar
  let u0 := annularRadialW1p0 N hR hRbar hp_top hw hwR hwRbar
  let u : W1p volume Ω p := (u0 : W1p volume Ω p)
  let w' : ℝ → ℝ := derivWithin w (Icc R Rbar)
  have hU : UniqueDiffOn ℝ (Icc R Rbar) := uniqueDiffOn_Icc hRbar
  have hw'_cont : ContinuousOn w' (Icc R Rbar) := hw.continuousOn_derivWithin hU le_rfl
  let cN : ℝ := (N : ℝ) * (volume (ball (0 : E) 1)).toReal
  have hcN : 0 < cN := radial_volume_const_pos hN
  constructor
  · intro heig
    have hne_w : ∃ r ∈ Icc R Rbar, w r ≠ 0 := by
      by_contra hall
      push Not at hall
      have hw'_zero : ∀ r ∈ Icc R Rbar, w' r = 0 := fun r hr ↦
        ((hasDerivWithinAt_const r (Icc R Rbar) (0 : ℝ)).congr (fun s hs ↦ hall s hs)
          (hall r hr)).derivWithin (hU r hr)
      have hzero_val :
          (0 : Lp ℝ p (volume.restrict (Ω : Set E))) =ᵐ[volume.restrict (Ω : Set E)] 0 :=
        Lp.coeFn_zero ℝ p _
      have hu_val0 : W1p.value u = 0 := Lp.ext <| by
        filter_upwards [value_annularRadialW1p0_ae hR hRbar hp_top hw hwR hwRbar,
          ae_restrict_mem Ω.isOpen.measurableSet, hzero_val] with x hxu hxΩ hz0
        dsimp only [u, u0]
        rw [hxu, hall ‖x‖ (Ioo_subset_Icc_self hxΩ), hz0]
        rfl
      have hzero_grad :
          (0 : Lp E p (volume.restrict (Ω : Set E))) =ᵐ[volume.restrict (Ω : Set E)] 0 :=
        Lp.coeFn_zero E p _
      have hu_grad0 : W1p.gradient u = 0 := Lp.ext <| by
        filter_upwards [gradient_annularRadialW1p0_ae hR hRbar hp_top hw hwR hwRbar,
          ae_restrict_mem Ω.isOpen.measurableSet, hzero_grad] with x hxg hxΩ hz0
        dsimp only [u, u0]
        dsimp only [w'] at hw'_zero
        rw [hxg, hw'_zero ‖x‖ (Ioo_subset_Icc_self hxΩ), zero_div, zero_smul, hz0]
        rfl
      have hz_val : W1p.value (0 : W1p volume Ω p) = 0 := by
        rw [← W1p.valueL_apply, map_zero]
      have hz_grad : W1p.gradient (0 : W1p volume Ω p) = 0 := by
        rw [← W1p.gradientL_apply, map_zero]
      exact heig.2.1 (W1p.ext (hu_val0.trans hz_val.symm) (hu_grad0.trans hz_grad.symm))
    rw [isRadialODESolOn_iff, ODE.isHalfLinearWeightSolOn_iff]
    refine ⟨⟨hw.differentiableOn (by decide), ?_⟩, hwR, hwRbar, hne_w⟩
    let A : ℝ → ℝ := fun r ↦ r ^ (N - 1) * signedPower p.toReal (w' r)
    let B : ℝ → ℝ := fun r ↦ lam * r ^ (N - 1) * signedPower p.toReal (w r)
    have hA_cont : ContinuousOn A (Icc R Rbar) :=
      (continuous_pow (N - 1)).continuousOn.mul
        ((continuous_signedPower hp_gt).comp_continuousOn hw'_cont)
    have hB_cont : ContinuousOn B (Icc R Rbar) :=
      (continuousOn_const.mul (continuous_pow (N - 1)).continuousOn).mul
        ((continuous_signedPower hp_gt).comp_continuousOn hw.continuousOn)
    have hweak_1d : ∀ (η : ℝ → ℝ), ContDiffOn ℝ 1 η (Icc R Rbar) → η R = 0 → η Rbar = 0 →
        ∫ r in R..Rbar, A r * derivWithin η (Icc R Rbar) r = ∫ r in R..Rbar, B r * η r := by
      intro η hη hηR hηRbar
      let φ0 := annularRadialW1p0 N hR hRbar hp_top hη hηR hηRbar
      let φ : W1p volume Ω p := (φ0 : W1p volume Ω p)
      have hpair := heig.2.2 φ0
      have hlhs_int : TauCeti.PDE.pLaplacePairing u φ =
          cN * ∫ r in R..Rbar, A r * derivWithin η (Icc R Rbar) r := by
        rw [TauCeti.PDE.pLaplacePairing_def]
        have hae : (fun x ↦ ⟪pLaplaceVec p.toReal (W1p.gradient u x), W1p.gradient φ x⟫_ℝ)
            =ᵐ[volume.restrict (Ω : Set E)]
              fun x ↦ signedPower p.toReal (w' ‖x‖) * derivWithin η (Icc R Rbar) ‖x‖ := by
          filter_upwards [gradient_annularRadialW1p0_ae hR hRbar hp_top hw hwR hwRbar,
            gradient_annularRadialW1p0_ae hR hRbar hp_top hη hηR hηRbar,
            ae_restrict_mem Ω.isOpen.measurableSet] with x hgu hgφ hxΩ
          have hx0 : x ≠ 0 := ne_zero_of_mem_annularDomain hR.le hxΩ
          have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          rw [hgu, hgφ, pLaplaceVec_radialGrad hp_gt _ hx0, real_inner_smul_left,
            real_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hnx.ne']
          dsimp only [w']
          ring
        rw [integral_congr_ae hae,
          setIntegral_annularDomain_fun_norm hN hR.le hRbar.le
            (fun r ↦ signedPower p.toReal (w' r) * derivWithin η (Icc R Rbar) r)]
        dsimp only [cN, A]
        congr 1
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        ring
      have hrhs_int : lam * ∫ x in (Ω : Set E),
          signedPower p.toReal (W1p.value u x) * W1p.value φ x =
          cN * ∫ r in R..Rbar, B r * η r := by
        have hae : (fun x ↦ signedPower p.toReal (W1p.value u x) * W1p.value φ x)
            =ᵐ[volume.restrict (Ω : Set E)]
              fun x ↦ signedPower p.toReal (w ‖x‖) * η ‖x‖ := by
          filter_upwards [value_annularRadialW1p0_ae hR hRbar hp_top hw hwR hwRbar,
            value_annularRadialW1p0_ae hR hRbar hp_top hη hηR hηRbar] with x hvu hvφ
          rw [hvu, hvφ]
        rw [integral_congr_ae hae,
          setIntegral_annularDomain_fun_norm hN hR.le hRbar.le
            (fun r ↦ signedPower p.toReal (w r) * η r),
          ← mul_assoc, mul_comm lam cN, mul_assoc, ← intervalIntegral.integral_const_mul]
        dsimp only [cN, B]
        congr 1
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        ring
      rw [hlhs_int, hrhs_int] at hpair
      exact mul_left_cancel₀ hcN.ne' hpair
    let F : ℝ → ℝ := fun r ↦ ∫ s in R..r, B s
    let G : ℝ → ℝ := fun r ↦ A r + F r
    have hF_deriv : ∀ r ∈ Icc R Rbar, HasDerivWithinAt F (B r) (Icc R Rbar) r :=
      fun r hr ↦ hasDerivWithinAt_primitive_Icc hRbar hB_cont hr
    have hF_cont : ContinuousOn F (Icc R Rbar) := fun r hr ↦ (hF_deriv r hr).continuousWithinAt
    have hG_cont : ContinuousOn G (Icc R Rbar) := hA_cont.add hF_cont
    have hG_orth : ∀ (η : ℝ → ℝ), ContDiffOn ℝ 1 η (Icc R Rbar) → η R = 0 → η Rbar = 0 →
        ∫ r in R..Rbar, G r * derivWithin η (Icc R Rbar) r = 0 := by
      intro η hη hηR hηRbar
      let η' : ℝ → ℝ := derivWithin η (Icc R Rbar)
      have hη'_cont : ContinuousOn η' (Icc R Rbar) := hη.continuousOn_derivWithin hU le_rfl
      have hprod_cont : ContinuousOn (fun r ↦ F r * η r) (Icc R Rbar) :=
        hF_cont.mul hη.continuousOn
      have hprod_deriv : ∀ r ∈ Ioo R Rbar,
          HasDerivAt (fun s ↦ F s * η s) (B r * η r + F r * η' r) r := by
        intro r hr
        have hr_icc := Ioo_subset_Icc_self hr
        have hnhds := Icc_mem_nhds hr.1 hr.2
        exact ((hF_deriv r hr_icc).hasDerivAt hnhds).mul
          (((hη.differentiableOn (by decide) r hr_icc).hasDerivWithinAt).hasDerivAt hnhds)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hRbar.le hprod_cont
        hprod_deriv (((hB_cont.mul hη.continuousOn).add
          (hF_cont.mul hη'_cont)).intervalIntegrable_of_Icc hRbar.le)
      have hftc_add : (∫ r in R..Rbar, B r * η r + F r * η' r) =
          (∫ r in R..Rbar, B r * η r) + (∫ r in R..Rbar, F r * η' r) :=
        intervalIntegral.integral_add
          ((hB_cont.mul hη.continuousOn).intervalIntegrable_of_Icc hRbar.le)
          ((hF_cont.mul hη'_cont).intervalIntegrable_of_Icc hRbar.le)
      rw [hηR, hηRbar, mul_zero, mul_zero, sub_self, hftc_add] at hftc
      have hG_split : (∫ r in R..Rbar, G r * η' r) =
          (∫ r in R..Rbar, A r * η' r) + (∫ r in R..Rbar, F r * η' r) := by
        have heq : (fun r ↦ G r * η' r) = fun r ↦ A r * η' r + F r * η' r := by
          ext r
          dsimp only [G]
          ring
        rw [heq, intervalIntegral.integral_add (f := fun r ↦ A r * η' r) (g := fun r ↦ F r * η' r)
          ((hA_cont.mul hη'_cont).intervalIntegrable_of_Icc hRbar.le)
          ((hF_cont.mul hη'_cont).intervalIntegrable_of_Icc hRbar.le)]
      linarith [hweak_1d η hη hηR hηRbar, hftc, hG_split]
    let Gbar : ℝ := (∫ s in R..Rbar, G s) / (Rbar - R)
    let η₀ : ℝ → ℝ := fun r ↦ ∫ s in R..r, (G s - Gbar)
    have hGm_cont : ContinuousOn (fun s ↦ G s - Gbar) (Icc R Rbar) :=
      hG_cont.sub continuousOn_const
    have hη₀_deriv : ∀ r ∈ Icc R Rbar, HasDerivWithinAt η₀ (G r - Gbar) (Icc R Rbar) r :=
      fun r hr ↦ hasDerivWithinAt_primitive_Icc hRbar hGm_cont hr
    have hη₀'_eq : ∀ r ∈ Icc R Rbar, derivWithin η₀ (Icc R Rbar) r = G r - Gbar :=
      fun r hr ↦ (hη₀_deriv r hr).derivWithin (hU r hr)
    have hη₀_c1 : ContDiffOn ℝ 1 η₀ (Icc R Rbar) :=
      (contDiffOn_one_iff_derivWithin hU).mpr
        ⟨fun r hr ↦ (hη₀_deriv r hr).differentiableWithinAt, hGm_cont.congr hη₀'_eq⟩
    have hη₀_R : η₀ R = 0 := intervalIntegral.integral_same
    have hη₀_Rbar : η₀ Rbar = 0 := by
      dsimp only [η₀, Gbar]
      rw [intervalIntegral.integral_sub (hG_cont.intervalIntegrable_of_Icc hRbar.le)
        (continuousOn_const.intervalIntegrable_of_Icc hRbar.le),
        intervalIntegral.integral_const,
        smul_eq_mul, mul_div_cancel₀ _ (sub_ne_zero.mpr hRbar.ne'), sub_self]
    have horth₀ := hG_orth η₀ hη₀_c1 hη₀_R hη₀_Rbar
    have hbar_orth : ∫ r in R..Rbar, Gbar * (G r - Gbar) = 0 := by
      rw [intervalIntegral.integral_const_mul]
      change Gbar * η₀ Rbar = 0
      rw [hη₀_Rbar, mul_zero]
    have hsq_zero : ∫ r in R..Rbar, (G r - Gbar) ^ 2 = 0 := by
      have hcongr : EqOn (fun r ↦ (G r - Gbar) ^ 2)
          (fun r ↦ G r * derivWithin η₀ (Icc R Rbar) r - Gbar * (G r - Gbar)) (uIcc R Rbar) := by
        intro r hr
        rw [uIcc_of_le hRbar.le] at hr
        dsimp only
        rw [hη₀'_eq r hr]
        ring
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_sub
          (f := fun r ↦ G r * derivWithin η₀ (Icc R Rbar) r)
          (g := fun r ↦ Gbar * (G r - Gbar))
          ((hG_cont.mul (hGm_cont.congr hη₀'_eq)).intervalIntegrable_of_Icc hRbar.le)
          ((continuousOn_const.mul hGm_cont).intervalIntegrable_of_Icc hRbar.le),
        horth₀, hbar_orth, sub_zero]
    have hG_eq_bar : ∀ r ∈ Icc R Rbar, G r = Gbar := by
      have h0 := eq_zero_on_Icc_of_intervalIntegral_eq_zero hRbar (hGm_cont.pow 2)
        (fun _ _ ↦ sq_nonneg _) hsq_zero
      exact fun r hr ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h0 r hr))
    intro r hr
    have hA_eq : EqOn A (fun s ↦ Gbar - F s) (Icc R Rbar) := fun s hs ↦ by
      have hsG := hG_eq_bar s hs
      dsimp only [G] at hsG
      linarith
    have hd_rhs : HasDerivWithinAt (fun s ↦ Gbar - F s) (-lam * r ^ (N - 1) *
        signedPower p.toReal (w r)) (Icc R Rbar) r := by
      refine ((hasDerivWithinAt_const r (Icc R Rbar) Gbar).sub (hF_deriv r hr)).congr_deriv ?_
      dsimp only [B]
      ring
    exact hd_rhs.congr hA_eq (hA_eq hr)
  · intro hode
    refine ⟨u0.2, ?_, ?_⟩
    · intro hu0
      have hz_val : W1p.value (0 : W1p volume Ω p) = 0 := by
        rw [← W1p.valueL_apply, map_zero]
      have hzero_val :
          (0 : Lp ℝ p (volume.restrict (Ω : Set E))) =ᵐ[volume.restrict (Ω : Set E)] 0 :=
        Lp.coeFn_zero ℝ p _
      have hae_val0 : (fun x : E ↦ |w ‖x‖| ^ p.toReal) =ᵐ[volume.restrict (Ω : Set E)] 0 := by
        filter_upwards [value_annularRadialW1p0_ae hR hRbar hp_top hw hwR hwRbar,
          hzero_val] with x hxu hz0
        have hv0 : W1p.value u x = 0 := by
          dsimp only [u, u0]
          rw [hu0, hz_val, hz0]
          rfl
        rw [hxu] at hv0
        simp [hv0, Real.zero_rpow hp_pos.ne']
      have hint0 : ∫ x in (Ω : Set E), |w ‖x‖| ^ p.toReal = 0 := integral_eq_zero_of_ae hae_val0
      rw [setIntegral_annularDomain_fun_norm hN hR.le hRbar.le (fun r ↦ |w r| ^ p.toReal)] at hint0
      have hint1d : ∫ r in R..Rbar, r ^ (N - 1) * |w r| ^ p.toReal = 0 :=
        (mul_eq_zero.mp hint0).resolve_left hcN.ne'
      have hcont_nn : ContinuousOn (fun r ↦ r ^ (N - 1) * |w r| ^ p.toReal) (Icc R Rbar) :=
        (continuous_pow (N - 1)).continuousOn.mul
          (hw.continuousOn.abs.rpow_const fun _ _ ↦ Or.inr hp_pos.le)
      have hzero_icc := eq_zero_on_Icc_of_intervalIntegral_eq_zero hRbar hcont_nn
        (fun r hr ↦ mul_nonneg (pow_nonneg (hR.trans_le hr.1).le _)
          (Real.rpow_nonneg (abs_nonneg _) _))
        hint1d
      obtain ⟨r₀, hr₀, hwr₀⟩ := hode.2.2.2
      have hpos₀ : 0 < r₀ ^ (N - 1) * |w r₀| ^ p.toReal :=
        mul_pos (pow_pos (hR.trans_le hr₀.1) _) (Real.rpow_pos_of_pos (abs_pos.mpr hwr₀) _)
      linarith [hzero_icc r₀ hr₀]
    · intro φ
      let S : Set (W1p volume Ω p) :=
        {v | TauCeti.PDE.pLaplacePairingL hp1 hp_top u v =
          annularPLaplaceRhsW1pL hp1 hp_top lam u v}
      have hS_closed : IsClosed S :=
        isClosed_eq (TauCeti.PDE.pLaplacePairingL hp1 hp_top u).continuous
          (annularPLaplaceRhsW1pL hp1 hp_top lam u).continuous
      have hS_test : ∀ ψ : 𝓓(Ω, ℝ), W1p.ofTestFunctionₗ volume Ω p ψ ∈ S := by
        intro ψ
        dsimp only [S, Set.mem_ofPred_eq]
        rw [TauCeti.PDE.pLaplacePairingL_apply, annularPLaplaceRhsW1pL_apply]
        exact weakAnnularPLaplace_test_of_isRadialODESolOn hN hR hRbar hp1 hp_top hw hwR hwRbar
          hode ψ
      have hmemS := TauCeti.w1p0Submodule_subset_of_isClosed hS_closed hS_test φ.2
      dsimp only [S, Set.mem_ofPred_eq, u, u0] at hmemS
      rw [TauCeti.PDE.pLaplacePairingL_apply, annularPLaplaceRhsW1pL_apply] at hmemS
      exact hmemS

end RadialPDEODEEquivalence

/-! ### Section 4: Classical Dirichlet Laplacian Case $p = 2$ -/

section ClassicalLaplacianCase

/-- Classical Dirichlet Laplacian eigenvalue problem (Eq. (1.2)) on $\Omega_{R,\overline{R}}$:
$u \in C(\overline{\Omega_{R,\overline{R}}}) \cap C^2(\Omega_{R,\overline{R}})$, $u = 0$ on
$\partial\Omega_{R,\overline{R}}$, $u$ is not identically zero on $\Omega_{R,\overline{R}}$, and
$-\Delta u(x) = \lambda\,u(x)$ for all $x \in \Omega_{R,\overline{R}}$. -/
def IsClassicalAnnularLaplaceEigenpair (N : ℕ) (R Rbar lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContinuousOn u (closure (annularDomain N R Rbar)) ∧
    ContDiffOn ℝ 2 u (annularDomain N R Rbar) ∧
    (∀ x ∈ frontier (annularDomain N R Rbar), u x = 0) ∧
    (∃ x ∈ annularDomain N R Rbar, u x ≠ 0) ∧
    ∀ x ∈ annularDomain N R Rbar, -Δ u x = lam * u x

/-- Definitional unfolding of `IsClassicalAnnularLaplaceEigenpair`. -/
theorem isClassicalAnnularLaplaceEigenpair_def (N : ℕ) (R Rbar lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsClassicalAnnularLaplaceEigenpair N R Rbar lam u =
      (ContinuousOn u (closure (annularDomain N R Rbar)) ∧
        ContDiffOn ℝ 2 u (annularDomain N R Rbar) ∧
        (∀ x ∈ frontier (annularDomain N R Rbar), u x = 0) ∧
        (∃ x ∈ annularDomain N R Rbar, u x ≠ 0) ∧
        ∀ x ∈ annularDomain N R Rbar, -Δ u x = lam * u x) := by
  rfl

/-- Characterization of `IsClassicalAnnularLaplaceEigenpair`. -/
@[simp, grind =]
theorem isClassicalAnnularLaplaceEigenpair_iff {N : ℕ} {R Rbar lam : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsClassicalAnnularLaplaceEigenpair N R Rbar lam u ↔
      ContinuousOn u (closure (annularDomain N R Rbar)) ∧
        ContDiffOn ℝ 2 u (annularDomain N R Rbar) ∧
        (∀ x ∈ frontier (annularDomain N R Rbar), u x = 0) ∧
        (∃ x ∈ annularDomain N R Rbar, u x ≠ 0) ∧
        ∀ x ∈ annularDomain N R Rbar, -Δ u x = lam * u x :=
  Iff.rfl

private lemma smul_unit_mem_frontier_annularDomain_left {N : ℕ} {R Rbar : ℝ}
    (hR : 0 ≤ R) (hRbar : R < Rbar) {e : EuclideanSpace ℝ (Fin N)} (he : ‖e‖ = 1) :
    R • e ∈ frontier (annularDomain N R Rbar : Set (EuclideanSpace ℝ (Fin N))) := by
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (ε / 2) ((Rbar - R) / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hRbar))
    have hδ_lt_eps : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hδ_lt_gap : δ < Rbar - R := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hRbar))
    refine ⟨(R + δ) • e, ?_, ?_⟩
    · change (R + δ) • e ∈ annularDomain N R Rbar
      rw [mem_annularDomain_iff, norm_smul, Real.norm_of_nonneg (by linarith), he, mul_one]
      exact ⟨by linarith, by linarith⟩
    · rw [dist_eq_norm, ← sub_smul, sub_add_cancel_left, neg_smul, norm_neg, norm_smul,
        Real.norm_of_nonneg hδ.le, he, mul_one]
      exact hδ_lt_eps
  · rw [(annularDomain N R Rbar).isOpen.interior_eq]
    change R • e ∉ annularDomain N R Rbar
    rw [mem_annularDomain_iff, norm_smul, Real.norm_of_nonneg hR, he, mul_one]
    exact fun h ↦ lt_irrefl R h.1

private lemma smul_unit_mem_frontier_annularDomain_right {N : ℕ} {R Rbar : ℝ}
    (hR : 0 ≤ R) (hRbar : R < Rbar) {e : EuclideanSpace ℝ (Fin N)} (he : ‖e‖ = 1) :
    Rbar • e ∈ frontier (annularDomain N R Rbar : Set (EuclideanSpace ℝ (Fin N))) := by
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (ε / 2) ((Rbar - R) / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hRbar))
    have hδ_lt_eps : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hδ_lt_gap : δ < Rbar - R := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hRbar))
    refine ⟨(Rbar - δ) • e, ?_, ?_⟩
    · change (Rbar - δ) • e ∈ annularDomain N R Rbar
      rw [mem_annularDomain_iff, norm_smul, Real.norm_of_nonneg (by linarith), he, mul_one]
      exact ⟨by linarith, by linarith⟩
    · rw [dist_eq_norm, ← sub_smul, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hδ.le,
        he, mul_one]
      exact hδ_lt_eps
  · rw [(annularDomain N R Rbar).isOpen.interior_eq]
    change Rbar • e ∉ annularDomain N R Rbar
    rw [mem_annularDomain_iff, norm_smul, Real.norm_of_nonneg (hR.trans hRbar.le), he, mul_one]
    exact fun h ↦ lt_irrefl Rbar h.2

private lemma laplacian_comp_norm_annular {N : ℕ} {R Rbar : ℝ} (hR : 0 < R)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Icc R Rbar))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ annularDomain N R Rbar) :
    Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ w ‖y‖) x =
      derivWithin (derivWithin w (Icc R Rbar)) (Icc R Rbar) ‖x‖ +
        ((N : ℝ) - 1) / ‖x‖ * derivWithin w (Icc R Rbar) ‖x‖ := by
  have hx0 : x ≠ 0 := ne_zero_of_mem_annularDomain hR.le hx
  have hr_ioo : ‖x‖ ∈ Ioo R Rbar := hx
  have hw_at : ContDiffAt ℝ 2 w ‖x‖ :=
    (hw.mono Ioo_subset_Icc_self).contDiffAt (Ioo_mem_nhds hr_ioo.1 hr_ioo.2)
  have hlap := hw_at.laplacian_comp_norm hx0
  rw [finrank_euclideanSpace_fin] at hlap
  have hd1_ev : deriv w =ᶠ[𝓝 ‖x‖] derivWithin w (Icc R Rbar) := by
    filter_upwards [Ioo_mem_nhds hr_ioo.1 hr_ioo.2] with r hr
    exact (derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)).symm
  have hd1 : deriv w ‖x‖ = derivWithin w (Icc R Rbar) ‖x‖ := hd1_ev.eq_of_nhds
  have hd2 : deriv (deriv w) ‖x‖ = derivWithin (derivWithin w (Icc R Rbar)) (Icc R Rbar) ‖x‖ := by
    rw [hd1_ev.deriv_eq, derivWithin_of_mem_nhds (Icc_mem_nhds hr_ioo.1 hr_ioo.2)]
  rw [hlap, hd1, hd2]
  ring

/-- **Classical $p = 2$ PDE–ODE equivalence (Eq. (1.2) $\leftrightarrow$
`ODE.IsRadialLinearDirichletSolOn`)**: for $N \ge 1$, $0 < R < \overline{R}$, and
$w \in C^2([R, \overline{R}])$, the radial function $x \mapsto w(\|x\|)$ is a classical
Dirichlet Laplacian eigenpair on $\Omega_{R,\overline{R}}$ with eigenvalue $\lambda$ if and only if
$w$ solves the radial linear Dirichlet ODE $w'' + \frac{N-1}{r} w' = -\lambda w$ on
$[R, \overline{R}]$ with $w(R) = w(\overline{R}) = 0$. -/
theorem isClassicalAnnularLaplaceEigenpair_comp_norm_iff
    {N : ℕ} (hN : 1 ≤ N) {R Rbar lam : ℝ} (hR : 0 < R) (hRbar : R < Rbar)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Icc R Rbar)) :
    IsClassicalAnnularLaplaceEigenpair N R Rbar lam
        (fun x : EuclideanSpace ℝ (Fin N) ↦ w ‖x‖) ↔
      ODE.IsRadialLinearDirichletSolOn N 0 R Rbar lam w := by
  let E := EuclideanSpace ℝ (Fin N)
  let Ω := annularDomain N R Rbar
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hcont_cl : ContinuousOn (fun x : E ↦ w ‖x‖) (closure (Ω : Set E)) :=
    hw.continuousOn.comp continuous_norm.continuousOn fun _ hx ↦
      closure_annularDomain_subset N R Rbar hx
  have hcd2_Ω : ContDiffOn ℝ 2 (fun x : E ↦ w ‖x‖) (Ω : Set E) := by
    intro x hx
    have hx0 : x ≠ 0 := ne_zero_of_mem_annularDomain hR.le hx
    have hw_at : ContDiffAt ℝ 2 w ‖x‖ :=
      (hw.mono Ioo_subset_Icc_self).contDiffAt (Ioo_mem_nhds hx.1 hx.2)
    exact (hw_at.comp x (contDiffAt_norm ℝ hx0)).contDiffWithinAt
  have hU : UniqueDiffOn ℝ (Icc R Rbar) := uniqueDiffOn_Icc hRbar
  constructor
  · rintro ⟨_, _, hfront, ⟨x₀, hx₀, hwx₀⟩, hpde⟩
    have hwR : w R = 0 := by
      have h0 := hfront (R • e₀) (smul_unit_mem_frontier_annularDomain_left hR.le hRbar he₀)
      dsimp only at h0
      rwa [norm_smul, Real.norm_of_nonneg hR.le, he₀, mul_one] at h0
    have hwRbar : w Rbar = 0 := by
      have h0 := hfront (Rbar • e₀) (smul_unit_mem_frontier_annularDomain_right hR.le hRbar he₀)
      dsimp only at h0
      rwa [norm_smul, Real.norm_of_nonneg (hR.trans hRbar).le, he₀, mul_one] at h0
    refine ⟨hw, hwR, hwRbar, ⟨‖x₀‖, Ioo_subset_Icc_self hx₀, hwx₀⟩, ?_⟩
    have hode_ioo : EqOn
        (fun r ↦ derivWithin (derivWithin w (Icc R Rbar)) (Icc R Rbar) r +
          ((N : ℝ) - 1) / r * derivWithin w (Icc R Rbar) r - 0 / r ^ 2 * w r)
        (fun r ↦ -lam * w r) (Ioo R Rbar) := by
      intro r hr
      have hr_pos : 0 < r := hR.trans hr.1
      have hmemΩ : r • e₀ ∈ Ω := by
        rw [mem_annularDomain_iff, norm_smul, Real.norm_of_nonneg hr_pos.le, he₀, mul_one]
        exact hr
      have hpde_r := hpde (r • e₀) hmemΩ
      dsimp only at hpde_r
      rw [laplacian_comp_norm_annular hR hw hmemΩ, norm_smul,
        Real.norm_of_nonneg hr_pos.le, he₀, mul_one] at hpde_r
      dsimp only
      linarith [show (0 : ℝ) / r ^ 2 * w r = 0 by ring]
    have hw1_cont : ContinuousOn (derivWithin w (Icc R Rbar)) (Icc R Rbar) :=
      hw.continuousOn_derivWithin hU (by decide)
    have hw2_cont : ContinuousOn (derivWithin (derivWithin w (Icc R Rbar)) (Icc R Rbar))
        (Icc R Rbar) :=
      (hw.derivWithin hU (by decide)).continuousOn_derivWithin hU le_rfl
    have hlhs_cont : ContinuousOn
        (fun r ↦ derivWithin (derivWithin w (Icc R Rbar)) (Icc R Rbar) r +
          ((N : ℝ) - 1) / r * derivWithin w (Icc R Rbar) r - 0 / r ^ 2 * w r) (Icc R Rbar) := by
      refine (hw2_cont.add ((continuousOn_const.div continuous_id.continuousOn
        fun r (hr : r ∈ Icc R Rbar) ↦ (hR.trans_le hr.1).ne').mul hw1_cont)).sub ?_
      exact (continuousOn_const.div (continuous_id.pow 2).continuousOn
        fun r (hr : r ∈ Icc R Rbar) ↦ pow_ne_zero 2 (hR.trans_le hr.1).ne').mul hw.continuousOn
    have hrhs_cont : ContinuousOn (fun r ↦ -lam * w r) (Icc R Rbar) :=
      continuousOn_const.mul hw.continuousOn
    exact (hode_ioo.of_subset_closure hlhs_cont hrhs_cont Ioo_subset_Icc_self
      (by rw [closure_Ioo hRbar.ne]))
  · rintro ⟨_, hwR, hwRbar, ⟨r₀, hr₀, hwr₀⟩, hode⟩
    refine ⟨hcont_cl, hcd2_Ω, ?_, ?_, ?_⟩
    · intro x hx
      dsimp only
      rcases frontier_annularDomain_subset N R Rbar hx with h1 | h2
      · rw [h1, hwR]
      · rw [h2, hwRbar]
    · have hr₀_ne_R : r₀ ≠ R := fun h ↦ hwr₀ (h ▸ hwR)
      have hr₀_ne_Rbar : r₀ ≠ Rbar := fun h ↦ hwr₀ (h ▸ hwRbar)
      have hr₀_ioo : r₀ ∈ Ioo R Rbar :=
        ⟨lt_of_le_of_ne hr₀.1 hr₀_ne_R.symm, lt_of_le_of_ne hr₀.2 hr₀_ne_Rbar⟩
      have hr₀_pos : 0 < r₀ := hR.trans hr₀_ioo.1
      refine ⟨r₀ • e₀, ?_, ?_⟩
      · rw [mem_annularDomain_iff, norm_smul, Real.norm_of_nonneg hr₀_pos.le, he₀, mul_one]
        exact hr₀_ioo
      · dsimp only
        rwa [norm_smul, Real.norm_of_nonneg hr₀_pos.le, he₀, mul_one]
    · intro x hx
      rw [laplacian_comp_norm_annular hR hw hx]
      have hode_x := hode ‖x‖ (Ioo_subset_Icc_self hx)
      dsimp only at hode_x ⊢
      linarith [show (0 : ℝ) / ‖x‖ ^ 2 * w ‖x‖ = 0 by ring]

/-- Equivalence between the linear radial Dirichlet ODE (`ODE.IsRadialLinearDirichletSolOn N 0`)
and the $p = 2$ weighted half-linear radial ODE (`IsRadialODESolOn N 2`) for
$w \in C^2([R, \overline{R}])$ ($N \ge 1$, $0 < R < \overline{R}$). -/
theorem isRadialLinearDirichletSolOn_zero_iff_isRadialODESolOn
    {N : ℕ} (hN : 1 ≤ N) {R Rbar lam : ℝ} (hR : 0 < R) (hRbar : R < Rbar)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Icc R Rbar)) :
    ODE.IsRadialLinearDirichletSolOn N 0 R Rbar lam w ↔
      IsRadialODESolOn N 2 R Rbar lam w := by
  have hU : UniqueDiffOn ℝ (Icc R Rbar) := uniqueDiffOn_Icc hRbar
  have hw1 : DifferentiableOn ℝ w (Icc R Rbar) := hw.differentiableOn (by decide)
  have hw' : DifferentiableOn ℝ (derivWithin w (Icc R Rbar)) (Icc R Rbar) :=
    (hw.derivWithin hU (m := 1) (by norm_num)).differentiableOn (by decide)
  rw [ODE.isRadialLinearDirichletSolOn_iff, isRadialODESolOn_iff, ODE.isHalfLinearWeightSolOn_iff]
  simp only [signedPower_two]
  refine ⟨fun ⟨_, hwR, hwRbar, hne, hode⟩ ↦ ⟨⟨hw1, ?_⟩, hwR, hwRbar, hne⟩,
    fun ⟨⟨_, hflux⟩, hwR, hwRbar, hne⟩ ↦ ⟨hw, hwR, hwRbar, hne, ?_⟩⟩
  · intro r hr
    have hr_pos : 0 < r := hR.trans_le hr.1
    have hpow_d : HasDerivWithinAt (fun s : ℝ ↦ s ^ (N - 1))
        (((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1)) (Icc R Rbar) r :=
      (hasDerivAt_pow (N - 1) r).hasDerivWithinAt
    refine (hpow_d.mul (hw' r hr).hasDerivWithinAt).congr_deriv ?_
    have hcoeff : ((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1) = r ^ (N - 1) * (((N : ℝ) - 1) / r) := by
      rcases eq_or_lt_of_le hN with rfl | hN2
      · simp
      · have hN1 : 1 ≤ N - 1 := by omega
        have hpow_split : r ^ (N - 1) = r ^ (N - 1 - 1) * r := by
          conv_lhs => rw [← Nat.sub_add_cancel hN1, pow_succ]
        rw [Nat.cast_sub hN, Nat.cast_one, hpow_split]
        field_simp [hr_pos.ne']
    have hode_r := hode r hr
    rw [hcoeff]
    calc r ^ (N - 1) * (((N : ℝ) - 1) / r) * derivWithin w (Icc R Rbar) r +
          r ^ (N - 1) * derivWithin (derivWithin w (Icc R Rbar)) (Icc R Rbar) r
        = r ^ (N - 1) * (derivWithin (derivWithin w (Icc R Rbar)) (Icc R Rbar) r +
            ((N : ℝ) - 1) / r * derivWithin w (Icc R Rbar) r - 0 / r ^ 2 * w r) := by ring
      _ = r ^ (N - 1) * (-lam * w r) := by rw [hode_r]
      _ = -lam * r ^ (N - 1) * w r := by ring
  · intro r hr
    have hr_pos : 0 < r := hR.trans_le hr.1
    have hpow_d : HasDerivWithinAt (fun s : ℝ ↦ s ^ (N - 1))
        (((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1)) (Icc R Rbar) r :=
      (hasDerivAt_pow (N - 1) r).hasDerivWithinAt
    have hprod := hpow_d.mul (hw' r hr).hasDerivWithinAt
    have huniq := (hprod.derivWithin (hU r hr)).symm.trans ((hflux r hr).derivWithin (hU r hr))
    have hcoeff : ((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1) = r ^ (N - 1) * (((N : ℝ) - 1) / r) := by
      rcases eq_or_lt_of_le hN with rfl | hN2
      · simp
      · have hN1 : 1 ≤ N - 1 := by omega
        have hpow_split : r ^ (N - 1) = r ^ (N - 1 - 1) * r := by
          conv_lhs => rw [← Nat.sub_add_cancel hN1, pow_succ]
        rw [Nat.cast_sub hN, Nat.cast_one, hpow_split]
        field_simp [hr_pos.ne']
    rw [hcoeff] at huniq
    have hmul : r ^ (N - 1) * (derivWithin (derivWithin w (Icc R Rbar)) (Icc R Rbar) r +
        ((N : ℝ) - 1) / r * derivWithin w (Icc R Rbar) r - 0 / r ^ 2 * w r + lam * w r) = 0 := by
      linear_combination huniq
    linarith [(mul_eq_zero.mp hmul).resolve_left (pow_ne_zero (N - 1) hr_pos.ne')]

/-- **Combined $p = 2$ classical PDE–ODE equivalence**: for $N \ge 1$, $0 < R < \overline{R}$,
and $w \in C^2([R, \overline{R}])$, the radial lift `x ↦ w ‖x‖` is a classical annular
Dirichlet Laplacian eigenpair with eigenvalue `lam` iff `IsRadialODESolOn N 2 R Rbar lam w`. -/
theorem isClassicalAnnularLaplaceEigenpair_comp_norm_iff_isRadialODESolOn
    {N : ℕ} (hN : 1 ≤ N) {R Rbar lam : ℝ} (hR : 0 < R) (hRbar : R < Rbar)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Icc R Rbar)) :
    IsClassicalAnnularLaplaceEigenpair N R Rbar lam
        (fun x : EuclideanSpace ℝ (Fin N) ↦ w ‖x‖) ↔
      IsRadialODESolOn N 2 R Rbar lam w :=
  (isClassicalAnnularLaplaceEigenpair_comp_norm_iff hN hR hRbar hw).trans
    (isRadialLinearDirichletSolOn_zero_iff_isRadialODESolOn hN hR hRbar hw)

end ClassicalLaplacianCase

end Papers.arxiv_1705_05182

end
