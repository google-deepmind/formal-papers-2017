module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wanwan Wang, "Existence and nonexistence of
solutions to Choquard equations", arXiv:1706.00706v1, https://arxiv.org/abs/1706.00706v1.
Original paper copyright (c) 2017 Wanwan Wang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Papers.arxiv_1706_00706.Defs
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin

/-!
# Local $H^2_{\mathrm{loc}}$ Regularity and Truncated Virial Identity for Choquard Equations

This module develops the local second-order Sobolev framework $H^2_{\mathrm{loc}}(\mathbb{R}^N)$,
interior $L^2_{\mathrm{loc}}$ regularity of the Choquard nonlinearity and its Riesz-power summands,
and the exact finite-scale virial multiplier identity together with its $\lambda \to 0^+$ left-hand
side limit for weak solutions of the two-exponent Choquard equation
$$
  -\Delta u + u = q (I_\alpha * |u|^p) |u|^{q - 2} u + p (I_\alpha * |u|^q) |u|^{p - 2} u
  \quad \text{in } \mathbb{R}^N.
$$

## Main declarations

* `Papers.arxiv_1706_00706.IsChoquardLocH2`: local $H^2_{\mathrm{loc}}(\mathbb{R}^N)$ regularity
  predicate
  requiring $u|_{B_R(0)}$ to lift to $W^{2,2}(B_R(0))$ on every ball $B_R(0)$ ($R > 0$), together
  with `isChoquardLocH2_zero`, `IsChoquardLocH2.smul`, `IsChoquardLocH2.add`,
  `isChoquardLocH2_of_contDiff_hasCompactSupport`, `exists_ne_zero_isChoquardLocH2`, and coordinate
  weak derivative extraction `IsChoquardLocH2.exists_ball_coord_derivs`.
* `Papers.arxiv_1706_00706.memLp_choquardNonlinearity_ball_of_locH2`,
  `Papers.arxiv_1706_00706.memLp_rieszConv_rpow_ball_of_locH2`: local $L^2(B_R(0))$ membership of
  `choquardNonlinearity` and of each individual Riesz-power summand for weak solutions in
  `IsChoquardLocH2`.
* `Papers.arxiv_1706_00706.choquardVirialCutoff`: smooth compactly supported radial virial cutoff
  $\varphi_\lambda(x) = \varphi_0(\lambda x)$ with pointwise bounds, support control, and uniform
  scale-invariant bound $\|x\| \|\nabla \varphi_\lambda(x)\| \le C$.
* `Papers.arxiv_1706_00706.choquard_virial_cutoff_identity`,
  `Papers.arxiv_1706_00706.tendsto_choquard_virial_lhs`,
  `Papers.arxiv_1706_00706.tendsto_choquard_virial_rhs`: exact finite-scale virial identity tested
  against
  $v_\lambda(x) = \varphi_\lambda(x) \langle x, \nabla u(x) \rangle$ and its $\lambda \to 0^+$
  limits.

## Source correspondence

From `main.tex` (`arXiv:1706.00706v1`):

* Lemma 4.1, Theorem 1.2: `IsChoquardLocH2`,
  `isChoquardLocH2_of_contDiff_hasCompactSupport`, `IsChoquardLocH2.exists_ball_coord_derivs`,
  `memLp_choquardNonlinearity_ball_of_locH2`, `memLp_rieszConv_rpow_ball_of_locH2` (formalizing the
  vector-valued second-order Sobolev condition written
  $|\nabla u| \in H^1_{\mathrm{loc}}(\mathbb{R}^N)$ in `main.tex` lines 253 and 418 and used in
  line 438 to differentiate $v_\lambda$ componentwise).
* Eq. (4.2): `choquardVirialCutoff`, `choquard_virial_cutoff_identity`,
  `tendsto_choquard_virial_lhs`, `tendsto_choquard_virial_rhs`.

## Formalization Notes

Statement discrepancy / formalization note on Eq. (4.2) (`arXiv:1706.00706v1`, Section 4): at
finite cutoff scale $\lambda > 0$, expanding
$\int_{\mathbb{R}^N} \nabla u \cdot \nabla(\varphi(\lambda x) x \cdot \nabla u)\,dx$ produces the
additional annulus cross term
$\int_{\mathbb{R}^N} (\nabla(\varphi(\lambda x)) \cdot \nabla u)(x \cdot \nabla u)\,dx$ supported
in $\{1 \le \lambda \|x\| \le 2\}$, which is omitted in the intermediate finite-$\lambda$ display
of `main.tex` line 440. Including this cross term makes `choquard_virial_cutoff_identity` exact for
every $\lambda > 0$, while the cross term converges to $0$ as $\lambda \to 0^+$ by dominated
convergence, leaving the $\lambda \to 0^+$ limit in `tendsto_choquard_virial_lhs` unchanged.
-/

public section

noncomputable section

namespace Papers.arxiv_1706_00706

open TauCeti Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Module Set
open TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### 1. Local $H^2_{\mathrm{loc}}(\mathbb{R}^N)$ regularity and ball coordinate derivatives -/

section LocH2

/-- Local second-order Sobolev regularity predicate $u \in H^2_{\mathrm{loc}}(\mathbb{R}^N)$ for
$u \in H^1(\mathbb{R}^N)$: on every open ball $B_R(0)$ of radius $R > 0$, the restriction of $u$
lifts to an element of $W^{2,2}(B_R(0))$. -/
def IsChoquardLocH2 {N : ℕ} (u : ChoquardH1 N) : Prop :=
  ∀ R : ℝ, 0 < R →
    ∃ U : Wkp volume ⟨Metric.ball (0 : ℝ^[N]) R, Metric.isOpen_ball⟩ 2 2,
      Wkp.lowerOrder 1 U = W1p.restrictL le_top u

/-- Definitional formula for `Papers.arxiv_1706_00706.IsChoquardLocH2`. -/
theorem isChoquardLocH2_def {N : ℕ} (u : ChoquardH1 N) :
    IsChoquardLocH2 u =
      (∀ R : ℝ, 0 < R →
        ∃ U : Wkp volume ⟨Metric.ball (0 : ℝ^[N]) R, Metric.isOpen_ball⟩ 2 2,
          Wkp.lowerOrder 1 U = W1p.restrictL le_top u) := by
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_1706_00706.IsChoquardLocH2`. -/
@[simp, grind =]
theorem isChoquardLocH2_iff {N : ℕ} {u : ChoquardH1 N} :
    IsChoquardLocH2 u ↔
      ∀ R : ℝ, 0 < R →
        ∃ U : Wkp volume ⟨Metric.ball (0 : ℝ^[N]) R, Metric.isOpen_ball⟩ 2 2,
          Wkp.lowerOrder 1 U = W1p.restrictL le_top u := by
  rfl

/-- The zero profile $0 \in H^1(\mathbb{R}^N)$ satisfies `IsChoquardLocH2`. -/
theorem isChoquardLocH2_zero {N : ℕ} : IsChoquardLocH2 (0 : ChoquardH1 N) := by
  intro R _
  refine ⟨0, ?_⟩
  rw [← Wkp.lowerOrderL_apply, map_zero, map_zero]
  rfl

/-- Scalar multiples preserve `IsChoquardLocH2`. -/
theorem IsChoquardLocH2.smul {N : ℕ} {u : ChoquardH1 N} (hu : IsChoquardLocH2 u) (c : ℝ) :
    IsChoquardLocH2 (c • u) := by
  intro R hR
  obtain ⟨U, hU⟩ := hu R hR
  refine ⟨c • U, ?_⟩
  rw [← Wkp.lowerOrderL_apply, map_smul, Wkp.lowerOrderL_apply, hU, map_smul]
  rfl

/-- Addition preserves `IsChoquardLocH2`. -/
theorem IsChoquardLocH2.add {N : ℕ} {u v : ChoquardH1 N}
    (hu : IsChoquardLocH2 u) (hv : IsChoquardLocH2 v) :
    IsChoquardLocH2 (u + v) := by
  intro R hR
  obtain ⟨U, hU⟩ := hu R hR
  obtain ⟨V, hV⟩ := hv R hR
  refine ⟨U + V, ?_⟩
  rw [← Wkp.lowerOrderL_apply, map_add, Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply, hU, hV,
    map_add]
  rfl

/-- Every smooth compactly supported profile embedded into $H^1(\mathbb{R}^N)$ satisfies
`IsChoquardLocH2`. -/
theorem isChoquardLocH2_of_contDiff_hasCompactSupport {N : ℕ} {f : ℝ^[N] → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    IsChoquardLocH2 (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 ⟨f, hf, hfc, subset_univ _⟩) := by
  intro R _
  let φ : 𝓓(⊤Ω[N], ℝ) := ⟨f, hf, hfc, subset_univ _⟩
  let B : Opens ℝ^[N] := ⟨ball (0 : ℝ^[N]) R, isOpen_ball⟩
  let U : Wkp volume B 2 2 :=
    Wkp.restrictL (Omega := ⊤Ω[N]) (U := B) le_top 2 (Wkp.ofTestFunctionₗ (mu := volume) 2 φ)
  refine ⟨U, ?_⟩
  have h1 : Wkp.lowerOrder 1 U =
      Wkp.restrictL (Omega := ⊤Ω[N]) (U := B) le_top 1
        (Wkp.lowerOrder 1 (Wkp.ofTestFunctionₗ (mu := volume) 2 φ)) :=
    Wkp.lowerOrder_restrictL le_top 1 _
  rw [h1, Wkp.lowerOrder_ofTestFunctionₗ 1 φ, Wkp.restrictL_one, Wkp.ofTestFunctionₗ_one]
  rfl

/-- Non-vacuity witness: for every dimension $N$, there exists a nonzero profile in
$H^1(\mathbb{R}^N)$ satisfying `IsChoquardLocH2`. -/
theorem exists_ne_zero_isChoquardLocH2 (N : ℕ) :
    ∃ u : ChoquardH1 N, u ≠ 0 ∧ IsChoquardLocH2 u := by
  let b : ContDiffBump (0 : ℝ^[N]) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : 𝓓(⊤Ω[N], ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
  let u : ChoquardH1 N := W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 φ
  refine ⟨u, ?_, isChoquardLocH2_of_contDiff_hasCompactSupport b.contDiff b.hasCompactSupport⟩
  intro hu0
  have hval0 : (W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] 0 := by
    have hz : W1p.value u = 0 := by rw [hu0, ← W1p.valueL_apply, map_zero]
    rw [hz]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
  have hvalφ : (W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] (b : ℝ^[N] → ℝ) := by
    have h1 := W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ
    simp only [Opens.coe_top, Measure.restrict_univ] at h1
    exact h1
  have hb0 : (b : ℝ^[N] → ℝ) =ᵐ[volume] 0 := hvalφ.symm.trans hval0
  refine (measure_ball_pos volume (0 : ℝ^[N]) one_pos).ne'
    (measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hb0))
  have h1 : b x = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hx)
  simp [h1]

/-- Coordinate weak partial derivatives on $B_R(0)$ extracted from `IsChoquardLocH2`: each
coordinate directional derivative $\partial_j u$ lies in $H^1(B_R(0))$ and satisfies weak Hessian
symmetry $\partial_i \partial_j u = \partial_j \partial_i u$ almost everywhere on $B_R(0)$. -/
theorem IsChoquardLocH2.exists_ball_coord_derivs {N : ℕ} {u : ChoquardH1 N}
    (hu2 : IsChoquardLocH2 u) {R : ℝ} (hR : 0 < R) :
    ∃ d : Fin N → W1p volume ⟨ball (0 : ℝ^[N]) R, isOpen_ball⟩ 2,
      (∀ j : Fin N,
        (W1p.value (d j) : ℝ^[N] → ℝ) =ᵐ[volume.restrict (ball (0 : ℝ^[N]) R)]
          fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ) ∧
      (∀ i j : Fin N,
        (fun x ↦ ⟪W1p.gradient (d j) x, EuclideanSpace.basisFun (Fin N) ℝ i⟫_ℝ)
          =ᵐ[volume.restrict (ball (0 : ℝ^[N]) R)]
        fun x ↦ ⟪W1p.gradient (d i) x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ) := by
  let B : Opens ℝ^[N] := ⟨ball (0 : ℝ^[N]) R, isOpen_ball⟩
  obtain ⟨U, hU⟩ := hu2 R hR
  let e : Fin N → ℝ^[N] := fun j ↦ EuclideanSpace.basisFun (Fin N) ℝ j
  have hraw : ∀ j : Fin N, ∃ d : W1p volume B 2,
      HasWeakLineDerivOn volume B (Wkp.value 2 U) (W1p.value d) (e j) ∧
      ∀ w, (fun x ↦ ⟪W1p.gradient d x, w⟫_ℝ) =ᵐ[volume.restrict (B : Set ℝ^[N])]
        fun x ↦ ⟪Wkp.iteratedGradient 1 U x w, e j⟫_ℝ :=
    fun j ↦ Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq U (e j)
  choose d hd_wd hd_grad using hraw
  have hvalU : Wkp.value 2 U = W1p.value (W1p.restrictL (Omega := ⊤Ω[N]) (U := B) le_top u) :=
    (Wkp.value_lowerOrder_one U).symm.trans (congrArg W1p.value hU)
  refine ⟨d, fun j ↦ ?_, fun i j ↦ ?_⟩
  · have hwd_r : HasWeakLineDerivOn volume B
        (W1p.value (W1p.restrictL (Omega := ⊤Ω[N]) (U := B) le_top u))
        (fun x ↦ ⟪W1p.gradient (W1p.restrictL (Omega := ⊤Ω[N]) (U := B) le_top u) x, e j⟫_ℝ)
        (e j) := by
      simpa only [innerSL_apply_apply] using
        (W1p.hasWeakFDerivOn (W1p.restrictL (Omega := ⊤Ω[N]) (U := B) le_top u)).hasWeakLineDerivOn
          (e j)
    have hwd_d : HasWeakLineDerivOn volume B
        (W1p.value (W1p.restrictL (Omega := ⊤Ω[N]) (U := B) le_top u))
        (W1p.value (d j)) (e j) := hvalU ▸ hd_wd j
    filter_upwards [hwd_d.ae_eq hwd_r,
      W1p.gradient_restrictL_ae (Omega := ⊤Ω[N]) (U := B) le_top u] with x hx1 hx2
    exact hx1.trans (congrArg (⟪·, e j⟫_ℝ) hx2)
  · exact ((hd_grad j (e i)).trans (Wkp.inner_iteratedGradient_one_apply_ae_eq U (e i) (e j))).trans
      (hd_grad i (e j)).symm

end LocH2

/-! ### 2. Local $L^2$ regularity of `choquardNonlinearity` and its Riesz-power summands -/

section LocalL2Regularity

private lemma locallyIntegrable_choquardNonlinearity_of_weakSol {N : ℕ} {α p q : ℝ}
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α p q u) :
    LocallyIntegrable (choquardNonlinearity α p q (W1p.value u)) volume := by
  intro x
  let ψ : ContDiffBump x := ⟨1, 2, one_pos, one_lt_two⟩
  have hint := ((isChoquardWeakSol_iff.mp hu).2 ψ ψ.contDiff ψ.hasCompactSupport).1
  refine ⟨ball x 1, isOpen_ball.mem_nhds (mem_ball_self one_pos), ?_⟩
  refine hint.integrableOn.congr_fun (fun y hy ↦ ?_) measurableSet_ball
  have h1 : ψ y = 1 := ψ.one_of_mem_closedBall (ball_subset_closedBall hy)
  simp [h1]

/-- **Local $L^2(B_R(0))$ regularity of `choquardNonlinearity`.**
For any weak solution $u \in H^1(\mathbb{R}^N)$ of the Choquard equation satisfying
`IsChoquardLocH2 u` and any $R \in \mathbb{R}$, the Euler–Lagrange nonlinearity
`choquardNonlinearity α p q (W1p.value u)` belongs to $L^2(B_R(0))$. -/
theorem memLp_choquardNonlinearity_ball_of_locH2 {N : ℕ} {α p q : ℝ} {u : ChoquardH1 N}
    (hu : IsChoquardWeakSol α p q u) (hu2 : IsChoquardLocH2 u) (R : ℝ) :
    MemLp (choquardNonlinearity α p q (W1p.value u)) 2
      (volume.restrict (ball (0 : ℝ^[N]) R)) := by
  rcases le_or_gt R 0 with hR | hR
  · rw [ball_eq_empty.mpr hR, Measure.restrict_empty]
    exact memLp_iff.mpr (by simp [eLpNorm_measure_zero])
  · let B : Opens ℝ^[N] := ⟨ball (0 : ℝ^[N]) R, isOpen_ball⟩
    let F : ℝ^[N] → ℝ := choquardNonlinearity α p q (W1p.value u)
    obtain ⟨U, hU⟩ := isChoquardLocH2_iff.mp hu2 R hR
    have hvalU_ae : (Wkp.value 2 U : ℝ^[N] → ℝ) =ᵐ[volume.restrict (B : Set ℝ^[N])]
        W1p.value u := by
      have h1 : Wkp.value 2 U = W1p.value (W1p.restrictL (Omega := ⊤Ω[N]) (U := B) le_top u) :=
        (Wkp.value_lowerOrder_one U).symm.trans (congrArg W1p.value hU)
      rw [h1]
      exact W1p.value_restrictL_ae (Omega := ⊤Ω[N]) (U := B) le_top u
    have hu_loc : LocallyIntegrableOn (W1p.value u : ℝ^[N] → ℝ) B volume :=
      ((W1p.memLp_value u).locallyIntegrable Fact.out).locallyIntegrableOn B
    have hF_loc : LocallyIntegrableOn F B volume :=
      (locallyIntegrable_choquardNonlinearity_of_weakSol hu).locallyIntegrableOn B
    have hlap : ∀ φ : 𝓓(B, ℝ),
        ∫ x, Δ (φ : ℝ^[N] → ℝ) x • Wkp.value 2 U x =
          ∫ x, (φ : ℝ^[N] → ℝ) x • (W1p.value u x - F x) := by
      intro φ
      have hwk : HasWeakFDerivOn volume B (Wkp.value 2 U)
          (fun x ↦ innerSL ℝ (W1p.gradient u x)) :=
        ((W1p.hasWeakFDerivOn u).mono (le_top : B ≤ ⊤Ω[N])).congr_ae hvalU_ae.symm
      have hibp := HasWeakFDerivOn.integral_laplacian_smul_eq_neg_integral_inner hwk φ
      obtain ⟨hint_Fφ, hsol⟩ :=
        (isChoquardWeakSol_iff.mp hu).2 φ φ.contDiff φ.hasCompactSupport
      have hg_comm : (∫ x, ⟪∇ (φ : ℝ^[N] → ℝ) x, W1p.gradient u x⟫_ℝ) =
          ∫ x, ⟪W1p.gradient u x, ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ :=
        integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)
      have hint_uφ : Integrable (fun x ↦ W1p.value u x * (φ : ℝ^[N] → ℝ) x) volume :=
        (W1p.memLp_value u).integrable_mul
          (φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport)
      rw [hibp, hg_comm, show -(∫ x, ⟪W1p.gradient u x, ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ) =
          (∫ x, W1p.value u x * (φ : ℝ^[N] → ℝ) x) - (∫ x, F x * (φ : ℝ^[N] → ℝ) x) by
        linarith [hsol], ← integral_sub hint_uφ hint_Fφ]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [smul_eq_mul]; ring)
    have htr_ae :=
      (Wkp.forall_integral_laplacian_smul_value_eq_iff U (hu_loc.sub hF_loc)).mp hlap
    have hF_ae : (fun x ↦ W1p.value u x - LinearMap.trace ℝ ℝ^[N] (Wkp.iteratedGradient 1 U x))
        =ᵐ[volume.restrict (B : Set ℝ^[N])] F := by
      filter_upwards [htr_ae] with x hx
      rw [Pi.sub_apply] at hx
      linarith
    have hmem_tr : MemLp (fun x ↦ LinearMap.trace ℝ ℝ^[N] (Wkp.iteratedGradient 1 U x)) 2
        (volume.restrict (B : Set ℝ^[N])) := by
      refine (Lp.memLp ((traceCLM ℝ ℝ^[N]).compLp (Wkp.iteratedGradient 1 U))).ae_eq ?_
      filter_upwards [(traceCLM ℝ ℝ^[N]).coeFn_compLp (Wkp.iteratedGradient 1 U)] with x hx
      rw [hx, traceCLM_apply]
    exact (((W1p.memLp_value u).restrict (B : Set ℝ^[N])).sub hmem_tr).ae_eq hF_ae

private lemma aestronglyMeasurable_choquardRieszConv_rpow {N : ℕ} (α p q : ℝ)
    {f : ℝ^[N] → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable
      (fun x ↦ choquardRieszConv α (fun y ↦ |f y| ^ p) x * |f x| ^ (q - 2) * f x) volume := by
  have hfp : AEStronglyMeasurable (fun y : ℝ^[N] ↦ |f y| ^ p) volume :=
    (hf.norm.aemeasurable.pow_const p).aestronglyMeasurable
  have hker : Measurable (fun z : ℝ^[N] × ℝ^[N] ↦ choquardRieszKernel N α (z.1 - z.2)) := by
    have heq : (fun z : ℝ^[N] × ℝ^[N] ↦ choquardRieszKernel N α (z.1 - z.2)) =
        fun z ↦ rieszNormConst N α * ‖z.1 - z.2‖ ^ (α - (N : ℝ)) :=
      funext fun z ↦ choquardRieszKernel_def N α _
    rw [heq]
    exact measurable_const.mul (((continuous_fst.sub continuous_snd).norm.measurable).pow_const _)
  have hconv : AEStronglyMeasurable (choquardRieszConv α (fun y ↦ |f y| ^ p)) volume := by
    rw [funext (choquardRieszConv_def α _)]
    exact (hker.aestronglyMeasurable.mul hfp.comp_snd).integral_prod_right'
  exact (hconv.mul (hf.norm.aemeasurable.pow_const (q - 2)).aestronglyMeasurable).mul hf

private lemma memLp_rieszConv_rpow_ball_aux {N : ℕ} {α p q : ℝ} {u : ChoquardH1 N}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp : 0 < p) (hq : 0 < q)
    (hu : IsChoquardWeakSol α p q u) (hu2 : IsChoquardLocH2 u) (R : ℝ) :
    MemLp (fun x ↦ choquardRieszConv α (fun y ↦ |W1p.value u y| ^ p) x *
        |W1p.value u x| ^ (q - 2) * W1p.value u x)
      2 (volume.restrict (ball (0 : ℝ^[N]) R)) := by
  have hF := memLp_choquardNonlinearity_ball_of_locH2 hu hu2 R
  have hm := (aestronglyMeasurable_choquardRieszConv_rpow α p q
    (W1p.memLp_value u).aestronglyMeasurable).restrict (s := ball (0 : ℝ^[N]) R)
  refine MemLp.of_le (hF.const_mul q⁻¹) hm (.of_forall fun x ↦ ?_)
  have hc1 := choquardRieszConv_nonneg hα₀ hαN (f := fun y ↦ |W1p.value u y| ^ p)
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) x
  have hc2 := choquardRieszConv_nonneg hα₀ hαN (f := fun y ↦ |W1p.value u y| ^ q)
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) x
  set k₁ : ℝ := q * choquardRieszConv α (fun y ↦ |W1p.value u y| ^ p) x *
    |W1p.value u x| ^ (q - 2)
  set k₂ : ℝ := p * choquardRieszConv α (fun y ↦ |W1p.value u y| ^ q) x *
    |W1p.value u x| ^ (p - 2)
  have hk₁ : 0 ≤ k₁ := mul_nonneg (mul_nonneg hq.le hc1) (Real.rpow_nonneg (abs_nonneg _) _)
  have hk₂ : 0 ≤ k₂ := mul_nonneg (mul_nonneg hp.le hc2) (Real.rpow_nonneg (abs_nonneg _) _)
  have hF_eq : choquardNonlinearity α p q (W1p.value u) x = (k₁ + k₂) * W1p.value u x := by
    rw [choquardNonlinearity_def]; dsimp only [k₁, k₂]; ring
  have hA_eq : q * (choquardRieszConv α (fun y ↦ |W1p.value u y| ^ p) x *
      |W1p.value u x| ^ (q - 2) * W1p.value u x) = k₁ * W1p.value u x := by
    dsimp only [k₁]; ring
  have hle_abs : |q * (choquardRieszConv α (fun y ↦ |W1p.value u y| ^ p) x *
      |W1p.value u x| ^ (q - 2) * W1p.value u x)| ≤
      |choquardNonlinearity α p q (W1p.value u) x| := by
    rw [hA_eq, hF_eq, abs_mul k₁, abs_mul (k₁ + k₂),
      abs_of_nonneg hk₁, abs_of_nonneg (add_nonneg hk₁ hk₂)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hk₂) (abs_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul q⁻¹, abs_of_pos (inv_pos.mpr hq),
    le_inv_mul_iff₀ hq]
  calc q * |choquardRieszConv α (fun y ↦ |W1p.value u y| ^ p) x *
          |W1p.value u x| ^ (q - 2) * W1p.value u x|
      = |q| * |choquardRieszConv α (fun y ↦ |W1p.value u y| ^ p) x *
          |W1p.value u x| ^ (q - 2) * W1p.value u x| := by rw [abs_of_pos hq]
    _ = |q * (choquardRieszConv α (fun y ↦ |W1p.value u y| ^ p) x *
          |W1p.value u x| ^ (q - 2) * W1p.value u x)| := (abs_mul _ _).symm
    _ ≤ |choquardNonlinearity α p q (W1p.value u) x| := hle_abs

/-- **Local $L^2(B_R(0))$ regularity of both Choquard Riesz-power summands.**
For $0 < \alpha < N$, $p > 0$, $q > 0$, and any weak solution $u \in H^1(\mathbb{R}^N)$ satisfying
`IsChoquardLocH2 u`, both $(I_\alpha * |u|^p) |u|^{q - 2} u$ and
$(I_\alpha * |u|^q) |u|^{p - 2} u$ belong to $L^2(B_R(0))$ for every $R \in \mathbb{R}$. -/
theorem memLp_rieszConv_rpow_ball_of_locH2 {N : ℕ} {α p q : ℝ} {u : ChoquardH1 N}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp : 0 < p) (hq : 0 < q)
    (hu : IsChoquardWeakSol α p q u) (hu2 : IsChoquardLocH2 u) (R : ℝ) :
    MemLp (fun x ↦ choquardRieszConv α (fun y ↦ |W1p.value u y| ^ p) x *
        |W1p.value u x| ^ (q - 2) * W1p.value u x)
      2 (volume.restrict (ball (0 : ℝ^[N]) R)) ∧
    MemLp (fun x ↦ choquardRieszConv α (fun y ↦ |W1p.value u y| ^ q) x *
        |W1p.value u x| ^ (p - 2) * W1p.value u x)
      2 (volume.restrict (ball (0 : ℝ^[N]) R)) :=
  ⟨memLp_rieszConv_rpow_ball_aux hα₀ hαN hp hq hu hu2 R,
    memLp_rieszConv_rpow_ball_aux hα₀ hαN hq hp (isChoquardWeakSol_comm.mp hu) hu2 R⟩

end LocalL2Regularity

/-! ### 3. Smooth radial virial cutoff -/

section VirialCutoff

/-- Canonical smooth radial bump on $\mathbb{R}^N$ equal to $1$ on $\overline{B_1(0)}$ and
supported in $B_2(0)$. -/
def choquardUnitBump (N : ℕ) : ContDiffBump (0 : ℝ^[N]) :=
  ⟨1, 2, one_pos, one_lt_two⟩

/-- Definitional formula for `Papers.arxiv_1706_00706.choquardUnitBump`. -/
theorem choquardUnitBump_def (N : ℕ) :
    choquardUnitBump N = (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ^[N])) := by
  rfl

/-- Canonical smooth radial virial cutoff $\varphi_\lambda(x) = \varphi_0(\lambda x)$ on
$\mathbb{R}^N$ at scale $\lambda \in \mathbb{R}$. -/
def choquardVirialCutoff {N : ℕ} (lam : ℝ) (x : ℝ^[N]) : ℝ :=
  choquardUnitBump N (lam • x)

/-- Definitional formula for `Papers.arxiv_1706_00706.choquardVirialCutoff`. -/
theorem choquardVirialCutoff_def {N : ℕ} (lam : ℝ) (x : ℝ^[N]) :
    choquardVirialCutoff lam x = choquardUnitBump N (lam • x) := by
  rfl

/-- Rescaling law $\varphi_\lambda(x) = \varphi_1(\lambda x)$ for `choquardVirialCutoff`. -/
theorem choquardVirialCutoff_eq_apply_smul {N : ℕ} (lam : ℝ) (x : ℝ^[N]) :
    choquardVirialCutoff lam x = choquardVirialCutoff 1 (lam • x) := by
  rw [choquardVirialCutoff_def, choquardVirialCutoff_def, one_smul]

/-- `choquardVirialCutoff lam` is $C^\infty$ on $\mathbb{R}^N$ for all $\lambda \in \mathbb{R}$. -/
theorem contDiff_choquardVirialCutoff {N : ℕ} (lam : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (choquardVirialCutoff (N := N) lam) :=
  (choquardUnitBump N).contDiff.comp (contDiff_const_smul lam)

/-- For $\lambda \neq 0$, `choquardVirialCutoff lam` has compact support on $\mathbb{R}^N$. -/
theorem hasCompactSupport_choquardVirialCutoff {N : ℕ} {lam : ℝ} (hlam : lam ≠ 0) :
    HasCompactSupport (choquardVirialCutoff (N := N) lam) :=
  (choquardUnitBump N).hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero lam hlam)

/-- Pointwise nonnegativity $0 \le \varphi_\lambda(x)$ of `choquardVirialCutoff`. -/
theorem choquardVirialCutoff_nonneg {N : ℕ} (lam : ℝ) (x : ℝ^[N]) :
    0 ≤ choquardVirialCutoff lam x :=
  (choquardUnitBump N).nonneg

/-- Pointwise upper bound $\varphi_\lambda(x) \le 1$ of `choquardVirialCutoff`. -/
theorem choquardVirialCutoff_le_one {N : ℕ} (lam : ℝ) (x : ℝ^[N]) :
    choquardVirialCutoff lam x ≤ 1 :=
  (choquardUnitBump N).le_one

/-- `choquardVirialCutoff lam x = 1` whenever $|\lambda| \|x\| \le 1$. -/
theorem choquardVirialCutoff_eq_one_of_abs_mul_norm_le {N : ℕ} {lam : ℝ} {x : ℝ^[N]}
    (hx : |lam| * ‖x‖ ≤ 1) :
    choquardVirialCutoff lam x = 1 := by
  apply (choquardUnitBump N).one_of_mem_closedBall
  simpa only [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, choquardUnitBump_def] using hx

/-- `choquardVirialCutoff lam x = 1` on the open ball $\|x\| < 1 / \lambda$. -/
theorem choquardVirialCutoff_eq_one_of_norm_lt {N : ℕ} {lam : ℝ} {x : ℝ^[N]}
    (hx : ‖x‖ < 1 / lam) :
    choquardVirialCutoff lam x = 1 := by
  have hlam : 0 < lam := one_div_pos.mp ((norm_nonneg x).trans_lt hx)
  exact choquardVirialCutoff_eq_one_of_abs_mul_norm_le
    (by rw [abs_of_pos hlam]; exact ((lt_div_iff₀' hlam).mp hx).le)

/-- `choquardVirialCutoff lam x = 0` whenever $2 \le |\lambda| \|x\|$. -/
theorem choquardVirialCutoff_eq_zero_of_le_abs_mul_norm {N : ℕ} {lam : ℝ} {x : ℝ^[N]}
    (hx : 2 ≤ |lam| * ‖x‖) :
    choquardVirialCutoff lam x = 0 := by
  apply (choquardUnitBump N).zero_of_le_dist
  simpa only [dist_zero_right, norm_smul, Real.norm_eq_abs, choquardUnitBump_def] using hx

/-- For $\lambda > 0$, `choquardVirialCutoff lam x = 0` outside radius $2 / \lambda$. -/
theorem choquardVirialCutoff_eq_zero_of_le_norm {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {x : ℝ^[N]} (hx : 2 / lam ≤ ‖x‖) :
    choquardVirialCutoff lam x = 0 :=
  choquardVirialCutoff_eq_zero_of_le_abs_mul_norm
    (by rw [abs_of_pos hlam]; exact (div_le_iff₀' hlam).mp hx)

/-- Topological support containment $\mathrm{tsupport}\,\varphi_\lambda \subseteq
\overline{B_{2 / \lambda}(0)}$ for $\lambda > 0$. -/
theorem tsupport_choquardVirialCutoff_subset {N : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    tsupport (choquardVirialCutoff (N := N) lam) ⊆ closedBall (0 : ℝ^[N]) (2 / lam) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra hnot
  push Not at hnot
  exact hx (choquardVirialCutoff_eq_zero_of_le_norm hlam hnot.le)

private lemma choquardVirialCutoff_eventuallyEq_one {N : ℕ} {lam : ℝ} {x : ℝ^[N]}
    (hx : |lam| * ‖x‖ < 1) :
    choquardVirialCutoff lam =ᶠ[𝓝 x] fun _ ↦ 1 := by
  filter_upwards [(isOpen_lt (continuous_const.mul continuous_norm) continuous_const).mem_nhds hx]
    with y hy
  exact choquardVirialCutoff_eq_one_of_abs_mul_norm_le hy.le

private lemma choquardVirialCutoff_eventuallyEq_zero {N : ℕ} {lam : ℝ} {x : ℝ^[N]}
    (hx : 2 < |lam| * ‖x‖) :
    choquardVirialCutoff lam =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_norm)).mem_nhds hx]
    with y hy
  exact choquardVirialCutoff_eq_zero_of_le_abs_mul_norm hy.le

/-- `∇ (choquardVirialCutoff lam) x = 0` whenever $|\lambda| \|x\| < 1$. -/
theorem gradient_choquardVirialCutoff_eq_zero_of_abs_mul_norm_lt {N : ℕ} {lam : ℝ} {x : ℝ^[N]}
    (hx : |lam| * ‖x‖ < 1) :
    ∇ (choquardVirialCutoff lam) x = 0 := by
  have hfd : fderiv ℝ (choquardVirialCutoff lam) x = 0 := by
    rw [(choquardVirialCutoff_eventuallyEq_one hx).fderiv_eq, fderiv_const_apply]
  rw [← norm_eq_zero, norm_gradient_eq_norm_fderiv, hfd, norm_zero]

/-- For $\lambda \ge 0$, `∇ (choquardVirialCutoff lam) x = 0` whenever $\lambda \|x\| < 1$. -/
theorem gradient_choquardVirialCutoff_eq_zero_of_mul_norm_lt {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {x : ℝ^[N]} (hx : lam * ‖x‖ < 1) :
    ∇ (choquardVirialCutoff lam) x = 0 :=
  gradient_choquardVirialCutoff_eq_zero_of_abs_mul_norm_lt (by rwa [abs_of_nonneg hlam])

/-- Gradient scaling formula $\nabla \varphi_\lambda(x) = \lambda \nabla \varphi_1(\lambda x)$. -/
theorem gradient_choquardVirialCutoff {N : ℕ} (lam : ℝ) (x : ℝ^[N]) :
    ∇ (choquardVirialCutoff lam) x = lam • ∇ (choquardVirialCutoff 1) (lam • x) := by
  apply (InnerProductSpace.toDual ℝ ℝ^[N]).injective
  ext y
  have hdef : ∀ μ : ℝ, choquardVirialCutoff (N := N) μ =
      fun z ↦ choquardUnitBump N (μ • z) := fun μ ↦ funext (choquardVirialCutoff_def μ)
  have hfd1 : fderiv ℝ (choquardVirialCutoff lam) x =
      lam • fderiv ℝ (choquardUnitBump N) (lam • x) := by
    rw [hdef lam]
    exact fderiv_comp_smul (f := choquardUnitBump N) (x := x) lam
  have hfd2 : fderiv ℝ (choquardVirialCutoff 1) (lam • x) =
      fderiv ℝ (choquardUnitBump N) (lam • x) := by
    rw [hdef 1]
    simp only [one_smul]
  simp only [toDual_apply_apply, inner_gradient_left, map_smul, hfd1, hfd2,
    smul_apply, smul_eq_mul]

/-- Uniform scale-invariant bound: there exists $C \ge 0$ depending only on $N$ such that
$\|x\| \|\nabla \varphi_\lambda(x)\| \le C$ for all $\lambda \in \mathbb{R}$ and
$x \in \mathbb{R}^N$. -/
theorem exists_norm_mul_gradient_choquardVirialCutoff_le (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (lam : ℝ) (x : ℝ^[N]),
      ‖x‖ * ‖∇ (choquardVirialCutoff lam) x‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := (((choquardUnitBump N).contDiff (n := 1)).continuous_fderiv
    one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
      (((choquardUnitBump N).hasCompactSupport.fderiv ℝ).norm)
  have hC₀_nn : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ ⟨0, rfl⟩)
  refine ⟨2 * C₀, by positivity, fun lam x ↦ ?_⟩
  by_cases hx : 2 < |lam| * ‖x‖
  · have hfd : fderiv ℝ (choquardVirialCutoff lam) x = 0 := by
      rw [(choquardVirialCutoff_eventuallyEq_zero hx).fderiv_eq, fderiv_const_apply]
    rw [norm_gradient_eq_norm_fderiv, hfd, norm_zero, mul_zero]
    positivity
  · push Not at hx
    have hfd : fderiv ℝ (choquardVirialCutoff lam) x =
        lam • fderiv ℝ (choquardUnitBump N) (lam • x) := by
      rw [funext (choquardVirialCutoff_def (N := N) lam)]
      exact fderiv_comp_smul (f := choquardUnitBump N) (x := x) lam
    rw [norm_gradient_eq_norm_fderiv, hfd, norm_smul, Real.norm_eq_abs]
    calc ‖x‖ * (|lam| * ‖fderiv ℝ (choquardUnitBump N) (lam • x)‖)
        = (|lam| * ‖x‖) * ‖fderiv ℝ (choquardUnitBump N) (lam • x)‖ := by ring
      _ ≤ 2 * C₀ := mul_le_mul hx (hC₀ ⟨lam • x, rfl⟩) (norm_nonneg _) zero_le_two

end VirialCutoff

/-! ### 4. Exact cutoff virial multiplier identity and $\lambda \to 0^+$ limits -/

section CutoffVirialIdentity

private lemma integral_mul_value_mul_inner_gradient_eq {N : ℕ}
    {η : ℝ^[N] → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (ξ : ℝ^[N]) (u : ChoquardH1 N) :
    ∫ x : ℝ^[N], η x * W1p.value u x * ⟪W1p.gradient u x, ξ⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ x : ℝ^[N], lineDeriv ℝ η x ξ * (W1p.value u x) ^ 2 := by
  obtain ⟨K, hK, hη_le, hgrad_le⟩ :=
    (hη.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).exists_abs_le_and_norm_gradient_le hηc
  obtain ⟨_, hη_lip⟩ :=
    (hη.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).lipschitzWith_of_hasCompactSupport
      hηc one_ne_zero
  have hld_eq : ∀ x, lineDeriv ℝ η x ξ = ⟪∇ η x, ξ⟫_ℝ := fun x ↦ by
    rw [(hη.differentiable (by simp) x).lineDeriv_eq_fderiv, inner_gradient_left]
  have hld_cont : Continuous (fun x ↦ lineDeriv ℝ η x ξ) := by
    rw [funext hld_eq]
    exact (ContDiff.continuous_gradient hη (by simp)).inner continuous_const
  have hld_le : ∀ x, |lineDeriv ℝ η x ξ| ≤ K * ‖ξ‖ := fun x ↦ by
    rw [hld_eq x]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hgrad_le x) (norm_nonneg _))
  have hmem_mul : ∀ {g : ℝ^[N] → ℝ} (hg_c : Continuous g) {C : ℝ} (hC : 0 ≤ C)
      (hg : ∀ x, |g x| ≤ C) (a : Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))),
      MemLp (fun x ↦ g x * a x) 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) := by
    intro g hg_c C hC hg a
    refine MemLp.of_le ((Lp.memLp a).const_mul C)
      (hg_c.aestronglyMeasurable.mul (Lp.aestronglyMeasurable a)) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hg x) (abs_nonneg _)
  let mulLpL (g : ℝ^[N] → ℝ) (hg_c : Continuous g) {C : ℝ} (hC : 0 ≤ C) (hg : ∀ x, |g x| ≤ C) :
      Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) →L[ℝ]
        Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
    LinearMap.mkContinuous
      { toFun a := (hmem_mul hg_c hC hg a).toLp (fun x ↦ g x * a x)
        map_add' a b := by
          rw [← MemLp.toLp_add]
          exact MemLp.toLp_congr _ _ ((Lp.coeFn_add a b).mono fun x hx ↦ by
            simp only [Pi.add_apply, hx, mul_add])
        map_smul' c a := by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
          exact MemLp.toLp_congr _ _ ((Lp.coeFn_smul c a).mono fun x hx ↦ by
            simp only [Pi.smul_apply, hx, smul_eq_mul]; ring) }
      C fun a ↦ by
        change ‖(hmem_mul hg_c hC hg a).toLp (fun x ↦ g x * a x)‖ ≤ C * ‖a‖
        rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
        refine ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top a).ne) ?_
        calc eLpNorm (fun x ↦ g x * a x) 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
            ≤ eLpNorm (C • (a : ℝ^[N] → ℝ)) 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) := by
              refine eLpNorm_mono_ae (hmem_mul hg_c hC hg a).aestronglyMeasurable
                (.of_forall fun x ↦ ?_)
              simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC]
              exact mul_le_mul_of_nonneg_right (hg x) (abs_nonneg _)
          _ = ENNReal.ofReal C * eLpNorm a 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) := by
              rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hC]
  have hmulLpL_ae : ∀ (g : ℝ^[N] → ℝ) (hg_c : Continuous g) {C : ℝ} (hC : 0 ≤ C)
      (hg : ∀ x, |g x| ≤ C) (a : Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))),
      (mulLpL g hg_c hC hg a : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ g x * a x := by
    intro g hg_c C hC hg a
    change ((hmem_mul hg_c hC hg a).toLp (fun x ↦ g x * a x) : ℝ^[N] → ℝ) =ᵐ[volume] _
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (hmem_mul hg_c hC hg a).coeFn_toLp
  let M₁ := mulLpL (fun x ↦ lineDeriv ℝ η x ξ) hld_cont (mul_nonneg hK (norm_nonneg _)) hld_le
  let M₂ := mulLpL η hη.continuous hK hη_le
  let Gξ : ChoquardH1 N →L[ℝ] Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
    ((innerSL ℝ ξ).compLpL 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))).comp W1p.gradientL
  let Φ : ChoquardH1 N → ℝ := fun w ↦
    ⟪M₁ (W1p.valueL w), W1p.valueL w⟫_ℝ + 2 * ⟪M₂ (W1p.valueL w), Gξ w⟫_ℝ
  have hΦ_cont : Continuous Φ :=
    ((M₁.comp W1p.valueL).continuous.inner W1p.valueL.continuous).add
      (continuous_const.mul ((M₂.comp W1p.valueL).continuous.inner Gξ.continuous))
  have hΦ_eq : ∀ w : ChoquardH1 N,
      Φ w = (∫ x : ℝ^[N], lineDeriv ℝ η x ξ * (W1p.value w x) ^ 2) +
        2 * ∫ x : ℝ^[N], η x * W1p.value w x * ⟪W1p.gradient w x, ξ⟫_ℝ := fun w ↦ by
    dsimp only [Φ]
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    simp only [Opens.coe_top, setIntegral_univ]
    congr 1
    · refine integral_congr_ae ?_
      have hc1 := hmulLpL_ae (fun x ↦ lineDeriv ℝ η x ξ) hld_cont (mul_nonneg hK (norm_nonneg _))
        hld_le (W1p.valueL w)
      filter_upwards [hc1] with x hx1
      rw [RCLike.inner_apply, conj_trivial, hx1, W1p.valueL_apply]
      ring
    · congr 1
      have hc1 := hmulLpL_ae η hη.continuous hK hη_le (W1p.valueL w)
      have hG : (Gξ w : ℝ^[N] → ℝ) =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])]
          fun x ↦ (innerSL ℝ ξ) (W1p.gradientL w x) :=
        (innerSL ℝ ξ).coeFn_compLpL (W1p.gradientL w)
      simp only [Opens.coe_top, Measure.restrict_univ] at hG
      refine integral_congr_ae ?_
      filter_upwards [hc1, hG] with x hx1 hxg
      rw [RCLike.inner_apply, conj_trivial, hx1, hxg, W1p.valueL_apply, W1p.gradientL_apply,
        innerSL_apply_apply, real_inner_comm]
      ring
  have hsmooth : ∀ w : ChoquardH1 N,
      (∃ f : ℝ^[N] → ℝ, ContDiffOn ℝ ∞ f (⊤Ω[N] : Set ℝ^[N]) ∧
        (W1p.value w : ℝ^[N] → ℝ) =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])] f) → Φ w = 0 := by
    rintro w ⟨f, hf, hw⟩
    have hf1 : ContDiffOn ℝ 1 f (⊤Ω[N] : Set ℝ^[N]) := hf.of_le (by simp)
    have hfy : ∀ y ∈ (⊤Ω[N] : Set ℝ^[N]), DifferentiableAt ℝ f y := fun y hy ↦
      (hf1.differentiableOn one_ne_zero y hy).differentiableAt (isOpen_univ.mem_nhds hy)
    have hgrad : ∀ᵐ y ∂volume.restrict (⊤Ω[N] : Set ℝ^[N]),
        innerSL ℝ (W1p.gradient w y) = fderiv ℝ f y :=
      ((W1p.hasWeakFDerivOn w).congr_ae hw).ae_eq_fderiv
        ((hf1.continuousOn_fderiv_of_isOpen isOpen_univ le_rfl).locallyIntegrableOn
          isOpen_univ.measurableSet) hfy
    simp only [Opens.coe_top, Measure.restrict_univ] at hw hgrad
    have hderiv2 : ∀ x, fderiv ℝ (fun y ↦ (f y) ^ 2) x ξ = 2 * f x * fderiv ℝ f x ξ := fun x ↦ by
      have hfx := (hfy x trivial).hasFDerivAt
      have hmul : HasFDerivAt (fun y ↦ f y * f y) (f x • fderiv ℝ f x + f x • fderiv ℝ f x) x :=
        hfx.mul hfx
      have hpow : (fun y ↦ (f y) ^ 2) = fun y ↦ f y * f y := funext fun y ↦ pow_two (f y)
      rw [hpow, hmul.fderiv, add_apply, smul_apply, smul_eq_mul]
      ring
    have hibp := integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := volume) isOpen_univ (hf1.pow 2)
      hη_lip hηc (subset_univ _) ξ
    have he1 : ∫ x : ℝ^[N], lineDeriv ℝ η x ξ * (W1p.value w x) ^ 2 =
        ∫ x : ℝ^[N], lineDeriv ℝ η x ξ * (f x) ^ 2 :=
      integral_congr_ae (hw.mono fun x hx ↦ by simp only [hx])
    have he2 : 2 * ∫ x : ℝ^[N], η x * W1p.value w x * ⟪W1p.gradient w x, ξ⟫_ℝ =
        ∫ x : ℝ^[N], η x * fderiv ℝ (fun y ↦ (f y) ^ 2) x ξ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hw, hgrad] with x hwx hgx
      rw [hderiv2 x, hwx, ← innerSL_apply_apply ℝ (W1p.gradient w x) ξ, hgx]
      ring
    rw [hΦ_eq w, he1, he2, hibp, neg_add_cancel]
  have h0 : Φ u = 0 :=
    closure_minimal (fun (w : Wkp volume ⊤Ω[N] 2 1) hw ↦ by
      obtain ⟨f, hf, hwf⟩ := hw
      rw [Wkp.value_one] at hwf
      exact hsmooth w ⟨f, hf, hwf⟩)
      (isClosed_eq hΦ_cont continuous_const)
      (Wkp.dense_contDiffOn_representatives (by simp : (2 : ℝ≥0∞) ≠ ⊤) 1 u)
  rw [hΦ_eq u] at h0
  linarith only [h0]

private def choquardVirialWeight {N : ℕ} (lam : ℝ) (j : Fin N) (x : ℝ^[N]) : ℝ :=
  choquardVirialCutoff lam x * ⟪x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ

private lemma contDiff_choquardVirialWeight {N : ℕ} (lam : ℝ) (j : Fin N) :
    ContDiff ℝ ∞ (choquardVirialWeight lam j) :=
  (contDiff_choquardVirialCutoff lam).mul (contDiff_id.inner ℝ contDiff_const)

private lemma hasCompactSupport_choquardVirialWeight {N : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (j : Fin N) :
    HasCompactSupport (choquardVirialWeight lam j) :=
  (hasCompactSupport_choquardVirialCutoff hlam).mul_right

private lemma tsupport_choquardVirialWeight_subset {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (j : Fin N) :
    tsupport (choquardVirialWeight lam j) ⊆ closedBall (0 : ℝ^[N]) (2 / lam) :=
  tsupport_mul_subset_left.trans (tsupport_choquardVirialCutoff_subset hlam)

private lemma inner_gradient_choquardVirialWeight {N : ℕ} (lam : ℝ) (j : Fin N) (x y : ℝ^[N]) :
    ⟪∇ (choquardVirialWeight lam j) x, y⟫_ℝ =
      ⟪∇ (choquardVirialCutoff lam) x, y⟫_ℝ * ⟪x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ +
        choquardVirialCutoff lam x * ⟪y, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin N) ℝ j
  have h1 : HasFDerivAt (choquardVirialCutoff lam) (fderiv ℝ (choquardVirialCutoff lam) x) x :=
    ((contDiff_choquardVirialCutoff lam).differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℝ^[N] ↦ ⟪z, e⟫_ℝ) (innerSL ℝ e) x := by
    have heq : (fun z : ℝ^[N] ↦ ⟪z, e⟫_ℝ) = (innerSL ℝ e : ℝ^[N] → ℝ) := by
      funext z; simp [innerSL_apply_apply, real_inner_comm]
    rw [heq]
    exact (innerSL ℝ e).hasFDerivAt
  have hprod : HasFDerivAt (choquardVirialWeight lam j)
      (choquardVirialCutoff lam x • innerSL ℝ e +
        ⟪x, e⟫_ℝ • fderiv ℝ (choquardVirialCutoff lam) x) x := h1.mul h2
  rw [inner_gradient_left, hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, ← inner_gradient_left]
  rw [real_inner_comm e y]
  ring

private lemma lineDeriv_choquardVirialWeight {N : ℕ} (lam : ℝ) (j : Fin N) (x y : ℝ^[N]) :
    lineDeriv ℝ (choquardVirialWeight lam j) x y =
      ⟪∇ (choquardVirialCutoff lam) x, y⟫_ℝ * ⟪x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ +
        choquardVirialCutoff lam x * ⟪y, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ := by
  rw [((contDiff_choquardVirialWeight lam j).differentiable (by simp) x).lineDeriv_eq_fderiv,
    ← inner_gradient_left, inner_gradient_choquardVirialWeight]

private lemma sum_lineDeriv_choquardVirialWeight {N : ℕ} (lam : ℝ) (x : ℝ^[N]) :
    (∑ j : Fin N,
      lineDeriv ℝ (choquardVirialWeight lam j) x (EuclideanSpace.basisFun (Fin N) ℝ j)) =
      (N : ℝ) * choquardVirialCutoff lam x + ⟪x, ∇ (choquardVirialCutoff lam) x⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hterm : ∀ j : Fin N, lineDeriv ℝ (choquardVirialWeight lam j) x (b j) =
      ⟪∇ (choquardVirialCutoff lam) x, b j⟫_ℝ * ⟪x, b j⟫_ℝ + choquardVirialCutoff lam x :=
    fun j ↦ by
      have hbb : ⟪b j, b j⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
      rw [lineDeriv_choquardVirialWeight,
        show ⟪b j, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ = 1 from hbb, mul_one]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hparseval : (∑ j : Fin N, ⟪∇ (choquardVirialCutoff lam) x, b j⟫_ℝ * ⟪x, b j⟫_ℝ) =
      ⟪x, ∇ (choquardVirialCutoff lam) x⟫_ℝ := by
    have hp := b.sum_inner_mul_inner (∇ (choquardVirialCutoff lam) x) x
    rw [real_inner_comm (∇ (choquardVirialCutoff lam) x) x, ← hp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (b j) x]
  rw [hparseval, add_comm]

private lemma integrable_choquardVirialCutoff_mul {N : ℕ} (lam : ℝ) {g : ℝ^[N] → ℝ}
    (hg : Integrable g volume) :
    Integrable (fun x : ℝ^[N] ↦ choquardVirialCutoff lam x * g x) volume :=
  hg.norm.mono'
    ((contDiff_choquardVirialCutoff lam).continuous.aestronglyMeasurable.mul
      hg.aestronglyMeasurable)
    (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (choquardVirialCutoff_nonneg lam x),
        Real.norm_eq_abs]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (choquardVirialCutoff_le_one lam x) (abs_nonneg _))

private lemma integrable_inner_grad_choquardVirialCutoff_mul {N : ℕ} (lam : ℝ) {g : ℝ^[N] → ℝ}
    (hg : Integrable g volume) :
    Integrable (fun x : ℝ^[N] ↦ ⟪x, ∇ (choquardVirialCutoff lam) x⟫_ℝ * g x) volume := by
  obtain ⟨C, _, hC⟩ := exists_norm_mul_gradient_choquardVirialCutoff_le N
  refine (hg.norm.const_mul C).mono'
    (((continuous_id.inner
      (ContDiff.continuous_gradient (contDiff_choquardVirialCutoff lam)
        (by simp))).aestronglyMeasurable).mul hg.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans (hC lam x)) (abs_nonneg _)

private lemma integrable_choquardVirialCutoff_linear_mul {N : ℕ} (c lam : ℝ) {g : ℝ^[N] → ℝ}
    (hg : Integrable g volume) :
    Integrable (fun x : ℝ^[N] ↦
      (c * choquardVirialCutoff lam x + ⟪x, ∇ (choquardVirialCutoff lam) x⟫_ℝ) * g x) volume := by
  refine (((integrable_choquardVirialCutoff_mul lam hg).const_mul c).add
    (integrable_inner_grad_choquardVirialCutoff_mul lam hg)).congr (.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply]
  ring

private lemma integrable_lineDeriv_choquardVirialWeight_mul {N : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (j : Fin N) {g : ℝ^[N] → ℝ} (hg : Integrable g volume) :
    Integrable (fun x : ℝ^[N] ↦
      lineDeriv ℝ (choquardVirialWeight lam j) x (EuclideanSpace.basisFun (Fin N) ℝ j) * g x)
      volume := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  obtain ⟨K, _, _, hK_grad⟩ :=
    ((contDiff_choquardVirialWeight lam j).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).exists_abs_le_and_norm_gradient_le
      (hasCompactSupport_choquardVirialWeight hlam j)
  have hld_eq : ∀ x, lineDeriv ℝ (choquardVirialWeight lam j) x (b j) =
      ⟪∇ (choquardVirialWeight lam j) x, b j⟫_ℝ := fun x ↦ by
    rw [((contDiff_choquardVirialWeight lam j).differentiable (by simp) x).lineDeriv_eq_fderiv,
      inner_gradient_left]
  have hcont : Continuous (fun x ↦ lineDeriv ℝ (choquardVirialWeight lam j) x (b j)) := by
    rw [funext hld_eq]
    exact (ContDiff.continuous_gradient (contDiff_choquardVirialWeight lam j) (by simp)).inner
      continuous_const
  refine (hg.norm.const_mul K).mono'
    (hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, hld_eq x]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  calc |⟪∇ (choquardVirialWeight lam j) x, b j⟫_ℝ|
      ≤ ‖∇ (choquardVirialWeight lam j) x‖ * ‖b j‖ := abs_real_inner_le_norm _ _
    _ = ‖∇ (choquardVirialWeight lam j) x‖ := by rw [b.orthonormal.1 j, mul_one]
    _ ≤ K := hK_grad x

private lemma sum_integral_lineDeriv_choquardVirialWeight_mul {N : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {g : ℝ^[N] → ℝ} (hg : Integrable g volume) :
    (∑ j : Fin N, ∫ x : ℝ^[N],
        lineDeriv ℝ (choquardVirialWeight lam j) x
          (EuclideanSpace.basisFun (Fin N) ℝ j) * g x) =
      ∫ x : ℝ^[N], ((N : ℝ) * choquardVirialCutoff lam x +
        ⟪x, ∇ (choquardVirialCutoff lam) x⟫_ℝ) * g x := by
  rw [← integral_finsetSum Finset.univ
    (fun j _ ↦ integrable_lineDeriv_choquardVirialWeight_mul hlam j hg)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [← Finset.sum_mul, sum_lineDeriv_choquardVirialWeight]

private lemma choquard_virial_mass_term {N : ℕ} {lam : ℝ} (hlam : lam ≠ 0) (u : ChoquardH1 N)
    (wj : Fin N → ChoquardH1 N)
    (hwj_val : ∀ j : Fin N, (W1p.value (wj j) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ choquardVirialWeight lam j x *
        ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ) :
    ⟪W1p.value u, W1p.value (∑ j : Fin N, wj j)⟫_ℝ =
      -∫ x : ℝ^[N], ((N : ℝ) * choquardVirialCutoff lam x +
          ⟪x, ∇ (choquardVirialCutoff lam) x⟫_ℝ) * (W1p.value u x ^ 2 / 2) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hu_sq : Integrable (fun x : ℝ^[N] ↦ (W1p.value u x) ^ 2) volume :=
    (W1p.memLp_value u).integrable_sq
  have hval_sum : W1p.value (∑ j : Fin N, wj j) = ∑ j : Fin N, W1p.value (wj j) := by
    simp only [← W1p.valueL_apply, map_sum]
  rw [hval_sum, inner_sum]
  have hterm : ∀ j : Fin N, ⟪W1p.value u, W1p.value (wj j)⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ x : ℝ^[N],
        lineDeriv ℝ (choquardVirialWeight lam j) x (b j) * (W1p.value u x) ^ 2 := fun j ↦ by
    have hinner : ⟪W1p.value u, W1p.value (wj j)⟫_ℝ =
        ∫ x : ℝ^[N], W1p.value u x * W1p.value (wj j) x := by
      simpa only [Opens.coe_top, setIntegral_univ] using W1p.inner_value_eq_setIntegral u (wj j)
    rw [hinner, show (∫ x : ℝ^[N], W1p.value u x * W1p.value (wj j) x) =
        ∫ x : ℝ^[N], choquardVirialWeight lam j x * W1p.value u x *
          ⟪W1p.gradient u x, b j⟫_ℝ from
      integral_congr_ae ((hwj_val j).mono fun x hx ↦ by simp only [hx]; ring)]
    exact integral_mul_value_mul_inner_gradient_eq
      (contDiff_choquardVirialWeight lam j) (hasCompactSupport_choquardVirialWeight hlam j) (b j) u
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum,
    sum_integral_lineDeriv_choquardVirialWeight_mul hlam hu_sq, neg_mul]
  congr 1
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)

private lemma integrable_grad_inner_basis_mul_grad_virialWeight {N : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (j : Fin N) (u : ChoquardH1 N) :
    Integrable (fun x : ℝ^[N] ↦
      ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ *
        ⟪W1p.gradient u x, ∇ (choquardVirialWeight lam j) x⟫_ℝ) volume := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hgu_m : AEStronglyMeasurable (W1p.gradient u : ℝ^[N] → ℝ^[N]) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.aestronglyMeasurable (W1p.gradient u)
  have hgu_sq : Integrable (fun x : ℝ^[N] ↦ ‖W1p.gradient u x‖ ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.gradient u)).norm.integrable_sq
  obtain ⟨K, _, _, hK_grad⟩ :=
    ((contDiff_choquardVirialWeight lam j).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).exists_abs_le_and_norm_gradient_le
      (hasCompactSupport_choquardVirialWeight hlam j)
  refine (hgu_sq.const_mul K).mono'
    ((hgu_m.inner aestronglyMeasurable_const).mul
      (hgu_m.inner (ContDiff.continuous_gradient (contDiff_choquardVirialWeight lam j)
        (by simp)).aestronglyMeasurable))
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |⟪W1p.gradient u x, b j⟫_ℝ| * |⟪W1p.gradient u x, ∇ (choquardVirialWeight lam j) x⟫_ℝ|
      ≤ (‖W1p.gradient u x‖ * ‖b j‖) *
          (‖W1p.gradient u x‖ * ‖∇ (choquardVirialWeight lam j) x‖) :=
        mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ (‖W1p.gradient u x‖ * 1) * (‖W1p.gradient u x‖ * K) := by
        rw [b.orthonormal.1 j]; gcongr; exact hK_grad x
    _ = K * ‖W1p.gradient u x‖ ^ 2 := by ring

private lemma choquard_virial_grad_term_A {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (u : ChoquardH1 N) (D : Fin N → ChoquardH1 N)
    (hD_val : ∀ j : Fin N, ∀ᵐ x : ℝ^[N], x ∈ closedBall (0 : ℝ^[N]) (2 / lam) →
      W1p.value (D j) x = ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ)
    (hD_symm : ∀ i j : Fin N, ∀ᵐ x : ℝ^[N], x ∈ closedBall (0 : ℝ^[N]) (2 / lam) →
      ⟪W1p.gradient (D j) x, EuclideanSpace.basisFun (Fin N) ℝ i⟫_ℝ =
        ⟪W1p.gradient (D i) x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ) :
    (∑ j : Fin N, ∫ x : ℝ^[N], choquardVirialWeight lam j x *
        ⟪W1p.gradient u x, W1p.gradient (D j) x⟫_ℝ) =
      -(1 / 2 : ℝ) * ∫ x : ℝ^[N], ((N : ℝ) * choquardVirialCutoff lam x +
          ⟪x, ∇ (choquardVirialCutoff lam) x⟫_ℝ) * ‖W1p.gradient u x‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hgu_sq : Integrable (fun x : ℝ^[N] ↦ ‖W1p.gradient u x‖ ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.gradient u)).norm.integrable_sq
  have hint_ij : ∀ j i : Fin N, Integrable
      (fun x : ℝ^[N] ↦ choquardVirialWeight lam j x * W1p.value (D i) x *
        ⟪W1p.gradient (D i) x, b j⟫_ℝ) volume := fun j i ↦ by
    obtain ⟨K, _, hK_val, _⟩ :=
      ((contDiff_choquardVirialWeight lam j).of_le
        (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).exists_abs_le_and_norm_gradient_le
        (hasCompactSupport_choquardVirialWeight hlam.ne' j)
    have hb_m : AEStronglyMeasurable (W1p.gradient (D i) : ℝ^[N] → ℝ^[N]) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.aestronglyMeasurable (W1p.gradient (D i))
    have hdom : Integrable (fun x : ℝ^[N] ↦ ‖W1p.value (D i) x‖ * ‖W1p.gradient (D i) x‖)
        volume := by
      have h1 : Integrable (fun x : ℝ^[N] ↦ ‖W1p.value (D i) x‖ * ‖W1p.gradient (D i) x‖)
          (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
        (Lp.memLp (W1p.value (D i))).norm.integrable_mul (Lp.memLp (W1p.gradient (D i))).norm
      simpa only [Opens.coe_top, Measure.restrict_univ] using h1
    refine (hdom.const_mul K).mono'
      (((contDiff_choquardVirialWeight lam j).continuous.aestronglyMeasurable.mul
        (W1p.memLp_value (D i)).aestronglyMeasurable).mul
        (hb_m.inner aestronglyMeasurable_const))
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    calc |choquardVirialWeight lam j x| * |W1p.value (D i) x| *
          |⟪W1p.gradient (D i) x, b j⟫_ℝ|
        ≤ K * |W1p.value (D i) x| * (‖W1p.gradient (D i) x‖ * ‖b j‖) := by
          gcongr
          · exact hK_val x
          · exact abs_real_inner_le_norm _ _
      _ = K * (|W1p.value (D i) x| * ‖W1p.gradient (D i) x‖) := by
          rw [b.orthonormal.1 j]; ring
  have hterm_j : ∀ j : Fin N, ∫ x : ℝ^[N], choquardVirialWeight lam j x *
        ⟪W1p.gradient u x, W1p.gradient (D j) x⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ x : ℝ^[N], lineDeriv ℝ (choquardVirialWeight lam j) x (b j) *
        ‖W1p.gradient u x‖ ^ 2 := fun j ↦ by
    have hexpand : ∫ x : ℝ^[N], choquardVirialWeight lam j x *
          ⟪W1p.gradient u x, W1p.gradient (D j) x⟫_ℝ =
        ∑ i : Fin N, ∫ x : ℝ^[N], choquardVirialWeight lam j x * W1p.value (D i) x *
          ⟪W1p.gradient (D i) x, b j⟫_ℝ := by
      rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint_ij j i)]
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr hD_val, ae_all_iff.mpr (fun i ↦ hD_symm i j)]
        with x hdv hds
      by_cases hxS : x ∈ closedBall (0 : ℝ^[N]) (2 / lam)
      · rw [← b.sum_inner_mul_inner (W1p.gradient u x) (W1p.gradient (D j) x), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_comm (W1p.gradient (D j) x) (b i), ← hdv i hxS, hds i hxS]
        ring
      · have h0 : choquardVirialWeight lam j x = 0 :=
          image_eq_zero_of_notMem_tsupport
            (fun hmem ↦ hxS (tsupport_choquardVirialWeight_subset hlam j hmem))
        simp [h0]
    rw [hexpand, Finset.sum_congr rfl fun i _ ↦
      integral_mul_value_mul_inner_gradient_eq (contDiff_choquardVirialWeight lam j)
        (hasCompactSupport_choquardVirialWeight hlam.ne' j) (b j) (D i), ← Finset.mul_sum]
    congr 1
    rw [← integral_finsetSum Finset.univ (fun i _ ↦
      integrable_lineDeriv_choquardVirialWeight_mul hlam.ne' j
        (W1p.memLp_value (D i)).integrable_sq)]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hD_val] with x hdv
    change (∑ i : Fin N, lineDeriv ℝ (choquardVirialWeight lam j) x (b j) *
      (W1p.value (D i) x) ^ 2) = _
    rw [← Finset.mul_sum]
    by_cases hxS : x ∈ closedBall (0 : ℝ^[N]) (2 / lam)
    · congr 1
      have hnorm := b.sum_inner_mul_inner (W1p.gradient u x) (W1p.gradient u x)
      rw [real_inner_self_eq_norm_sq] at hnorm
      rw [← hnorm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hdv i hxS, real_inner_comm (b i) (W1p.gradient u x), sq]
    · have h0 : lineDeriv ℝ (choquardVirialWeight lam j) x (b j) = 0 :=
        lineDeriv_of_notMem_tsupport
          (fun hmem ↦ hxS (tsupport_choquardVirialWeight_subset hlam j hmem)) (b j)
      simp [h0]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm_j j, ← Finset.mul_sum,
    sum_integral_lineDeriv_choquardVirialWeight_mul hlam.ne' hgu_sq]

private lemma integrable_grad_choquardVirialCutoff_cross {N : ℕ} (lam : ℝ) (u : ChoquardH1 N) :
    Integrable (fun x : ℝ^[N] ↦
      ⟪∇ (choquardVirialCutoff lam) x, W1p.gradient u x⟫_ℝ * ⟪x, W1p.gradient u x⟫_ℝ) volume := by
  obtain ⟨C, _, hC⟩ := exists_norm_mul_gradient_choquardVirialCutoff_le N
  have hgu_m : AEStronglyMeasurable (W1p.gradient u : ℝ^[N] → ℝ^[N]) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.aestronglyMeasurable (W1p.gradient u)
  have hgu_sq : Integrable (fun x : ℝ^[N] ↦ ‖W1p.gradient u x‖ ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.gradient u)).norm.integrable_sq
  refine (hgu_sq.const_mul C).mono'
    (((ContDiff.continuous_gradient (contDiff_choquardVirialCutoff lam)
      (by simp)).aestronglyMeasurable.inner hgu_m).mul
      (continuous_id.aestronglyMeasurable.inner hgu_m))
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |⟪∇ (choquardVirialCutoff lam) x, W1p.gradient u x⟫_ℝ| * |⟪x, W1p.gradient u x⟫_ℝ|
      ≤ (‖∇ (choquardVirialCutoff lam) x‖ * ‖W1p.gradient u x‖) *
          (‖x‖ * ‖W1p.gradient u x‖) :=
        mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (‖x‖ * ‖∇ (choquardVirialCutoff lam) x‖) * ‖W1p.gradient u x‖ ^ 2 := by ring
    _ ≤ C * ‖W1p.gradient u x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hC lam x) (sq_nonneg _)

private lemma choquard_virial_grad_term_B {N : ℕ} {lam : ℝ} (hlam : lam ≠ 0) (u : ChoquardH1 N) :
    (∑ j : Fin N, ∫ x : ℝ^[N],
        ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ *
          ⟪W1p.gradient u x, ∇ (choquardVirialWeight lam j) x⟫_ℝ) =
      (∫ x : ℝ^[N], choquardVirialCutoff lam x * ‖W1p.gradient u x‖ ^ 2) +
        ∫ x : ℝ^[N], ⟪∇ (choquardVirialCutoff lam) x, W1p.gradient u x⟫_ℝ *
          ⟪x, W1p.gradient u x⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hgu_sq : Integrable (fun x : ℝ^[N] ↦ ‖W1p.gradient u x‖ ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.gradient u)).norm.integrable_sq
  rw [← integral_finsetSum Finset.univ
      (fun j _ ↦ integrable_grad_inner_basis_mul_grad_virialWeight hlam j u),
    ← integral_add (integrable_choquardVirialCutoff_mul lam hgu_sq)
      (integrable_grad_choquardVirialCutoff_cross lam u)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hinner_j : ∀ j : Fin N,
      ⟪W1p.gradient u x, b j⟫_ℝ * ⟪W1p.gradient u x, ∇ (choquardVirialWeight lam j) x⟫_ℝ =
      choquardVirialCutoff lam x * (⟪W1p.gradient u x, b j⟫_ℝ * ⟪b j, W1p.gradient u x⟫_ℝ) +
      ⟪∇ (choquardVirialCutoff lam) x, W1p.gradient u x⟫_ℝ *
        (⟪x, b j⟫_ℝ * ⟪b j, W1p.gradient u x⟫_ℝ) := fun j ↦ by
    have hc : ⟪W1p.gradient u x, ∇ (choquardVirialWeight lam j) x⟫_ℝ =
        ⟪∇ (choquardVirialWeight lam j) x, W1p.gradient u x⟫_ℝ := real_inner_comm _ _
    rw [hc, inner_gradient_choquardVirialWeight, real_inner_comm (W1p.gradient u x) (b j)]
    ring
  change (∑ j : Fin N, ⟪W1p.gradient u x, b j⟫_ℝ *
      ⟪W1p.gradient u x, ∇ (choquardVirialWeight lam j) x⟫_ℝ) = _
  rw [Finset.sum_congr rfl fun j _ ↦ hinner_j j, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, b.sum_inner_mul_inner, b.sum_inner_mul_inner, real_inner_self_eq_norm_sq]

private lemma choquard_virial_grad_term {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (u : ChoquardH1 N) (D wj : Fin N → ChoquardH1 N)
    (hD_val : ∀ j : Fin N, ∀ᵐ x : ℝ^[N], x ∈ closedBall (0 : ℝ^[N]) (2 / lam) →
      W1p.value (D j) x = ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ)
    (hD_symm : ∀ i j : Fin N, ∀ᵐ x : ℝ^[N], x ∈ closedBall (0 : ℝ^[N]) (2 / lam) →
      ⟪W1p.gradient (D j) x, EuclideanSpace.basisFun (Fin N) ℝ i⟫_ℝ =
        ⟪W1p.gradient (D i) x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ)
    (hwj_grad : ∀ j : Fin N, (W1p.gradient (wj j) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ choquardVirialWeight lam j x • W1p.gradient (D j) x +
        ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ •
          ∇ (choquardVirialWeight lam j) x) :
    ⟪W1p.gradient u, W1p.gradient (∑ j : Fin N, wj j)⟫_ℝ =
      -(∫ x : ℝ^[N], (((N : ℝ) - 2) * choquardVirialCutoff lam x +
          ⟪x, ∇ (choquardVirialCutoff lam) x⟫_ℝ) * (‖W1p.gradient u x‖ ^ 2 / 2)) +
        ∫ x : ℝ^[N], ⟪∇ (choquardVirialCutoff lam) x, W1p.gradient u x⟫_ℝ *
          ⟪x, W1p.gradient u x⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hgu_sq : Integrable (fun x : ℝ^[N] ↦ ‖W1p.gradient u x‖ ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.gradient u)).norm.integrable_sq
  have hgrad_sum : W1p.gradient (∑ j : Fin N, wj j) = ∑ j : Fin N, W1p.gradient (wj j) := by
    simp only [← W1p.gradientL_apply, map_sum]
  rw [hgrad_sum, inner_sum]
  have hsplit : ∀ j : Fin N, ⟪W1p.gradient u, W1p.gradient (wj j)⟫_ℝ =
      (∫ x : ℝ^[N], choquardVirialWeight lam j x *
        ⟪W1p.gradient u x, W1p.gradient (D j) x⟫_ℝ) +
      (∫ x : ℝ^[N], ⟪W1p.gradient u x, b j⟫_ℝ *
        ⟪W1p.gradient u x, ∇ (choquardVirialWeight lam j) x⟫_ℝ) := fun j ↦ by
    obtain ⟨K, _, hK_val, _⟩ :=
      ((contDiff_choquardVirialWeight lam j).of_le
        (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).exists_abs_le_and_norm_gradient_le
        (hasCompactSupport_choquardVirialWeight hlam.ne' j)
    have hint_A : Integrable
        (fun x : ℝ^[N] ↦ choquardVirialWeight lam j x *
          ⟪W1p.gradient u x, W1p.gradient (D j) x⟫_ℝ) volume := by
      have h1 : Integrable (fun x : ℝ^[N] ↦ ⟪W1p.gradient u x, W1p.gradient (D j) x⟫_ℝ)
          volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (W1p.gradient u) (W1p.gradient (D j))
      refine (h1.norm.const_mul K).mono'
        ((contDiff_choquardVirialWeight lam j).continuous.aestronglyMeasurable.mul
          h1.aestronglyMeasurable)
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hK_val x) (abs_nonneg _)
    rw [MeasureTheory.L2.inner_def]
    simp only [Opens.coe_top, setIntegral_univ]
    rw [← integral_add hint_A (integrable_grad_inner_basis_mul_grad_virialWeight hlam.ne' j u)]
    refine integral_congr_ae ?_
    filter_upwards [hwj_grad j] with x hx
    rw [hx, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib,
    choquard_virial_grad_term_A hlam u D hD_val hD_symm, choquard_virial_grad_term_B hlam.ne' u]
  have hcomb : -(1 / 2 : ℝ) *
        (∫ x : ℝ^[N], ((N : ℝ) * choquardVirialCutoff lam x +
          ⟪x, ∇ (choquardVirialCutoff lam) x⟫_ℝ) * ‖W1p.gradient u x‖ ^ 2) +
      (∫ x : ℝ^[N], choquardVirialCutoff lam x * ‖W1p.gradient u x‖ ^ 2) =
      -∫ x : ℝ^[N], (((N : ℝ) - 2) * choquardVirialCutoff lam x +
        ⟪x, ∇ (choquardVirialCutoff lam) x⟫_ℝ) * (‖W1p.gradient u x‖ ^ 2 / 2) := by
    have h1 := integrable_choquardVirialCutoff_linear_mul (N : ℝ) lam hgu_sq
    have h2 := integrable_choquardVirialCutoff_mul lam hgu_sq
    rw [← integral_const_mul, ← integral_add (h1.const_mul (-(1 / 2 : ℝ))) h2, ← integral_neg]
    exact integral_congr_ae (.of_forall fun x ↦ by
      change (-(1 / 2 : ℝ)) * (((N : ℝ) * choquardVirialCutoff lam x +
          ⟪x, ∇ (choquardVirialCutoff lam) x⟫_ℝ) * ‖W1p.gradient u x‖ ^ 2) +
          choquardVirialCutoff lam x * ‖W1p.gradient u x‖ ^ 2 =
        -((((N : ℝ) - 2) * choquardVirialCutoff lam x +
          ⟪x, ∇ (choquardVirialCutoff lam) x⟫_ℝ) * (‖W1p.gradient u x‖ ^ 2 / 2))
      ring)
  linarith [hcomb]

private lemma weakSol_pairing_compactSupport_h1 {N : ℕ} {α p q : ℝ} {u w : ChoquardH1 N}
    (hu : IsChoquardWeakSol α p q u) (hu2 : IsChoquardLocH2 u)
    {r : ℝ} (hr : 0 < r)
    (hw_supp : ∀ᵐ x : ℝ^[N], x ∉ closedBall (0 : ℝ^[N]) r → W1p.value w x = 0) :
    Integrable (fun x ↦ choquardNonlinearity α p q (W1p.value u) x * W1p.value w x) volume ∧
      ⟪W1p.gradient u, W1p.gradient w⟫_ℝ + ⟪W1p.value u, W1p.value w⟫_ℝ =
        ∫ x, choquardNonlinearity α p q (W1p.value u) x * W1p.value w x := by
  let lam' : ℝ := (2 * r)⁻¹
  have hlam'_pos : 0 < lam' := inv_pos.mpr (by positivity)
  let χ : ℝ^[N] → ℝ := choquardVirialCutoff lam'
  have hχ_smooth : ContDiff ℝ ∞ χ := contDiff_choquardVirialCutoff lam'
  have hχ_cpt : HasCompactSupport χ := hasCompactSupport_choquardVirialCutoff hlam'_pos.ne'
  obtain ⟨M, hM0, hχ_val, hχ_grad⟩ :=
    (hχ_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).exists_abs_le_and_norm_gradient_le
      hχ_cpt
  have hχ_one : ∀ x ∈ closedBall (0 : ℝ^[N]) r, χ x = 1 := fun x hx ↦ by
    apply choquardVirialCutoff_eq_one_of_abs_mul_norm_le
    rw [abs_of_pos hlam'_pos]
    calc (2 * r)⁻¹ * ‖x‖ ≤ (2 * r)⁻¹ * r :=
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hlam'_pos.le
      _ = 1 / 2 := by have := hr.ne'; field_simp
      _ ≤ 1 := by norm_num
  let R' : ℝ := 4 * r + 1
  have hχ_zero : ∀ x ∉ ball (0 : ℝ^[N]) R', χ x = 0 := fun x hx ↦ by
    have hx' : R' ≤ ‖x‖ := by simpa only [mem_ball_zero_iff, not_lt] using hx
    apply choquardVirialCutoff_eq_zero_of_le_norm hlam'_pos
    have h2 : 2 / lam' = 4 * r := by dsimp only [lam']; have := hr.ne'; field_simp; ring
    linarith [h2, hx']
  let Sχ : ChoquardH1 N →L[ℝ] ChoquardH1 N :=
    W1p.contDiffSMulL χ hχ_smooth hM0 (fun x _ ↦ hχ_val x) (fun x _ ↦ hχ_grad x)
  have hLw : Sχ w = w := by
    rw [W1p.contDiffSMulL_apply]
    refine W1p.ext_value (Lp.ext ?_)
    have hsmul := W1p.value_contDiffSMul_ae (mu := volume) (Omega := ⊤Ω[N]) (p := 2)
      hχ_smooth hM0 (fun x _ ↦ hχ_val x) (fun x _ ↦ hχ_grad x) w
    simp only [Opens.coe_top, Measure.restrict_univ] at hsmul ⊢
    filter_upwards [hsmul, hw_supp] with x hx1 hx0
    rw [hx1, smul_eq_mul]
    by_cases hxr : x ∈ closedBall (0 : ℝ^[N]) r
    · rw [hχ_one x hxr, one_mul]
    · rw [hx0 hxr, mul_zero]
  obtain ⟨u_seq, hu_range, hu_tendsto⟩ :=
    mem_closure_iff_seq_limit.mp (W1p.denseRange_ofTestFunctionₗ_top (by norm_num) w)
  choose φ hφ using hu_range
  let Ψ : ℕ → 𝓓(⊤Ω[N], ℝ) := fun k ↦
    ⟨χ * (φ k : ℝ^[N] → ℝ), hχ_smooth.mul (φ k).contDiff, (φ k).hasCompactSupport.mul_left,
      subset_univ _⟩
  have hΨ_eq : ∀ k : ℕ, W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (Ψ k) = Sχ (u_seq k) := fun k ↦ by
    rw [← hφ k, W1p.contDiffSMulL_apply]
    exact (W1p.contDiffSMul_ofTestFunctionₗ hχ_smooth hM0 (fun x _ ↦ hχ_val x)
      (fun x _ ↦ hχ_grad x) (φ k) (Ψ k) rfl).symm
  have hΨ_tendsto : Tendsto (fun k ↦ W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (Ψ k)) atTop (𝓝 w) := by
    simp_rw [hΨ_eq]
    simpa only [Function.comp_def, hLw] using (Sχ.continuous.tendsto w).comp hu_tendsto
  let B' : Opens ℝ^[N] := ⟨ball (0 : ℝ^[N]) R', isOpen_ball⟩
  let F : ℝ^[N] → ℝ := choquardNonlinearity α p q (W1p.value u)
  have hF_L2 : MemLp F 2 (volume.restrict (B' : Set ℝ^[N])) :=
    memLp_choquardNonlinearity_ball_of_locH2 hu hu2 R'
  have hw_out_B' : ∀ᵐ x : ℝ^[N], x ∉ (B' : Set ℝ^[N]) → W1p.value w x = 0 := by
    filter_upwards [hw_supp] with x hx hxB'
    refine hx fun hxr ↦ hxB' ?_
    change x ∈ ball (0 : ℝ^[N]) R'
    rw [mem_ball_zero_iff]
    have : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp hxr
    dsimp only [R']
    linarith
  have hae_ind : ((B' : Set ℝ^[N]).indicator (fun x ↦ F x * W1p.value w x)) =ᵐ[volume]
      fun x ↦ F x * W1p.value w x := by
    filter_upwards [hw_out_B'] with x hx
    by_cases hxB' : x ∈ (B' : Set ℝ^[N])
    · exact indicator_of_mem hxB' _
    · rw [indicator_of_notMem hxB', hx hxB', mul_zero]
  have hint_Fw : Integrable (fun x ↦ F x * W1p.value w x) volume :=
    ((integrable_indicator_iff measurableSet_ball).mpr
      (hF_L2.integrable_mul ((W1p.memLp_value w).restrict (B' : Set ℝ^[N])))).congr hae_ind
  refine ⟨hint_Fw, ?_⟩
  have hstep : ∀ k : ℕ,
      ⟪W1p.gradient u, W1p.gradient (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (Ψ k))⟫_ℝ +
        ⟪W1p.value u, W1p.value (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (Ψ k))⟫_ℝ =
      ⟪hF_L2.toLp F,
        W1p.value (W1p.restrictL (Omega := ⊤Ω[N]) (U := B') le_top
          (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (Ψ k)))⟫_ℝ := by
    intro k
    have hsol := ((isChoquardWeakSol_iff.mp hu).2 (Ψ k) (Ψ k).contDiff (Ψ k).hasCompactSupport).2
    have hg_eq : ⟪W1p.gradient u, W1p.gradient (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (Ψ k))⟫_ℝ =
        ∫ x, ⟪W1p.gradient u x, ∇ (Ψ k : ℝ^[N] → ℝ) x⟫_ℝ := by
      rw [MeasureTheory.L2.inner_def]
      simp only [Opens.coe_top, setIntegral_univ]
      have hae : ∀ᵐ x : ℝ^[N],
          W1p.gradient (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (Ψ k)) x = ∇ (Ψ k : ℝ^[N] → ℝ) x := by
        rw [W1p.gradient_ofTestFunctionₗ]
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          gradientTestFunctionLp_apply_ae (mu := volume) 2 (Ψ k)
      exact integral_congr_ae (hae.mono fun x hx ↦ by simp only [hx])
    have hv_eq : ⟪W1p.value u, W1p.value (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (Ψ k))⟫_ℝ =
        ∫ x, W1p.value u x * (Ψ k : ℝ^[N] → ℝ) x := by
      have h1 := W1p.inner_value_eq_setIntegral u (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (Ψ k))
      simp only [Opens.coe_top, setIntegral_univ] at h1
      have hae := W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) (Ψ k)
      simp only [Opens.coe_top, Measure.restrict_univ] at hae
      exact h1.trans (integral_congr_ae (hae.mono fun x hx ↦ congrArg (W1p.value u x * ·) hx))
    have hrhs_eq : ⟪hF_L2.toLp F,
          W1p.value (W1p.restrictL (Omega := ⊤Ω[N]) (U := B') le_top
            (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (Ψ k)))⟫_ℝ =
        ∫ x, F x * (Ψ k : ℝ^[N] → ℝ) x := by
      rw [MeasureTheory.L2.inner_def]
      have hres_ae := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
        (Omega := ⊤Ω[N]) (U := B') le_top (Ψ k)
      have hset : (∫ x in (B' : Set ℝ^[N]),
          ⟪(hF_L2.toLp F) x,
            W1p.value (W1p.restrictL (Omega := ⊤Ω[N]) (U := B') le_top
              (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (Ψ k))) x⟫_ℝ) =
          ∫ x in (B' : Set ℝ^[N]), F x * (Ψ k : ℝ^[N] → ℝ) x := by
        refine integral_congr_ae ?_
        filter_upwards [hF_L2.coeFn_toLp, hres_ae] with x hxF hxΨ
        rw [RCLike.inner_apply, conj_trivial, hxF, hxΨ, mul_comm]
      rw [hset]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxB' ↦ ?_
      change F x * (χ x * (φ k : ℝ^[N] → ℝ) x) = 0
      rw [hχ_zero x hxB', zero_mul, mul_zero]
    rw [hg_eq, hv_eq, hrhs_eq]
    exact hsol
  have hlhs_lim : Tendsto
      (fun k ↦ ⟪W1p.gradient u, W1p.gradient (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (Ψ k))⟫_ℝ +
        ⟪W1p.value u, W1p.value (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (Ψ k))⟫_ℝ)
      atTop (𝓝 (⟪W1p.gradient u, W1p.gradient w⟫_ℝ + ⟪W1p.value u, W1p.value w⟫_ℝ)) := by
    have hg := ((innerSL ℝ (W1p.gradient u)).continuous.comp
      W1p.gradientL.continuous |>.tendsto w).comp hΨ_tendsto
    have hv := ((innerSL ℝ (W1p.value u)).continuous.comp
      W1p.valueL.continuous |>.tendsto w).comp hΨ_tendsto
    simpa only [Function.comp_def, innerSL_apply_apply, W1p.gradientL_apply,
      W1p.valueL_apply] using hg.add hv
  let wB' := W1p.value (W1p.restrictL (Omega := ⊤Ω[N]) (U := B') le_top w)
  have hrhs_lim : Tendsto
      (fun k ↦ ⟪hF_L2.toLp F,
        W1p.value (W1p.restrictL (Omega := ⊤Ω[N]) (U := B') le_top
          (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (Ψ k)))⟫_ℝ)
      atTop (𝓝 ⟪hF_L2.toLp F, wB'⟫_ℝ) := by
    have hc := ((innerSL ℝ (hF_L2.toLp F)).continuous.comp
      ((W1p.valueL (mu := volume) (Omega := B') (p := 2)).comp
        (W1p.restrictL (Omega := ⊤Ω[N]) (U := B') le_top)).continuous).tendsto w
    simpa only [Function.comp_def, innerSL_apply_apply, ContinuousLinearMap.comp_apply,
      W1p.valueL_apply] using hc.comp hΨ_tendsto
  have heq_lim := tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun k ↦ (hstep k).symm)
  rw [heq_lim, MeasureTheory.L2.inner_def]
  have hset_w : (∫ x in (B' : Set ℝ^[N]), ⟪(hF_L2.toLp F) x, wB' x⟫_ℝ) =
      ∫ x in (B' : Set ℝ^[N]), F x * W1p.value w x := by
    refine integral_congr_ae ?_
    filter_upwards [hF_L2.coeFn_toLp,
      W1p.value_restrictL_ae (Omega := ⊤Ω[N]) (U := B') le_top w] with x hxF hxw
    rw [RCLike.inner_apply, conj_trivial, hxF, show wB' x = W1p.value w x from hxw, mul_comm]
  rw [hset_w, show (B' : Set ℝ^[N]) = ball (0 : ℝ^[N]) R' from rfl,
    ← integral_indicator measurableSet_ball]
  exact integral_congr_ae hae_ind

/-- **Exact finite-scale virial multiplier identity for the Choquard equation.**
For any weak solution $u \in H^1(\mathbb{R}^N)$ satisfying `IsChoquardLocH2 u` and any cutoff scale
$\lambda > 0$, the virial pairing against $\varphi_\lambda(x) \langle x, \nabla u(x) \rangle$ is
integrable on $\mathbb{R}^N$ and equals the exact localized Pohozaev–virial left-hand side
including the annulus cross term. -/
theorem choquard_virial_cutoff_identity {N : ℕ} {α p q : ℝ} {u : ChoquardH1 N}
    (hu : IsChoquardWeakSol α p q u) (hu2 : IsChoquardLocH2 u) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun x ↦ choquardNonlinearity α p q (W1p.value u) x *
        (choquardVirialCutoff lam x * ⟪x, W1p.gradient u x⟫_ℝ)) volume ∧
      -(∫ x, (((N : ℝ) - 2) * choquardVirialCutoff lam x +
            ⟪x, ∇ (choquardVirialCutoff lam) x⟫_ℝ) * (‖W1p.gradient u x‖ ^ 2 / 2)) +
        (∫ x, ⟪∇ (choquardVirialCutoff lam) x, W1p.gradient u x⟫_ℝ *
            ⟪x, W1p.gradient u x⟫_ℝ) -
        (∫ x, ((N : ℝ) * choquardVirialCutoff lam x +
            ⟪x, ∇ (choquardVirialCutoff lam) x⟫_ℝ) * (W1p.value u x ^ 2 / 2)) =
      ∫ x, choquardNonlinearity α p q (W1p.value u) x *
        (choquardVirialCutoff lam x * ⟪x, W1p.gradient u x⟫_ℝ) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  let r : ℝ := 2 / lam
  have hr : 0 < r := div_pos two_pos hlam
  let R : ℝ := r + 1
  let B : Opens ℝ^[N] := ⟨ball (0 : ℝ^[N]) R, isOpen_ball⟩
  obtain ⟨d, hd_val, hd_symm⟩ := hu2.exists_ball_coord_derivs (by positivity : 0 < R)
  let S : Set ℝ^[N] := closedBall (0 : ℝ^[N]) (r + 1 / 2)
  have hSB : S ⊆ (B : Set ℝ^[N]) := closedBall_subset_ball (by dsimp only [R]; linarith)
  have hSr : closedBall (0 : ℝ^[N]) r ⊆ S := closedBall_subset_closedBall (by linarith)
  choose D hD_v hD_g using fun j : Fin N ↦
    W1p.exists_top_value_gradient_ae_eq_on_of_isCompact (by norm_num) (d j)
      (isCompact_closedBall _ _) hSB
  have hD_val : ∀ j : Fin N, ∀ᵐ x : ℝ^[N], x ∈ closedBall (0 : ℝ^[N]) r →
      W1p.value (D j) x = ⟪W1p.gradient u x, b j⟫_ℝ := fun j ↦ by
    filter_upwards [hD_v j, (ae_restrict_iff' measurableSet_ball).mp (hd_val j)] with x h1 h2 hxr
    exact (h1 (hSr hxr)).trans (h2 (hSB (hSr hxr)))
  have hD_symm : ∀ i j : Fin N, ∀ᵐ x : ℝ^[N], x ∈ closedBall (0 : ℝ^[N]) r →
      ⟪W1p.gradient (D j) x, b i⟫_ℝ = ⟪W1p.gradient (D i) x, b j⟫_ℝ := fun i j ↦ by
    filter_upwards [hD_g j, hD_g i,
      (ae_restrict_iff' measurableSet_ball).mp (hd_symm i j)] with x hj hi hs hxr
    rw [hj (hSr hxr), hi (hSr hxr), hs (hSB (hSr hxr))]
  choose K hK hK_val hK_grad using fun j : Fin N ↦
    ((contDiff_choquardVirialWeight lam j).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).exists_abs_le_and_norm_gradient_le
      (hasCompactSupport_choquardVirialWeight hlam.ne' j)
  let wj : Fin N → ChoquardH1 N := fun j ↦
    W1p.contDiffSMul (choquardVirialWeight lam j) (contDiff_choquardVirialWeight lam j) (hK j)
      (fun x _ ↦ hK_val j x) (fun x _ ↦ hK_grad j x) (D j)
  have hwj_val : ∀ j : Fin N, (W1p.value (wj j) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ choquardVirialWeight lam j x * ⟪W1p.gradient u x, b j⟫_ℝ := fun j ↦ by
    have h1 := W1p.value_contDiffSMul_ae (mu := volume) (Omega := ⊤Ω[N]) (p := 2)
      (contDiff_choquardVirialWeight lam j) (hK j)
      (fun x _ ↦ hK_val j x) (fun x _ ↦ hK_grad j x) (D j)
    simp only [Opens.coe_top, Measure.restrict_univ] at h1
    filter_upwards [h1, hD_val j] with x hx1 hxd
    rw [hx1, smul_eq_mul]
    by_cases hxr : x ∈ closedBall (0 : ℝ^[N]) r
    · rw [hxd hxr]
    · simp [image_eq_zero_of_notMem_tsupport
        (fun hmem ↦ hxr (tsupport_choquardVirialWeight_subset hlam j hmem))]
  have hwj_grad : ∀ j : Fin N, (W1p.gradient (wj j) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ choquardVirialWeight lam j x • W1p.gradient (D j) x +
        ⟪W1p.gradient u x, b j⟫_ℝ • ∇ (choquardVirialWeight lam j) x := fun j ↦ by
    have h1 := W1p.gradient_contDiffSMul_ae (mu := volume) (Omega := ⊤Ω[N]) (p := 2)
      (contDiff_choquardVirialWeight lam j) (hK j)
      (fun x _ ↦ hK_val j x) (fun x _ ↦ hK_grad j x) (D j)
    simp only [Opens.coe_top, Measure.restrict_univ] at h1
    filter_upwards [h1, hD_val j] with x hx1 hxd
    rw [hx1]
    by_cases hxr : x ∈ closedBall (0 : ℝ^[N]) r
    · rw [hxd hxr]
    · have hg0 : ∇ (choquardVirialWeight lam j) x = 0 := by
        rw [← norm_eq_zero, norm_gradient_eq_norm_fderiv, fderiv_of_notMem_tsupport ℝ
          (fun hmem ↦ hxr (tsupport_choquardVirialWeight_subset hlam j hmem)), norm_zero]
      simp [hg0]
  let w : ChoquardH1 N := ∑ j : Fin N, wj j
  have hw_val_ae : (W1p.value w : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ choquardVirialCutoff lam x * ⟪x, W1p.gradient u x⟫_ℝ := by
    have hsum := W1p.value_finsetSum_ae (mu := volume) (Omega := ⊤Ω[N]) (p := 2) Finset.univ wj
    simp only [Opens.coe_top, Measure.restrict_univ] at hsum
    filter_upwards [hsum, ae_all_iff.mpr hwj_val] with x hxs hxj
    dsimp only [w] at hxs ⊢
    rw [hxs, Finset.sum_congr rfl fun j _ ↦ show W1p.value (wj j) x =
        choquardVirialCutoff lam x * (⟪x, b j⟫_ℝ * ⟪b j, W1p.gradient u x⟫_ℝ) by
      rw [hxj j, choquardVirialWeight, real_inner_comm (W1p.gradient u x) (b j)]; ring,
      ← Finset.mul_sum, b.sum_inner_mul_inner]
  have hw_supp : ∀ᵐ x : ℝ^[N], x ∉ closedBall (0 : ℝ^[N]) r → W1p.value w x = 0 := by
    filter_upwards [hw_val_ae] with x hx hxr
    have hx' : 2 / lam < ‖x‖ := by simpa only [mem_closedBall_zero_iff, not_le, r] using hxr
    rw [hx, choquardVirialCutoff_eq_zero_of_le_norm hlam hx'.le, zero_mul]
  obtain ⟨hint_Fw, hpair⟩ := weakSol_pairing_compactSupport_h1 hu hu2 hr hw_supp
  refine ⟨hint_Fw.congr (hw_val_ae.mono fun x hx ↦ congrArg (_ * ·) hx), ?_⟩
  rw [← integral_congr_ae (hw_val_ae.mono fun x hx ↦ congrArg (_ * ·) hx), ← hpair,
    choquard_virial_grad_term hlam u D wj hD_val hD_symm hwj_grad,
    choquard_virial_mass_term hlam.ne' u wj hwj_val]
  ring

private lemma eventually_abs_mul_norm_lt_one {N : ℕ} {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop (𝓝 0)) (x : ℝ^[N]) :
    ∀ᶠ n in atTop, |lam n| * ‖x‖ < 1 := by
  have ht : Tendsto (fun n ↦ |lam n| * ‖x‖) atTop (𝓝 (|(0 : ℝ)| * ‖x‖)) :=
    hlam.abs.mul_const ‖x‖
  rw [abs_zero, zero_mul] at ht
  exact ht.eventually (isOpen_Iio.mem_nhds zero_lt_one)

private lemma tendsto_integral_choquardVirialCutoff_linear_mul {N : ℕ} (c : ℝ)
    {g : ℝ^[N] → ℝ} (hg : Integrable g volume) {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x : ℝ^[N],
        (c * choquardVirialCutoff (lam n) x +
          ⟪x, ∇ (choquardVirialCutoff (lam n)) x⟫_ℝ) * g x)
      atTop (𝓝 (c * ∫ x : ℝ^[N], g x)) := by
  obtain ⟨C, _, hC⟩ := exists_norm_mul_gradient_choquardVirialCutoff_le N
  have hlim : Tendsto (fun n ↦ ∫ x : ℝ^[N],
        (c * choquardVirialCutoff (lam n) x +
          ⟪x, ∇ (choquardVirialCutoff (lam n)) x⟫_ℝ) * g x)
      atTop (𝓝 (∫ x : ℝ^[N], c * g x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (|c| + C) * ‖g x‖)
      (fun n ↦ (integrable_choquardVirialCutoff_linear_mul c (lam n) hg).aestronglyMeasurable)
      (hg.norm.const_mul (|c| + C))
      (fun n ↦ .of_forall fun x ↦ ?_)
      (.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (g x)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc |c * choquardVirialCutoff (lam n) x + ⟪x, ∇ (choquardVirialCutoff (lam n)) x⟫_ℝ|
          ≤ |c * choquardVirialCutoff (lam n) x| +
              |⟪x, ∇ (choquardVirialCutoff (lam n)) x⟫_ℝ| := abs_add_le _ _
        _ ≤ |c| * 1 + C := by
            refine add_le_add ?_ ((abs_real_inner_le_norm _ _).trans (hC (lam n) x))
            rw [abs_mul, abs_of_nonneg (choquardVirialCutoff_nonneg (lam n) x)]
            exact mul_le_mul_of_nonneg_left (choquardVirialCutoff_le_one (lam n) x) (abs_nonneg c)
        _ = |c| + C := by ring
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_abs_mul_norm_lt_one hlam x] with n hn
      rw [choquardVirialCutoff_eq_one_of_abs_mul_norm_le hn.le,
        gradient_choquardVirialCutoff_eq_zero_of_abs_mul_norm_lt hn, inner_zero_right, mul_one,
        add_zero]
  simpa only [integral_const_mul] using hlim

private lemma tendsto_integral_choquardVirialCutoff_cross {N : ℕ} (u : ChoquardH1 N)
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x : ℝ^[N],
        ⟪∇ (choquardVirialCutoff (lam n)) x, W1p.gradient u x⟫_ℝ * ⟪x, W1p.gradient u x⟫_ℝ)
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_norm_mul_gradient_choquardVirialCutoff_le N
  have hgu_sq : Integrable (fun x : ℝ^[N] ↦ ‖W1p.gradient u x‖ ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.gradient u)).norm.integrable_sq
  have hlim : Tendsto (fun n ↦ ∫ x : ℝ^[N],
        ⟪∇ (choquardVirialCutoff (lam n)) x, W1p.gradient u x⟫_ℝ * ⟪x, W1p.gradient u x⟫_ℝ)
      atTop (𝓝 (∫ _ : ℝ^[N], (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ C * ‖W1p.gradient u x‖ ^ 2)
      (fun n ↦ (integrable_grad_choquardVirialCutoff_cross (lam n) u).aestronglyMeasurable)
      (hgu_sq.const_mul C)
      (fun n ↦ .of_forall fun x ↦ ?_)
      (.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      calc |⟪∇ (choquardVirialCutoff (lam n)) x, W1p.gradient u x⟫_ℝ| *
            |⟪x, W1p.gradient u x⟫_ℝ|
          ≤ (‖∇ (choquardVirialCutoff (lam n)) x‖ * ‖W1p.gradient u x‖) *
              (‖x‖ * ‖W1p.gradient u x‖) :=
            mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
              (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (‖x‖ * ‖∇ (choquardVirialCutoff (lam n)) x‖) * ‖W1p.gradient u x‖ ^ 2 := by ring
        _ ≤ C * ‖W1p.gradient u x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hC (lam n) x) (sq_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_abs_mul_norm_lt_one hlam x] with n hn
      simp [gradient_choquardVirialCutoff_eq_zero_of_abs_mul_norm_lt hn]
  simpa only [integral_zero] using hlim

/-- **$\lambda \to 0^+$ limit of the localized virial left-hand side.**
For any $u \in H^1(\mathbb{R}^N)$ and any sequence $\lambda_n \to 0$, the finite-scale virial
left-hand side converges to
$-\bigl(\frac{N - 2}{2} \int_{\mathbb{R}^N} \|\nabla u\|^2 +
\frac{N}{2} \int_{\mathbb{R}^N} u^2\bigr)$. -/
theorem tendsto_choquard_virial_lhs {N : ℕ} (u : ChoquardH1 N) {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop (𝓝 0)) :
    Tendsto (fun n ↦
        -(∫ x, (((N : ℝ) - 2) * choquardVirialCutoff (lam n) x +
              ⟪x, ∇ (choquardVirialCutoff (lam n)) x⟫_ℝ) * (‖W1p.gradient u x‖ ^ 2 / 2)) +
          (∫ x, ⟪∇ (choquardVirialCutoff (lam n)) x, W1p.gradient u x⟫_ℝ *
              ⟪x, W1p.gradient u x⟫_ℝ) -
          (∫ x, ((N : ℝ) * choquardVirialCutoff (lam n) x +
              ⟪x, ∇ (choquardVirialCutoff (lam n)) x⟫_ℝ) * (W1p.value u x ^ 2 / 2)))
      atTop
      (𝓝 (-(((N : ℝ) - 2) / 2 * (∫ x, ‖W1p.gradient u x‖ ^ 2) +
        (N : ℝ) / 2 * (∫ x, W1p.value u x ^ 2)))) := by
  have hgu_half : Integrable (fun x : ℝ^[N] ↦ ‖W1p.gradient u x‖ ^ 2 / 2) volume := by
    have hgu_sq : Integrable (fun x : ℝ^[N] ↦ ‖W1p.gradient u x‖ ^ 2) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.gradient u)).norm.integrable_sq
    exact hgu_sq.div_const 2
  have hu_half : Integrable (fun x : ℝ^[N] ↦ W1p.value u x ^ 2 / 2) volume :=
    (W1p.memLp_value u).integrable_sq.div_const 2
  have hcomb :=
    (((tendsto_integral_choquardVirialCutoff_linear_mul ((N : ℝ) - 2) hgu_half hlam).neg).add
      (tendsto_integral_choquardVirialCutoff_cross u hlam)).sub
      (tendsto_integral_choquardVirialCutoff_linear_mul (N : ℝ) hu_half hlam)
  have hgoal_eq :
      -(((N : ℝ) - 2) * ∫ x : ℝ^[N], ‖W1p.gradient u x‖ ^ 2 / 2) + 0 -
        (N : ℝ) * ∫ x : ℝ^[N], W1p.value u x ^ 2 / 2 =
      -(((N : ℝ) - 2) / 2 * (∫ x : ℝ^[N], ‖W1p.gradient u x‖ ^ 2) +
        (N : ℝ) / 2 * (∫ x : ℝ^[N], W1p.value u x ^ 2)) := by
    rw [integral_div, integral_div]
    ring
  rwa [hgoal_eq] at hcomb

/-- **$\lambda \to 0^+$ limit of the nonlinear virial pairing for weak solutions in
`IsChoquardLocH2`.**
For any weak solution $u \in H^1(\mathbb{R}^N)$ satisfying `IsChoquardLocH2 u` and any positive
sequence $\lambda_n \to 0^+$, the nonlinear virial integral converges to
$-\bigl(\frac{N - 2}{2} \int_{\mathbb{R}^N} \|\nabla u\|^2 +
\frac{N}{2} \int_{\mathbb{R}^N} u^2\bigr)$. -/
theorem tendsto_choquard_virial_rhs {N : ℕ} {α p q : ℝ} {u : ChoquardH1 N}
    (hu : IsChoquardWeakSol α p q u) (hu2 : IsChoquardLocH2 u) {lam : ℕ → ℝ}
    (hlam_pos : ∀ n, 0 < lam n) (hlam : Tendsto lam atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, choquardNonlinearity α p q (W1p.value u) x *
        (choquardVirialCutoff (lam n) x * ⟪x, W1p.gradient u x⟫_ℝ))
      atTop
      (𝓝 (-(((N : ℝ) - 2) / 2 * (∫ x, ‖W1p.gradient u x‖ ^ 2) +
        (N : ℝ) / 2 * (∫ x, W1p.value u x ^ 2)))) :=
  (tendsto_choquard_virial_lhs u hlam).congr fun n ↦
    (choquard_virial_cutoff_identity hu hu2 (hlam_pos n)).2

end CutoffVirialIdentity

end Papers.arxiv_1706_00706
