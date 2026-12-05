module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Can Zhang, "Quantitative unique
   continuation for the heat equation with Coulomb potentials", arXiv:1707.07744v1,
   https://arxiv.org/abs/1707.07744. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1707_07744.Defs
public import Papers.arxiv_1707_07744.ParabolicHardy
public import PaperLib.Analysis.PDE.DirichletHeatCutoff

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Locally Backward Energy Estimate (`Eq. (3.3)` and Lemma 5)

Formalizes Section 3.1 of Can Zhang's *Quantitative unique continuation for the heat equation
with Coulomb potentials* (`arXiv:1707.07744v1`, `main.tex:724–967`):

* **Localized Gaussian energy and cutoff inequality `Eq. (3.3)`** (`localizedGaussianEnergy`,
  `localizedGaussianEnergy_continuousOn_and_deriv_le`): continuity on `[0, T]` and differential
  inequality on `(0, T)` for the localized weighted energy
  `E_loc(t) = ∫_Ω (ψ(x) u(x, t))² exp(-‖x - x₀‖² / h) dx` via Sobolev integration by parts and
  the improved parabolic Hardy inequality (Lemma 3).
* **Locally backward energy estimate (`Lemma 5`, `Eqs. (3.1)–(3.2)`)** (`backwardenergyestimate`,
  `backwardHeatScale_le_div_32`, `exists_backwardenergyestimate_witness`): backward stability
  `‖u₀‖² ≤ C exp(1 / h₀) ∫_{Ω∩B} u(t)²` on `[T - h₀, T]` with `h₀ ∈ (0, T)` (`h₀ ≤ T / 32`)
  and intended-domain non-vacuity witness on the unit ball in `ℝ³`.
-/

public section

noncomputable section

namespace Papers.arxiv_1707_07744

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti
  TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Localized Gaussian Energy and Cutoff Helpers -/

section CutoffAndWeight

/-- Localized Gaussian-weighted `L²` energy
`∫_Ω (ψ(x) u(x, t))² exp(-‖x - x₀‖² / h) dx`. -/
def localizedGaussianEnergy {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) (t : ℝ) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
    (ψ x * u t x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h)

/-- Definitional unfolding of `localizedGaussianEnergy`. -/
theorem localizedGaussianEnergy_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    localizedGaussianEnergy Ω ψ x₀ h u = fun t ↦
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (ψ x * u t x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h) := by
  funext t
  rw [localizedGaussianEnergy]

/-- Pointwise evaluation of `localizedGaussianEnergy`. -/
@[simp]
theorem localizedGaussianEnergy_apply {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) (t : ℝ) :
    localizedGaussianEnergy Ω ψ x₀ h u t =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (ψ x * u t x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h) := by
  rw [localizedGaussianEnergy]

private lemma finrank_pos_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have h : 0 < n := lt_of_lt_of_le (by decide) hn
  let : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
  infer_instance

private lemma grad_eq_zero_on_closedBall_of_eqOn {n : ℕ} (hn : 3 ≤ n)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (h1 : EqOn ψ 1 (closedBall x₀ r₁)) :
    ∀ x ∈ closedBall x₀ r₁, ∇ ψ x = 0 := by
  have := finrank_pos_of_three_le hn
  have hball : ∀ x ∈ ball x₀ r₁, ∇ ψ x = 0 := fun x hx ↦ by
    have hev : ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hx) fun y hy ↦ h1 (ball_subset_closedBall hy)
    rw [_root_.gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin n) | ∇ ψ x = 0} :=
    isClosed_singleton.preimage ((hψ.of_le (by simp) : ContDiff ℝ 1 ψ).continuous_gradient
      one_ne_zero)
  have hclosure : closedBall x₀ r₁ ⊆ {x | ∇ ψ x = 0} := by
    rw [← closure_ball x₀ hr₁.ne']
    exact closure_minimal hball hclosed
  exact fun x hx ↦ hclosure hx

private lemma val_grad_eq_zero_of_notMem_tsupport {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : tsupport ψ ⊆ S) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ S) :
    ψ x = 0 ∧ ∇ ψ x = 0 := by
  have hnot : x ∉ tsupport ψ := fun h ↦ hx (hS h)
  have hev : ψ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
  refine ⟨image_eq_zero_of_notMem_tsupport hnot, ?_⟩
  rw [_root_.gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]

private lemma contDiff_exp_neg_div {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ Real.exp (-‖x - x₀‖ ^ 2 / h)) :=
  Real.contDiff_exp.comp
    ((((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).neg).div_const h)

private lemma exp_neg_div_le_one {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {h : ℝ} (hh : 0 ≤ h)
    (x : EuclideanSpace ℝ (Fin n)) : Real.exp (-‖x - x₀‖ ^ 2 / h) ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hh)

private lemma hasGradientAt_exp_neg_div {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    {h : ℝ} (hh : h ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y ↦ Real.exp (-‖y - x₀‖ ^ 2 / h))
      ((-(2 / h) * Real.exp (-‖x - x₀‖ ^ 2 / h)) • (x - x₀)) x := by
  have ha : HasDerivAt (fun r ↦ -r / h) (-(1 / h)) (‖x - x₀‖ ^ 2) :=
    (((hasDerivAt_id (‖x - x₀‖ ^ 2)).neg.div_const h).congr_of_eventuallyEq
      (.of_forall fun r ↦ by simp only [Pi.neg_apply, id_eq, neg_div])).congr_deriv (by ring)
  have hc := ha.exp.comp_hasGradientAt (g := fun y ↦ ‖y - x₀‖ ^ 2)
    (hasGradientAt_norm_sq_sub x₀ x)
  rwa [smul_smul, show Real.exp (-‖x - x₀‖ ^ 2 / h) * -(1 / h) * 2 =
    -(2 / h) * Real.exp (-‖x - x₀‖ ^ 2 / h) by field_simp [hh]] at hc

private lemma grad_psi_sq_mul_exp {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {h : ℝ} (hh : h ≠ 0)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y ↦ ψ y ^ 2 * Real.exp (-‖y - x₀‖ ^ 2 / h)) x =
      (2 * ψ x * Real.exp (-‖x - x₀‖ ^ 2 / h)) • ∇ ψ x -
        (2 / h * ψ x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h)) • (x - x₀) := by
  have hψ1 : HasFDerivAt ψ (toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ ψ x)) x :=
    ((hψ.differentiable (by simp) x).hasFDerivAt.hasGradientAt)
  have hψ2 : HasFDerivAt (fun y ↦ ψ y ^ 2)
      (toDual ℝ (EuclideanSpace ℝ (Fin n)) ((2 * ψ x) • ∇ ψ x)) x := by
    have hm : HasFDerivAt (fun y ↦ ψ y ^ 2)
        (ψ x • toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ ψ x) +
          ψ x • toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ ψ x)) x :=
      (hψ1.mul hψ1).congr_of_eventuallyEq (.of_forall fun y ↦ by simp [sq])
    rwa [← add_smul, ← two_mul, ← map_smul] at hm
  have hw : HasFDerivAt (fun y ↦ Real.exp (-‖y - x₀‖ ^ 2 / h))
      (toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((-(2 / h) * Real.exp (-‖x - x₀‖ ^ 2 / h)) • (x - x₀))) x :=
    hasGradientAt_exp_neg_div x₀ hh x
  have hprod := (hψ2.mul hw).hasGradientAt
  change HasGradientAt (fun y ↦ ψ y ^ 2 * Real.exp (-‖y - x₀‖ ^ 2 / h)) _ x at hprod
  rw [hprod.gradient]
  simp only [map_add, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul]
  rw [add_comm, show ψ x ^ 2 * (-(2 / h) * Real.exp (-‖x - x₀‖ ^ 2 / h)) =
      -(2 / h * ψ x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h)) by ring,
    neg_smul, ← sub_eq_add_neg,
    show Real.exp (-‖x - x₀‖ ^ 2 / h) * (2 * ψ x) =
      2 * ψ x * Real.exp (-‖x - x₀‖ ^ 2 / h) by ring]

private lemma cutoff_domain_bounds {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {h : ℝ} (hh : 0 < h)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_range : range ψ ⊆ Icc 0 1) (hψ_ts : ∃ R₀, tsupport ψ ⊆ closedBall x₀ R₀) :
    ∃ (Mψ Mη : ℝ), 0 ≤ Mψ ∧ 0 ≤ Mη ∧
      (∀ x, |ψ x| ≤ Mψ) ∧ (∀ x, ‖∇ ψ x‖ ≤ Mψ) ∧
      (∀ x ∈ (Ω : Set _), |ψ x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h)| ≤ Mη) ∧
      (∀ x ∈ (Ω : Set _), ‖∇ (fun y ↦ ψ y ^ 2 * Real.exp (-‖y - x₀‖ ^ 2 / h)) x‖ ≤ Mη) := by
  obtain ⟨R₀, hR₀⟩ := hψ_ts
  have hcpt : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R₀)
      ((subset_tsupport ψ).trans hR₀)
  obtain ⟨M₀, hM₀, hψM₀, hgradM₀⟩ :=
    (hψ.of_le (by simp) : ContDiff ℝ 1 ψ).exists_abs_le_and_norm_gradient_le hcpt
  let Mψ := max 1 M₀
  obtain ⟨RΩ, hRΩ⟩ := hΩ.subset_closedBall x₀
  let BΩ := max RΩ 0
  let Mη := max 1 (2 * Mψ + 2 / h * BΩ)
  have hψ01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1 := fun x ↦ hψ_range (mem_range_self x)
  have hMψ : 0 ≤ Mψ := le_max_of_le_left zero_le_one
  have hMη : 0 ≤ Mη := le_max_of_le_left zero_le_one
  refine ⟨Mψ, Mη, hMψ, hMη, fun x ↦ (hψM₀ x).trans (le_max_right _ _),
    fun x ↦ (hgradM₀ x).trans (le_max_right _ _), fun x _ ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 := (hψ01 x).1; have h2 := (hψ01 x).2
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    exact ((mul_le_of_le_one_right (sq_nonneg _) (exp_neg_div_le_one x₀ hh.le x)).trans
      (by nlinarith)).trans (le_max_left _ _)
  · rw [grad_psi_sq_mul_exp x₀ hh.ne' hψ x]
    have hnorm := norm_sub_le ((2 * ψ x * Real.exp (-‖x - x₀‖ ^ 2 / h)) • ∇ ψ x)
      ((2 / h * ψ x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h)) • (x - x₀))
    have h1 := (hψ01 x).1; have h2 := (hψ01 x).2
    have hexp := exp_neg_div_le_one x₀ hh.le x
    have hbd1 : ‖(2 * ψ x * Real.exp (-‖x - x₀‖ ^ 2 / h)) • ∇ ψ x‖ ≤ 2 * Mψ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two h1)
        (Real.exp_pos _).le)]
      calc 2 * ψ x * Real.exp (-‖x - x₀‖ ^ 2 / h) * ‖∇ ψ x‖
          ≤ 2 * 1 * 1 * Mψ := by
            gcongr; exact (hgradM₀ x).trans (le_max_right _ _)
        _ = 2 * Mψ := by ring
    have hxB : ‖x - x₀‖ ≤ BΩ :=
      (dist_eq_norm x x₀ ▸ mem_closedBall.mp (hRΩ hx)).trans (le_max_left _ 0)
    have hbd2 : ‖(2 / h * ψ x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h)) • (x - x₀)‖ ≤ 2 / h * BΩ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc 2 / h * ψ x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h) * ‖x - x₀‖
          ≤ 2 / h * 1 * 1 * BΩ := by gcongr; nlinarith
        _ = 2 / h * BΩ := by ring
    exact (hnorm.trans (add_le_add hbd1 hbd2)).trans (le_max_right _ _)

private lemma continuousOn_localizedGaussianEnergy_of_continuousOn {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (x₀ : EuclideanSpace ℝ (Fin n)) {T h : ℝ}
    (hh : 0 < h) {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_range : range ψ ⊆ Icc 0 1)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu_cont : ContinuousOn u (Icc 0 T)) :
    ContinuousOn (localizedGaussianEnergy Ω ψ x₀ h u) (Icc 0 T) := by
  let η : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ψ x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h)
  have hηc : Continuous η := (hψ.continuous.pow 2).mul (contDiff_exp_neg_div x₀ h).continuous
  have hηM : ∀ x ∈ (Ω : Set _), |η x| ≤ 1 := fun x _ ↦ by
    have h01 := hψ_range (mem_range_self x)
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    exact (mul_le_of_le_one_right (sq_nonneg _) (exp_neg_div_le_one x₀ hh.le x)).trans
      (by nlinarith [h01.1, h01.2])
  let Mop := lpMulL (μ := volume) (F := ℝ) Ω η hηc.aestronglyMeasurable zero_le_one hηM
  have heq : localizedGaussianEnergy Ω ψ x₀ h u = fun t ↦ ⟪u t, Mop (u t)⟫_ℝ := by
    ext t
    rw [localizedGaussianEnergy_apply, inner_lpMulL_eq_integral]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [η]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [heq]
  exact hu_cont.inner (Mop.continuous.comp_continuousOn hu_cont)

end CutoffAndWeight

/-! ### Step 1: Localized Cutoff Inequality (`Eq. (3.3)`) -/

section CutoffInequality

private lemma scalar_grad_eta_pointwise {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : ℝ) (ψ w u : ℝ) (gψ gu d : E) :
    ‖ψ • gu + u • gψ‖ ^ 2 * w -
        ⟪gu, (ψ ^ 2 * w) • gu + u • ((2 * ψ * w) • gψ - (2 / h * ψ ^ 2 * w) • d)⟫_ℝ =
      ‖gψ‖ ^ 2 * u ^ 2 * w +
        (2 / h) * ((ψ * u) * ⟪ψ • gu + u • gψ, d⟫_ℝ * w) -
        (2 / h) * (ψ * u ^ 2 * ⟪gψ, d⟫_ℝ * w) := by
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_add_left, inner_add_right,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    mul_pow, sq_abs]
  ring

private lemma scalar_cross_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : ℝ} (hh : 0 < h) (ψ w u : ℝ) (hw : 0 ≤ w) (gψ d : E) :
    -(2 / h) * (ψ * u ^ 2 * ⟪gψ, d⟫_ℝ * w) ≤
      (1 / h ^ 2) * (‖d‖ ^ 2 * (ψ * u) ^ 2 * w) + ‖gψ‖ ^ 2 * u ^ 2 * w := by
  have hcs : |⟪gψ, d⟫_ℝ| ≤ ‖gψ‖ * ‖d‖ := abs_real_inner_le_norm gψ d
  have h2 : 0 ≤ (|ψ| * ‖d‖ / h - ‖gψ‖) ^ 2 := sq_nonneg _
  have hcore : -(2 / h) * ψ * ⟪gψ, d⟫_ℝ ≤ 1 / h ^ 2 * ‖d‖ ^ 2 * ψ ^ 2 + ‖gψ‖ ^ 2 := by
    have hmul : -(2 / h * ψ * ⟪gψ, d⟫_ℝ) ≤ 2 / h * |ψ| * (‖gψ‖ * ‖d‖) := by
      calc -(2 / h * ψ * ⟪gψ, d⟫_ℝ)
          ≤ |2 / h * ψ * ⟪gψ, d⟫_ℝ| := neg_le_abs _
        _ = 2 / h * |ψ| * |⟪gψ, d⟫_ℝ| := by
            rw [abs_mul, abs_mul, abs_of_pos (div_pos two_pos hh)]
        _ ≤ 2 / h * |ψ| * (‖gψ‖ * ‖d‖) := by gcongr
    have hdiv : (|ψ| * ‖d‖ / h) ^ 2 = 1 / h ^ 2 * ‖d‖ ^ 2 * ψ ^ 2 := by
      rw [div_pow, mul_pow, sq_abs]; ring
    have hsq_exp : (|ψ| * ‖d‖ / h - ‖gψ‖) ^ 2 =
        1 / h ^ 2 * ‖d‖ ^ 2 * ψ ^ 2 + ‖gψ‖ ^ 2 - 2 / h * |ψ| * (‖gψ‖ * ‖d‖) := by
      rw [sub_sq, hdiv]; ring
    linarith
  have hu2w : 0 ≤ u ^ 2 * w := mul_nonneg (sq_nonneg u) hw
  calc -(2 / h) * (ψ * u ^ 2 * ⟪gψ, d⟫_ℝ * w)
      = (-(2 / h) * ψ * ⟪gψ, d⟫_ℝ) * (u ^ 2 * w) := by ring
    _ ≤ (1 / h ^ 2 * ‖d‖ ^ 2 * ψ ^ 2 + ‖gψ‖ ^ 2) * (u ^ 2 * w) :=
        mul_le_mul_of_nonneg_right hcore hu2w
    _ = (1 / h ^ 2) * (‖d‖ ^ 2 * (ψ * u) ^ 2 * w) + ‖gψ‖ ^ 2 * u ^ 2 * w := by ring

private lemma ican6_algebra_combine
    {Ed Igradφ Igrad Icoul Eφ Igradψ Icross Iibp Ir2 Eφ_sub_coul n_dim h Ck : ℝ}
    (hpde : Ed + Igrad = Icoul)
    (hgrad : Igradφ - Igrad = Igradψ + (2 / h) * Icross - (2 / h) * Iibp)
    (hcoul : -(n_dim / h + Ck) * Eφ ≤ Eφ_sub_coul)
    (hEsub : Eφ_sub_coul = Igradφ - Icoul)
    (hibp : (2 / h) * Icross = -(n_dim / h) * Eφ + (2 / h ^ 2) * Ir2)
    (hcross : -(2 / h) * Iibp ≤ (1 / h ^ 2) * Ir2 + Igradψ) :
    2 * Ed ≤ (6 / h ^ 2) * Ir2 + (2 * Ck) * Eφ + 4 * Igradψ := by
  have hexp : -(n_dim / h + Ck) * Eφ = -((n_dim / h) * Eφ) - Ck * Eφ := by ring
  have hibp' : (2 / h) * Icross = -((n_dim / h) * Eφ) + (2 / h ^ 2) * Ir2 := by
    rw [hibp]; ring
  have h6 : (6 / h ^ 2) * Ir2 = 2 * ((2 / h ^ 2) * Ir2 + (1 / h ^ 2) * Ir2) := by ring
  have h2Ck : (2 * Ck) * Eφ = 2 * (Ck * Eφ) := by ring
  rw [hexp, hEsub] at hcoul
  rw [h6, h2Ck]
  linarith

private lemma valueL_eq_mul_ae {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {φ w : W1p0 volume Ω 2}
    (h : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (φ : W1p volume Ω 2) x = g x * W1p.value (w : W1p volume Ω 2) x) :
    ∀ᵐ x ∂volume.restrict (Ω : Set _), W1p0.valueL φ x = g x * W1p0.valueL w x := by
  have hφ : W1p0.valueL φ = W1p.value (φ : W1p volume Ω 2) := W1p0.valueL_apply φ
  have hw : W1p0.valueL w = W1p.value (w : W1p volume Ω 2) := W1p0.valueL_apply w
  filter_upwards [h] with x hx
  rw [congrArg (fun f : Lp ℝ 2 (volume.restrict (Ω : Set _)) ↦ f x) hφ,
    congrArg (fun f : Lp ℝ 2 (volume.restrict (Ω : Set _)) ↦ f x) hw, hx]

private lemma exp_norm_sq_valueL_eq {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (x₀ : EuclideanSpace ℝ (Fin n)) (h : ℝ) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ w : W1p0 volume Ω 2)
    (uτ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (φ : W1p volume Ω 2) x = ψ x * W1p.value (w : W1p volume Ω 2) x)
    (hval : W1p0.valueL w = uτ) :
    (∫ x in (Ω : Set _), Real.exp (-‖x - x₀‖ ^ 2 / h) * ‖W1p0.valueL φ x‖ ^ 2) =
      ∫ x in (Ω : Set _), (ψ x * uτ x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h) := by
  refine integral_congr_ae ?_
  filter_upwards [valueL_eq_mul_ae hφ] with x hx
  rw [hx, hval, Real.norm_eq_abs, sq_abs, mul_comm]

private lemma exp_inner_valueL_eq {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (x₀ : EuclideanSpace ℝ (Fin n)) (h : ℝ) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ1 φ2 w1 w2 η2 : W1p0 volume Ω 2)
    (h1 : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (φ1 : W1p volume Ω 2) x = ψ x * W1p.value (w1 : W1p volume Ω 2) x)
    (h2 : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (φ2 : W1p volume Ω 2) x = ψ x * W1p.value (w2 : W1p volume Ω 2) x)
    (h3 : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (η2 : W1p volume Ω 2) x =
        (ψ x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h)) * W1p.value (w2 : W1p volume Ω 2) x) :
    2 * (∫ x in (Ω : Set _), Real.exp (-‖x - x₀‖ ^ 2 / h) *
        ⟪W1p0.valueL φ1 x, W1p0.valueL φ2 x⟫_ℝ) +
      ∫ x in (Ω : Set _), (0 : ℝ) * ‖W1p0.valueL φ2 x‖ ^ 2 =
      2 * ⟪W1p0.valueL w1, W1p0.valueL η2⟫_ℝ := by
  have h1' := valueL_eq_mul_ae h1
  have h2' := valueL_eq_mul_ae h2
  have h3' := valueL_eq_mul_ae h3
  have hz : (∫ x in (Ω : Set _), (0 : ℝ) * ‖W1p0.valueL φ2 x‖ ^ 2) = 0 := by
    simp only [zero_mul, integral_zero]
  have hI : (∫ x in (Ω : Set _), Real.exp (-‖x - x₀‖ ^ 2 / h) *
        ⟪W1p0.valueL φ1 x, W1p0.valueL φ2 x⟫_ℝ) =
      ∫ x in (Ω : Set _), ⟪W1p0.valueL w1 x, W1p0.valueL η2 x⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [h1', h2', h3'] with x hx1 hx2 hx3
    simp only [hx1, hx2, hx3, RCLike.inner_apply, conj_trivial]
    ring
  exact (congrArg₂ (fun a b ↦ 2 * a + b) hI hz).trans
    ((add_zero _).trans (congrArg (2 * ·) (MeasureTheory.L2.inner_def _ _).symm))

private lemma hasDerivAt_localizedGaussianEnergy_eq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {T h : ℝ} (hh : 0 < h)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_op η_op : W1p0 volume Ω 2 →L[ℝ] W1p0 volume Ω 2)
    (hφ_ae : ∀ w : W1p0 volume Ω 2, ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (φ_op w : W1p volume Ω 2) x = ψ x * W1p.value (w : W1p volume Ω 2) x)
    (hη_ae : ∀ w : W1p0 volume Ω 2, ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (η_op w : W1p volume Ω 2) x =
        (ψ x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h)) * W1p.value (w : W1p volume Ω 2) x)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {uV uV' : ℝ → W1p0 volume Ω 2}
    (hval : ∀ τ ∈ Ioc 0 T, W1p0.valueL (uV τ) = u τ)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (hderiv : HasDerivAt uV (uV' t) t) :
    HasDerivAt (localizedGaussianEnergy Ω ψ x₀ h u)
      (2 * ⟪W1p0.valueL (uV' t), W1p0.valueL (η_op (uV t))⟫_ℝ) t := by
  let g : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    fun τ ↦ W1p0.valueL (φ_op (uV τ))
  let g' : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    W1p0.valueL (φ_op (uV' t))
  have hg : HasDerivAt g g' t :=
    (W1p0.valueL.comp φ_op).hasFDerivAt.comp_hasDerivAt t hderiv
  have hw_m : AEStronglyMeasurable (fun x ↦ Real.exp (-‖x - x₀‖ ^ 2 / h))
      (volume.restrict (Ω : Set _)) :=
    (contDiff_exp_neg_div x₀ h).continuous.aestronglyMeasurable
  have hw_bd : ∀ x ∈ (Ω : Set _), |Real.exp (-‖x - x₀‖ ^ 2 / h)| ≤ (1 : ℝ) := fun x _ ↦ by
    rw [abs_of_pos (Real.exp_pos _)]; exact exp_neg_div_le_one x₀ hh.le x
  have hd_raw := hasDerivAt_integral_inner_weight Ω g g'
    (fun _ x ↦ Real.exp (-‖x - x₀‖ ^ 2 / h)) (fun _ ↦ 0) hg (fun _ ↦ hw_m)
    aestronglyMeasurable_const (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ ↦ hw_bd)
    zero_le_one (fun _ _ ↦ by simp) (C := 0)
    (.of_forall fun τ x _ ↦ by simp)
  have hev_fun : (fun τ ↦ ∫ x in (Ω : Set _), Real.exp (-‖x - x₀‖ ^ 2 / h) * ‖g τ x‖ ^ 2)
      =ᶠ[𝓝 t] localizedGaussianEnergy Ω ψ x₀ h u := by
    filter_upwards [(isOpen_Ioo (a := (0 : ℝ)) (b := T)).mem_nhds ht] with τ hτ
    rw [localizedGaussianEnergy_apply]
    exact exp_norm_sq_valueL_eq x₀ h ψ (φ_op (uV τ)) (uV τ) (u τ) (hφ_ae (uV τ))
      (hval τ (Ioo_subset_Ioc_self hτ))
  have hderiv_eq : 2 * (∫ x in (Ω : Set _), Real.exp (-‖x - x₀‖ ^ 2 / h) * ⟪g' x, g t x⟫_ℝ) +
        ∫ x in (Ω : Set _), (0 : ℝ) * ‖g t x‖ ^ 2 =
      2 * ⟪W1p0.valueL (uV' t), W1p0.valueL (η_op (uV t))⟫_ℝ :=
    exp_inner_valueL_eq x₀ h ψ (φ_op (uV' t)) (φ_op (uV t)) (uV' t) (uV t) (η_op (uV t))
      (hφ_ae (uV' t)) (hφ_ae (uV t)) (hη_ae (uV t))
  exact (hd_raw.congr_of_eventuallyEq hev_fun.symm).congr_deriv hderiv_eq

private lemma inner_coulomb_mul_psi_sq_exp {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (k : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (u φ v : W1p0 volume Ω 2)
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (φ : W1p volume Ω 2) x = ψ x * W1p.value (u : W1p volume Ω 2) x)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (v : W1p volume Ω 2) x =
        (ψ x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h)) * W1p.value (u : W1p volume Ω 2) x) :
    ⟪coulombPotentialOp hn Ω k u, W1p0.valueL v⟫_ℝ =
      ∫ x in (Ω : Set _), (k / ‖x‖ * W1p.value (φ : W1p volume Ω 2) x ^ 2) *
        Real.exp (-‖x - x₀‖ ^ 2 / h) := by
  have hv_ae : W1p0.valueL v = W1p.value (v : W1p volume Ω 2) := W1p0.valueL_apply v
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_coulombPotentialOp_ae hn Ω k u, hφ, hv] with x hc hp hη
  rw [congrArg (fun f : Lp ℝ 2 (volume.restrict (Ω : Set _)) ↦ f x) hv_ae, hη, hc, hp]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma integrable_w1p0_value_sq_mul_bounded {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_m : AEStronglyMeasurable g (volume.restrict (Ω : Set _)))
    {M : ℝ} (hgM : ∀ x ∈ (Ω : Set _), |g x| ≤ M) :
    Integrable (fun x ↦ g x * W1p.value (u : W1p volume Ω 2) x ^ 2)
      (volume.restrict (Ω : Set _)) := by
  have hsq : Integrable (fun x ↦ W1p.value (u : W1p volume Ω 2) x ^ 2)
      (volume.restrict (Ω : Set _)) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm
        (Lp.aestronglyMeasurable (W1p.value (u : W1p volume Ω 2)))).mp
        (Lp.memLp (W1p.value (u : W1p volume Ω 2)))
  refine (hsq.const_mul M).mono' (hg_m.mul ((Lp.aestronglyMeasurable _).pow 2)) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (W1p.value (u : W1p volume Ω 2) x))]
  exact mul_le_mul_of_nonneg_right (hgM x hx) (sq_nonneg _)

private lemma integrable_grad_psi_sq_mul_u_sq_exp {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (x₀ : EuclideanSpace ℝ (Fin n))
    {h : ℝ} (hh : 0 < h) {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {Mψ : ℝ} (hgradψM : ∀ x ∈ (Ω : Set _), ‖∇ ψ x‖ ≤ Mψ) (u : W1p0 volume Ω 2) :
    Integrable (fun x ↦ ‖∇ ψ x‖ ^ 2 * W1p.value (u : W1p volume Ω 2) x ^ 2 *
        Real.exp (-‖x - x₀‖ ^ 2 / h)) (volume.restrict (Ω : Set _)) := by
  have hg1 : AEStronglyMeasurable (fun x ↦ ‖∇ ψ x‖ ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h))
      (volume.restrict (Ω : Set _)) :=
    ((((hψ.of_le (by simp) : ContDiff ℝ 1 ψ).continuous_gradient one_ne_zero).norm.pow 2).mul
      (contDiff_exp_neg_div x₀ h).continuous).aestronglyMeasurable
  refine (integrable_w1p0_value_sq_mul_bounded u hg1 (M := Mψ ^ 2) fun x hx ↦ ?_).congr
    (.of_forall fun _ ↦ by dsimp only; ring)
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  exact (mul_le_of_le_one_right (sq_nonneg _) (exp_neg_div_le_one x₀ hh.le x)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (hgradψM x hx) 2)

private lemma integrable_cutoff_cross_term {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {h : ℝ} (hh : 0 < h) (φ : W1p0 volume Ω 2) :
    Integrable (fun x ↦ W1p.value (φ : W1p volume Ω 2) x *
        ⟪W1p.gradient (φ : W1p volume Ω 2) x, x - x₀⟫_ℝ * Real.exp (-‖x - x₀‖ ^ 2 / h))
      (volume.restrict (Ω : Set _)) := by
  obtain ⟨RΩ, hRΩ⟩ := hΩ.subset_closedBall x₀
  let BΩ := max RΩ 0
  have hvg' := (Lp.memLp (W1p.value (φ : W1p volume Ω 2))).norm.integrable_mul
    (Lp.memLp (W1p.gradient (φ : W1p volume Ω 2))).norm
  refine (hvg'.const_mul BΩ).mono' (((Lp.aestronglyMeasurable _).mul
    ((Lp.aestronglyMeasurable _).inner (continuous_id.sub
      continuous_const).aestronglyMeasurable)).mul
    (contDiff_exp_neg_div x₀ h).continuous.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), Pi.mul_apply,
    ← Real.norm_eq_abs (W1p.value (φ : W1p volume Ω 2) x)]
  refine (mul_le_of_le_one_right (by positivity) (exp_neg_div_le_one x₀ hh.le x)).trans ?_
  have hxB : ‖x - x₀‖ ≤ BΩ :=
    (dist_eq_norm x x₀ ▸ mem_closedBall.mp (hRΩ hx)).trans (le_max_left _ 0)
  exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hxB (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring)

private lemma integrable_cutoff_ibp_term {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {h : ℝ} (hh : 0 < h)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {Mψ : ℝ} (hMψ : 0 ≤ Mψ) (hψM : ∀ x ∈ (Ω : Set _), |ψ x| ≤ Mψ)
    (hgradψM : ∀ x ∈ (Ω : Set _), ‖∇ ψ x‖ ≤ Mψ) (u : W1p0 volume Ω 2) :
    Integrable (fun x ↦ ψ x * W1p.value (u : W1p volume Ω 2) x ^ 2 *
        ⟪∇ ψ x, x - x₀⟫_ℝ * Real.exp (-‖x - x₀‖ ^ 2 / h))
      (volume.restrict (Ω : Set _)) := by
  obtain ⟨RΩ, hRΩ⟩ := hΩ.subset_closedBall x₀
  let BΩ := max RΩ 0
  have hgm : AEStronglyMeasurable (fun x ↦ ψ x * ⟪∇ ψ x, x - x₀⟫_ℝ *
      Real.exp (-‖x - x₀‖ ^ 2 / h)) (volume.restrict (Ω : Set _)) :=
    ((hψ.continuous.mul (((hψ.of_le (by simp) : ContDiff ℝ 1 ψ).continuous_gradient
      one_ne_zero).inner (continuous_id.sub continuous_const))).mul
      (contDiff_exp_neg_div x₀ h).continuous).aestronglyMeasurable
  refine (integrable_w1p0_value_sq_mul_bounded u hgm (M := Mψ * (Mψ * BΩ))
    fun x hx ↦ ?_).congr (.of_forall fun _ ↦ by dsimp only; ring)
  have hxB : ‖x - x₀‖ ≤ BΩ :=
    (dist_eq_norm x x₀ ▸ mem_closedBall.mp (hRΩ hx)).trans (le_max_left _ 0)
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_right (by positivity) (exp_neg_div_le_one x₀ hh.le x)).trans ?_
  exact mul_le_mul (hψM x hx) ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hgradψM x hx) hxB (norm_nonneg _) hMψ)) (abs_nonneg _) hMψ

private lemma inner_grad_mul_psi_sq_exp_pt {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    {h : ℝ} (hh : h ≠ 0) {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u φ v : W1p0 volume Ω 2)
    (x : EuclideanSpace ℝ (Fin n))
    (hφvx : W1p.value (φ : W1p volume Ω 2) x = ψ x * W1p.value (u : W1p volume Ω 2) x)
    (hφgx : W1p.gradient (φ : W1p volume Ω 2) x =
      ψ x • W1p.gradient (u : W1p volume Ω 2) x + W1p.value (u : W1p volume Ω 2) x • ∇ ψ x)
    (hvgx : W1p.gradient (v : W1p volume Ω 2) x =
      (ψ x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h)) • W1p.gradient (u : W1p volume Ω 2) x +
        W1p.value (u : W1p volume Ω 2) x •
          ∇ (fun y ↦ ψ y ^ 2 * Real.exp (-‖y - x₀‖ ^ 2 / h)) x) :
    ‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h) -
        ⟪W1p.gradient (u : W1p volume Ω 2) x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ =
      ‖∇ ψ x‖ ^ 2 * W1p.value (u : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h) +
        (2 / h) * (W1p.value (φ : W1p volume Ω 2) x *
          ⟪W1p.gradient (φ : W1p volume Ω 2) x, x - x₀⟫_ℝ * Real.exp (-‖x - x₀‖ ^ 2 / h)) -
        (2 / h) * (ψ x * W1p.value (u : W1p volume Ω 2) x ^ 2 *
          ⟪∇ ψ x, x - x₀⟫_ℝ * Real.exp (-‖x - x₀‖ ^ 2 / h)) := by
  rw [hφvx, hφgx, hvgx, grad_psi_sq_mul_exp x₀ hh hψ x]
  exact scalar_grad_eta_pointwise h (ψ x) (Real.exp (-‖x - x₀‖ ^ 2 / h))
    (W1p.value (u : W1p volume Ω 2) x) (∇ ψ x) (W1p.gradient (u : W1p volume Ω 2) x) (x - x₀)

private lemma inner_grad_mul_psi_sq_exp {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {h : ℝ} (hh : 0 < h)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    {Mψ : ℝ} (hMψ : 0 ≤ Mψ) (hψM : ∀ x ∈ (Ω : Set _), |ψ x| ≤ Mψ)
    (hgradψM : ∀ x ∈ (Ω : Set _), ‖∇ ψ x‖ ≤ Mψ) (u φ v : W1p0 volume Ω 2)
    (hφv : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (φ : W1p volume Ω 2) x = ψ x * W1p.value (u : W1p volume Ω 2) x)
    (hφg : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.gradient (φ : W1p volume Ω 2) x =
        ψ x • W1p.gradient (u : W1p volume Ω 2) x + W1p.value (u : W1p volume Ω 2) x • ∇ ψ x)
    (hvg : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.gradient (v : W1p volume Ω 2) x =
        (ψ x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h)) • W1p.gradient (u : W1p volume Ω 2) x +
          W1p.value (u : W1p volume Ω 2) x •
            ∇ (fun y ↦ ψ y ^ 2 * Real.exp (-‖y - x₀‖ ^ 2 / h)) x) :
    (∫ x in (Ω : Set _), ‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 *
        Real.exp (-‖x - x₀‖ ^ 2 / h)) -
      ⟪W1p.gradient (u : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ =
      (∫ x in (Ω : Set _), ‖∇ ψ x‖ ^ 2 * W1p.value (u : W1p volume Ω 2) x ^ 2 *
          Real.exp (-‖x - x₀‖ ^ 2 / h)) +
        (2 / h) * (∫ x in (Ω : Set _),
          W1p.value (φ : W1p volume Ω 2) x *
            ⟪W1p.gradient (φ : W1p volume Ω 2) x, x - x₀⟫_ℝ * Real.exp (-‖x - x₀‖ ^ 2 / h)) -
        (2 / h) * (∫ x in (Ω : Set _), ψ x * W1p.value (u : W1p volume Ω 2) x ^ 2 *
          ⟪∇ ψ x, x - x₀⟫_ℝ * Real.exp (-‖x - x₀‖ ^ 2 / h)) := by
  have hlam : (0 : ℝ) < h / 4 := by positivity
  have h4 : (4 : ℝ) * (h / 4) = h := by ring
  have hi_gφ : Integrable (fun x ↦ ‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 *
      Real.exp (-‖x - x₀‖ ^ 2 / h)) (volume.restrict (Ω : Set _)) :=
    (integrable_norm_gradient_sq_mul_gaussian x₀ hlam.le φ).congr
      (.of_forall fun _ ↦ by dsimp only; rw [h4])
  have hi_uv : Integrable (fun x ↦ ⟪W1p.gradient (u : W1p volume Ω 2) x,
      W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) (volume.restrict (Ω : Set _)) :=
    MeasureTheory.L2.integrable_inner _ _
  have hi_gψ := integrable_grad_psi_sq_mul_u_sq_exp x₀ hh hψ hgradψM u
  have hi_cross := integrable_cutoff_cross_term hΩ x₀ hh φ
  have hi_ibp := integrable_cutoff_ibp_term hΩ x₀ hh hψ hMψ hψM hgradψM u
  have hL := (congrArg ((∫ x in (Ω : Set _), ‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 *
      Real.exp (-‖x - x₀‖ ^ 2 / h)) - ·) (MeasureTheory.L2.inner_def
        (W1p.gradient (u : W1p volume Ω 2)) (W1p.gradient (v : W1p volume Ω 2)))).trans
    (integral_sub hi_gφ hi_uv).symm
  have hR1 := (integral_const_mul (μ := volume.restrict (Ω : Set _)) (2 / h)
    (fun x ↦ W1p.value (φ : W1p volume Ω 2) x *
      ⟪W1p.gradient (φ : W1p volume Ω 2) x, x - x₀⟫_ℝ * Real.exp (-‖x - x₀‖ ^ 2 / h))).symm
  have hR2 := (integral_const_mul (μ := volume.restrict (Ω : Set _)) (2 / h)
    (fun x ↦ ψ x * W1p.value (u : W1p volume Ω 2) x ^ 2 *
      ⟪∇ ψ x, x - x₀⟫_ℝ * Real.exp (-‖x - x₀‖ ^ 2 / h))).symm
  have hR := (congrArg₂ (· - ·)
      ((congrArg ((∫ x in (Ω : Set _), ‖∇ ψ x‖ ^ 2 * W1p.value (u : W1p volume Ω 2) x ^ 2 *
        Real.exp (-‖x - x₀‖ ^ 2 / h)) + ·) hR1).trans
        (integral_add hi_gψ (hi_cross.const_mul (2 / h))).symm) hR2).trans
    (integral_sub (hi_gψ.add (hi_cross.const_mul (2 / h))) (hi_ibp.const_mul (2 / h))).symm
  refine hL.trans ((integral_congr_ae ?_).trans hR.symm)
  filter_upwards [hφv, hφg, hvg] with x hφvx hφgx hvgx
  exact inner_grad_mul_psi_sq_exp_pt x₀ hh.ne' hψ u φ v x hφvx hφgx hvgx

private lemma gaussian_ibp_for_cutoff {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {h : ℝ} (hh : 0 < h) (φ : W1p0 volume Ω 2) :
    (2 / h) * (∫ x in (Ω : Set _), W1p.value (φ : W1p volume Ω 2) x *
        ⟪W1p.gradient (φ : W1p volume Ω 2) x, x - x₀⟫_ℝ * Real.exp (-‖x - x₀‖ ^ 2 / h)) =
      -((n : ℝ) / h) * (∫ x in (Ω : Set _), W1p.value (φ : W1p volume Ω 2) x ^ 2 *
          Real.exp (-‖x - x₀‖ ^ 2 / h)) +
        (2 / h ^ 2) * ∫ x in (Ω : Set _), ‖x - x₀‖ ^ 2 * W1p.value (φ : W1p volume Ω 2) x ^ 2 *
          Real.exp (-‖x - x₀‖ ^ 2 / h) := by
  have hlam : (0 : ℝ) < h / 4 := by positivity
  have hibp := integral_gaussian_ibp_w1p0 hΩ x₀ hlam φ
  have h4 : 4 * (h / 4) = h := by ring
  have h2 : 2 * (h / 4) = h / 2 := by ring
  rw [h4, h2] at hibp
  have hi_v : Integrable (fun x ↦ W1p.value (φ : W1p volume Ω 2) x ^ 2 *
      Real.exp (-‖x - x₀‖ ^ 2 / h)) (volume.restrict (Ω : Set _)) :=
    (integrable_sq_mul_gaussian x₀ hlam.le (W1p.value (φ : W1p volume Ω 2))).congr
      (.of_forall fun _ ↦ by dsimp only; rw [h4])
  have hi_r : Integrable (fun x ↦ ‖x - x₀‖ ^ 2 * W1p.value (φ : W1p volume Ω 2) x ^ 2 *
      Real.exp (-‖x - x₀‖ ^ 2 / h)) (volume.restrict (Ω : Set _)) :=
    (integrable_norm_sub_sq_mul_sq_mul_gaussian hΩ x₀ hlam.le φ).congr
      (.of_forall fun _ ↦ by dsimp only; rw [h4])
  have hsplit : (∫ x in (Ω : Set _), ((n : ℝ) - ‖x - x₀‖ ^ 2 / (h / 2)) *
        W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h)) =
      (n : ℝ) * (∫ x in (Ω : Set _), W1p.value (φ : W1p volume Ω 2) x ^ 2 *
          Real.exp (-‖x - x₀‖ ^ 2 / h)) -
        (2 / h) * ∫ x in (Ω : Set _), ‖x - x₀‖ ^ 2 * W1p.value (φ : W1p volume Ω 2) x ^ 2 *
          Real.exp (-‖x - x₀‖ ^ 2 / h) := by
    rw [← integral_const_mul (n : ℝ), ← integral_const_mul (2 / h),
      ← integral_sub (hi_v.const_mul (n : ℝ)) (hi_r.const_mul (2 / h))]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; field_simp [hh.ne']
  rw [hibp, hsplit]
  ring

private lemma cutoff_cross_integral_le {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {h : ℝ} (hh : 0 < h)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {Mψ : ℝ} (hMψ : 0 ≤ Mψ) (hψM : ∀ x ∈ (Ω : Set _), |ψ x| ≤ Mψ)
    (hgradψM : ∀ x ∈ (Ω : Set _), ‖∇ ψ x‖ ≤ Mψ)
    (u φ : W1p0 volume Ω 2)
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (φ : W1p volume Ω 2) x = ψ x * W1p.value (u : W1p volume Ω 2) x) :
    -(2 / h) * (∫ x in (Ω : Set _), ψ x * W1p.value (u : W1p volume Ω 2) x ^ 2 *
        ⟪∇ ψ x, x - x₀⟫_ℝ * Real.exp (-‖x - x₀‖ ^ 2 / h)) ≤
      (1 / h ^ 2) * (∫ x in (Ω : Set _), ‖x - x₀‖ ^ 2 * W1p.value (φ : W1p volume Ω 2) x ^ 2 *
          Real.exp (-‖x - x₀‖ ^ 2 / h)) +
        ∫ x in (Ω : Set _), ‖∇ ψ x‖ ^ 2 * W1p.value (u : W1p volume Ω 2) x ^ 2 *
          Real.exp (-‖x - x₀‖ ^ 2 / h) := by
  have hlam : (0 : ℝ) < h / 4 := by positivity
  have h4 : (4 : ℝ) * (h / 4) = h := by ring
  have hi_ibp := integrable_cutoff_ibp_term hΩ x₀ hh hψ hMψ hψM hgradψM u
  have hi_r : Integrable (fun x ↦ ‖x - x₀‖ ^ 2 * W1p.value (φ : W1p volume Ω 2) x ^ 2 *
      Real.exp (-‖x - x₀‖ ^ 2 / h)) (volume.restrict (Ω : Set _)) :=
    (integrable_norm_sub_sq_mul_sq_mul_gaussian hΩ x₀ hlam.le φ).congr
      (.of_forall fun _ ↦ by dsimp only; rw [h4])
  have hi_gψ := integrable_grad_psi_sq_mul_u_sq_exp x₀ hh hψ hgradψM u
  rw [← integral_const_mul (-(2 / h)), ← integral_const_mul (1 / h ^ 2),
    ← integral_add (hi_r.const_mul (1 / h ^ 2)) hi_gψ]
  refine integral_mono_ae (hi_ibp.const_mul (-(2 / h)))
    ((hi_r.const_mul (1 / h ^ 2)).add hi_gψ) ?_
  filter_upwards [hφ] with x hφx
  rw [hφx]
  exact scalar_cross_bound hh (ψ x) (Real.exp (-‖x - x₀‖ ^ 2 / h))
    (W1p.value (u : W1p volume Ω 2) x) (Real.exp_pos _).le (∇ ψ x) (x - x₀)

private lemma cutoff_ball_r2_le_and_annulus_eq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {R δ h : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hh : 0 < h)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_one : EqOn ψ 1 (closedBall x₀ ((1 + 3 * δ / 4) * R)))
    (hψ_supp : tsupport ψ ⊆ ball x₀ ((1 + δ) * R))
    (hn3 : 3 ≤ n) (u_t φ : W1p0 volume Ω 2)
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) (t : ℝ)
    (hval_t : W1p0.valueL u_t = u t)
    (hφ_eq : W1p.value (φ : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ ψ x * u t x) :
    (∫ x in (Ω : Set _), ‖x - x₀‖ ^ 2 * W1p.value (φ : W1p volume Ω 2) x ^ 2 *
        Real.exp (-‖x - x₀‖ ^ 2 / h)) ≤
      (1 + δ) ^ 2 * R ^ 2 * localizedGaussianEnergy Ω ψ x₀ h u t ∧
    (∫ x in (Ω : Set _), ‖∇ ψ x‖ ^ 2 * W1p.value (u_t : W1p volume Ω 2) x ^ 2 *
        Real.exp (-‖x - x₀‖ ^ 2 / h)) =
      ∫ x in (Ω : Set _) ∩
          (ball x₀ ((1 + δ) * R) \ closedBall x₀ ((1 + 3 * δ / 4) * R)),
        ‖∇ ψ x‖ ^ 2 * (u t x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h) := by
  have hr₁ : 0 < (1 + 3 * δ / 4) * R := by positivity
  have hlam : (0 : ℝ) < h / 4 := by positivity
  have h4 : 4 * (h / 4) = h := by ring
  have hi_r : Integrable (fun x ↦ ‖x - x₀‖ ^ 2 * W1p.value (φ : W1p volume Ω 2) x ^ 2 *
      Real.exp (-‖x - x₀‖ ^ 2 / h)) (volume.restrict (Ω : Set _)) :=
    (integrable_norm_sub_sq_mul_sq_mul_gaussian hΩ x₀ hlam.le φ).congr
      (.of_forall fun _ ↦ by dsimp only; rw [h4])
  have hi_E : Integrable (fun x ↦ (ψ x * u t x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h))
      (volume.restrict (Ω : Set _)) := by
    have hi0 : Integrable (fun x ↦ W1p.value (φ : W1p volume Ω 2) x ^ 2 *
        Real.exp (-‖x - x₀‖ ^ 2 / h)) (volume.restrict (Ω : Set _)) :=
      (integrable_sq_mul_gaussian x₀ hlam.le (W1p.value (φ : W1p volume Ω 2))).congr
        (.of_forall fun _ ↦ by dsimp only; rw [h4])
    refine hi0.congr ?_
    filter_upwards [hφ_eq] with x hx; rw [hx]
  refine ⟨?_, ?_⟩
  · rw [localizedGaussianEnergy_apply, ← integral_const_mul]
    refine integral_mono_ae hi_r (hi_E.const_mul _) ?_
    filter_upwards [hφ_eq] with x hx
    rw [hx]
    by_cases hxB : x ∈ ball x₀ ((1 + δ) * R)
    · have hle : ‖x - x₀‖ ≤ (1 + δ) * R := (dist_eq_norm x x₀ ▸ mem_ball.mp hxB).le
      have hsq : ‖x - x₀‖ ^ 2 ≤ (1 + δ) ^ 2 * R ^ 2 := by
        calc ‖x - x₀‖ ^ 2 ≤ ((1 + δ) * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
          _ = (1 + δ) ^ 2 * R ^ 2 := by ring
      have hw : 0 ≤ (ψ x * u t x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h) :=
        mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hsq hw
    · have h0 := (val_grad_eq_zero_of_notMem_tsupport hψ_supp hxB).1
      simp [h0]
  · have hgrad0_in : ∀ x ∈ closedBall x₀ ((1 + 3 * δ / 4) * R), ∇ ψ x = 0 :=
      grad_eq_zero_on_closedBall_of_eqOn hn3 hψ hr₁ hψ_one
    have hgrad0_out : ∀ x ∉ ball x₀ ((1 + δ) * R), ∇ ψ x = 0 := fun x hx ↦
      (val_grad_eq_zero_of_notMem_tsupport hψ_supp hx).2
    let A := ball x₀ ((1 + δ) * R) \ closedBall x₀ ((1 + 3 * δ / 4) * R)
    have hmeas : MeasurableSet A := measurableSet_ball.diff measurableSet_closedBall
    have hcompl : ∀ x ∉ A, ‖∇ ψ x‖ ^ 2 * (u t x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h) = 0 := by
      intro x hx
      by_cases hxB : x ∈ ball x₀ ((1 + δ) * R)
      · have hxc : x ∈ closedBall x₀ ((1 + 3 * δ / 4) * R) := by
          by_contra hnc; exact hx ⟨hxB, hnc⟩
        simp [hgrad0_in x hxc]
      · simp [hgrad0_out x hxB]
    have hval_eq : W1p.value (u_t : W1p volume Ω 2) = u t :=
      (W1p0.valueL_apply u_t).symm.trans hval_t
    have hind : A.indicator (fun x ↦ ‖∇ ψ x‖ ^ 2 * (u t x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h)) =
        fun x ↦ ‖∇ ψ x‖ ^ 2 * (u t x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h) := by
      ext x
      by_cases hx : x ∈ A
      · simp [indicator_of_mem hx]
      · simp [indicator_of_notMem hx, hcompl x hx]
    rw [hval_eq, ← MeasureTheory.setIntegral_indicator hmeas, hind]

private lemma coulomb_cutoff_integral_split {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (k : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {h : ℝ} (hh : 0 < h) (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (u_t φ v : W1p0 volume Ω 2)
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (φ : W1p volume Ω 2) x = ψ x * W1p.value (u_t : W1p volume Ω 2) x)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (v : W1p volume Ω 2) x =
        (ψ x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h)) * W1p.value (u_t : W1p volume Ω 2) x) :
    (∫ x in (Ω : Set _), (‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 -
        k / ‖x‖ * W1p.value (φ : W1p volume Ω 2) x ^ 2) * Real.exp (-‖x - x₀‖ ^ 2 / h)) =
      (∫ x in (Ω : Set _), ‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 *
          Real.exp (-‖x - x₀‖ ^ 2 / h)) -
        ∫ x in (Ω : Set _), (k / ‖x‖ * W1p.value (φ : W1p volume Ω 2) x ^ 2) *
          Real.exp (-‖x - x₀‖ ^ 2 / h) := by
  have hlam : (0 : ℝ) < h / 4 := by positivity
  have h4 : (4 : ℝ) * (h / 4) = h := by ring
  have hi_gφ : Integrable (fun x ↦ ‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 *
      Real.exp (-‖x - x₀‖ ^ 2 / h)) (volume.restrict (Ω : Set _)) :=
    (integrable_norm_gradient_sq_mul_gaussian x₀ hlam.le φ).congr
      (.of_forall fun _ ↦ by dsimp only; rw [h4])
  have hv_ae : W1p0.valueL v = W1p.value (v : W1p volume Ω 2) := W1p0.valueL_apply v
  have hi_c : Integrable (fun x ↦ (k / ‖x‖ * W1p.value (φ : W1p volume Ω 2) x ^ 2) *
      Real.exp (-‖x - x₀‖ ^ 2 / h)) (volume.restrict (Ω : Set _)) := by
    refine (MeasureTheory.L2.integrable_inner (coulombPotentialOp hn Ω k u_t)
      (W1p0.valueL v)).congr ?_
    filter_upwards [coeFn_coulombPotentialOp_ae hn Ω k u_t, hφ, hv] with x hc hp hηx
    rw [congrArg (fun f : Lp ℝ 2 (volume.restrict (Ω : Set _)) ↦ f x) hv_ae, hηx, hc, hp]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [← integral_sub hi_gφ hi_c]
  refine integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)

private lemma localizedGaussianEnergy_deriv_step {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (k : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {R δ h : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hh : 0 < h)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_one : EqOn ψ 1 (closedBall x₀ ((1 + 3 * δ / 4) * R)))
    (hψ_supp : tsupport ψ ⊆ ball x₀ ((1 + δ) * R))
    {Mψ : ℝ} (hMψ : 0 ≤ Mψ) (hψM : ∀ x ∈ (Ω : Set _), |ψ x| ≤ Mψ)
    (hgradψM : ∀ x ∈ (Ω : Set _), ‖∇ ψ x‖ ≤ Mψ)
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) (t : ℝ)
    (u_t u'_t φ v : W1p0 volume Ω 2) (hval_t : W1p0.valueL u_t = u t)
    (hpde_t : ⟪W1p0.valueL u'_t, W1p0.valueL v⟫_ℝ +
        ⟪W1p.gradient (u_t : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ =
      ⟪coulombPotentialOp hn Ω k u_t, W1p0.valueL v⟫_ℝ)
    (hφv : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (φ : W1p volume Ω 2) x = ψ x * W1p.value (u_t : W1p volume Ω 2) x)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (v : W1p volume Ω 2) x =
        (ψ x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h)) * W1p.value (u_t : W1p volume Ω 2) x)
    (hφg : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.gradient (φ : W1p volume Ω 2) x =
        ψ x • W1p.gradient (u_t : W1p volume Ω 2) x +
          W1p.value (u_t : W1p volume Ω 2) x • ∇ ψ x)
    (hvg : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.gradient (v : W1p volume Ω 2) x =
        (ψ x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h)) • W1p.gradient (u_t : W1p volume Ω 2) x +
          W1p.value (u_t : W1p volume Ω 2) x •
            ∇ (fun y ↦ ψ y ^ 2 * Real.exp (-‖y - x₀‖ ^ 2 / h)) x) :
    2 * ⟪W1p0.valueL u'_t, W1p0.valueL v⟫_ℝ ≤
      (6 * (1 + δ) ^ 2 * R ^ 2 / h ^ 2 + 2 * improvedHardyConst |k| 1) *
        localizedGaussianEnergy Ω ψ x₀ h u t +
      4 * ∫ x in (Ω : Set _) ∩
          (ball x₀ ((1 + δ) * R) \ closedBall x₀ ((1 + 3 * δ / 4) * R)),
        ‖∇ ψ x‖ ^ 2 * (u t x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h) := by
  have hcoul_eq := inner_coulomb_mul_psi_sq_exp hn k x₀ h ψ u_t φ v hφv hv
  have hgrad_eq := inner_grad_mul_psi_sq_exp hΩ x₀ hh ψ hψ hMψ hψM hgradψM u_t φ v hφv hφg hvg
  have hibp_eq := gaussian_ibp_for_cutoff hΩ x₀ hh φ
  have hcross_le := cutoff_cross_integral_le hΩ x₀ hh hψ hMψ hψM hgradψM u_t φ hφv
  have hlam : (0 : ℝ) < h / 4 := by positivity
  have h4 : (4 : ℝ) * (h / 4) = h := by ring
  have hcoul_lb := neg_mul_gaussian_le_dirichlet_sub_coulomb hn hΩ k x₀ hlam φ
  simp only [h4] at hcoul_lb
  have hcoul_split := coulomb_cutoff_integral_split hn k x₀ hh ψ u_t φ v hφv hv
  have hφ_u : W1p.value (φ : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ ψ x * u t x := by
    have hvl : W1p0.valueL u_t = W1p.value (u_t : W1p volume Ω 2) := W1p0.valueL_apply u_t
    filter_upwards [hφv] with x hx
    simp only [hx, ← congrArg (fun f : Lp ℝ 2 (volume.restrict (Ω : Set _)) ↦ f x) hvl, hval_t]
  have hE_eq : (∫ x in (Ω : Set _), W1p.value (φ : W1p volume Ω 2) x ^ 2 *
      Real.exp (-‖x - x₀‖ ^ 2 / h)) = localizedGaussianEnergy Ω ψ x₀ h u t :=
    (integral_congr_ae (hφ_u.mono fun x hx ↦ by rw [hx])).trans
      (localizedGaussianEnergy_apply Ω ψ x₀ h u t).symm
  have hcomb := ican6_algebra_combine
    (hpde := hpde_t.trans hcoul_eq)
    (hgrad := hgrad_eq)
    (hcoul := hcoul_lb)
    (hEsub := hcoul_split)
    (hibp := hibp_eq)
    (hcross := hcross_le)
  obtain ⟨hr2_le, hann_eq⟩ := cutoff_ball_r2_le_and_annulus_eq hΩ x₀ hR hδ hh hψ hψ_one
    hψ_supp hn u_t φ u t hval_t hφ_u
  have h1 := mul_le_mul_of_nonneg_left hr2_le (by positivity : (0 : ℝ) ≤ 6 / h ^ 2)
  have h2 := congrArg ((2 * improvedHardyConst |k| 1) * ·) hE_eq
  have h3 := congrArg (4 * ·) hann_eq
  exact (hcomb.trans (add_le_add (add_le_add h1 h2.le) h3.le)).trans_eq (by ring)

/-- **Cutoff energy differential inequality `Eq. (3.3)`**: for any Coulomb heat solution `u` on
`[0, T]` and smooth spatial cutoff `ψ` equal to `1` on `closedBall x₀ ((1 + 3δ/4)R)` with
`tsupport ψ ⊆ ball x₀ ((1 + δ)R)`, the localized Gaussian energy `E_loc(t)` is continuous on
`[0, T]` and differentiable on `(0, T)` with
`(d/dt) E_loc(t) ≤ (6(1+δ)²R²/h² + 2 C(|k|, 1)) E_loc(t) + 4 ∫_{Ω ∩ annulus} ‖∇ψ‖² u² w`. -/
theorem localizedGaussianEnergy_continuousOn_and_deriv_le {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {k T : ℝ}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u) (x₀ : EuclideanSpace ℝ (Fin n))
    {R δ h : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hh : 0 < h)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_range : range ψ ⊆ Icc 0 1)
    (hψ_one : EqOn ψ 1 (closedBall x₀ ((1 + 3 * δ / 4) * R)))
    (hψ_supp : tsupport ψ ⊆ ball x₀ ((1 + δ) * R)) :
    ContinuousOn (localizedGaussianEnergy Ω ψ x₀ h u) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T,
        DifferentiableAt ℝ (localizedGaussianEnergy Ω ψ x₀ h u) t ∧
        deriv (localizedGaussianEnergy Ω ψ x₀ h u) t ≤
          (6 * (1 + δ) ^ 2 * R ^ 2 / h ^ 2 + 2 * improvedHardyConst |k| 1) *
            localizedGaussianEnergy Ω ψ x₀ h u t +
          4 * ∫ x in (Ω : Set _) ∩
              (ball x₀ ((1 + δ) * R) \ closedBall x₀ ((1 + 3 * δ / 4) * R)),
            ‖∇ ψ x‖ ^ 2 * (u t x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h) := by
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    ((MeasureTheory.isWeakDirichletHeatEvolution_iff Ω T _ u).1
      ((MeasureTheory.isPerturbedDirichletHeatOn_iff Ω _ T u).1
        ((isCoulombHeatSolutionOn_iff hn Ω k T u).1 hu))).2.1
  refine ⟨continuousOn_localizedGaussianEnergy_of_continuousOn x₀ hh hψ hψ_range hu_cont,
    fun t ht ↦ ?_⟩
  obtain ⟨uV', hval, _, _, _, hd, hpde, _, _, _⟩ :=
    isCoulombHeatSolutionOn_smoothing_and_bounds hΩ hu
  obtain ⟨Mψ, Mη, hMψ, hMη, hψM, hgradψM, hηM, hgradηM⟩ :=
    cutoff_domain_bounds hΩ x₀ hh hψ hψ_range ⟨(1 + δ) * R, fun x hx ↦
      ball_subset_closedBall (hψ_supp hx)⟩
  let η : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ψ y ^ 2 * Real.exp (-‖y - x₀‖ ^ 2 / h)
  have hη : ContDiff ℝ ∞ η := (hψ.pow 2).mul (contDiff_exp_neg_div x₀ h)
  let φ_op := w1p0ContDiffSMulL Ω 2 ψ hψ hMψ (fun x _ ↦ hψM x) (fun x _ ↦ hgradψM x)
  let η_op := w1p0ContDiffSMulL Ω 2 η hη hMη hηM hgradηM
  have hφ_ae : ∀ w : W1p0 volume Ω 2, ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (φ_op w : W1p volume Ω 2) x = ψ x * W1p.value (w : W1p volume Ω 2) x :=
    fun w ↦ value_w1p0ContDiffSMulL_ae Ω 2 ψ hψ hMψ (fun x _ ↦ hψM x) (fun x _ ↦ hgradψM x) w
  have hη_ae : ∀ w : W1p0 volume Ω 2, ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (η_op w : W1p volume Ω 2) x = η x * W1p.value (w : W1p volume Ω 2) x :=
    fun w ↦ value_w1p0ContDiffSMulL_ae Ω 2 η hη hMη hηM hgradηM w
  have hderiv := hasDerivAt_localizedGaussianEnergy_eq hh x₀ ψ φ_op η_op hφ_ae hη_ae hval ht
    (hd t ht)
  refine ⟨hderiv.differentiableAt, ?_⟩
  rw [hderiv.deriv]
  exact localizedGaussianEnergy_deriv_step hn hΩ k x₀ hR hδ hh hψ hψ_one hψ_supp
    hMψ (fun x _ ↦ hψM x) (fun x _ ↦ hgradψM x) u t (dirichletHeatLift Ω u t) (uV' t)
    (φ_op (dirichletHeatLift Ω u t)) (η_op (dirichletHeatLift Ω u t))
    (hval t (Ioo_subset_Ioc_self ht)) (hpde t (Ioo_subset_Ioc_self ht) _)
    (hφ_ae _) (hη_ae _)
    (gradient_w1p0ContDiffSMulL_ae Ω 2 ψ hψ hMψ (fun x _ ↦ hψM x) (fun x _ ↦ hgradψM x) _)
    (gradient_w1p0ContDiffSMulL_ae Ω 2 η hη hMη hηM hgradηM _)

end CutoffInequality

/-! ### Step 2 & Step 3: Backward Energy Estimate (`Lemma 5`, `Eq. (3.1)` and `Eq. (3.2)`) -/

section BackwardEstimate

private lemma forward_energy_exp_4k_sq {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {k T : ℝ} (hT1 : T ≤ 1)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ‖u s‖ ^ 2 ≤ Real.exp (4 * k ^ 2) * ‖u 0‖ ^ 2 := by
  have hle := norm_sq_le_exp_mul_of_isCoulombHeatSolutionOn hu le_rfl hs.1 hs.2
  have hmu : (1 / 4 : ℝ) ≤ hardyMuStar n := by
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hardyMuStar_apply]; nlinarith
  have hμ_pos : 0 < hardyMuStar n := hardyMuStar_pos hn
  have hks : k ^ 2 / hardyMuStar n * (s - 0) ≤ 4 * k ^ 2 := by
    have h1 : k ^ 2 / hardyMuStar n ≤ 4 * k ^ 2 := by
      rw [div_le_iff₀ hμ_pos]
      calc k ^ 2 = 4 * k ^ 2 * (1 / 4 : ℝ) := by ring
        _ ≤ 4 * k ^ 2 * hardyMuStar n := mul_le_mul_of_nonneg_left hmu (by positivity)
    calc k ^ 2 / hardyMuStar n * (s - 0)
        ≤ (4 * k ^ 2) * 1 := mul_le_mul h1 (by linarith [hs.2, hT1]) (by linarith [hs.1])
          (by positivity)
      _ = 4 * k ^ 2 := mul_one _
  exact hle.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hks) (sq_nonneg _))

private lemma backward_delta_cubic_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    4 * δ ^ 3 ≤ (1 + δ) ^ 2 := by
  have h : (1 + δ) ^ 2 - 4 * δ ^ 3 = (1 - δ) * (1 + 3 * δ + 4 * δ ^ 2) := by ring
  have h1 : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have h2 : 0 ≤ 1 + 3 * δ + 4 * δ ^ 2 := by positivity
  linarith [mul_nonneg h1 h2]

private lemma backward_delta_poly_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    δ / (4 * (1 + δ) ^ 2) * (1 + 3 * δ / 2 + δ ^ 2 / 2) ≤ 1 := by
  have hden : 0 < 8 * (1 + δ) ^ 2 := by positivity
  have h1δ : 1 + δ ≠ 0 := by positivity
  rw [show δ / (4 * (1 + δ) ^ 2) * (1 + 3 * δ / 2 + δ ^ 2 / 2) =
      (2 * δ + 3 * δ ^ 2 + δ ^ 3) / (8 * (1 + δ) ^ 2) by field_simp [h1δ]; ring,
    div_le_one hden]
  have hdiff : 8 * (1 + δ) ^ 2 - (2 * δ + 3 * δ ^ 2 + δ ^ 3) =
      8 + 14 * δ + 5 * δ ^ 2 - δ ^ 3 := by ring
  have hcub : δ ^ 3 ≤ δ := by nlinarith
  linarith

private lemma one_sub_exp_neg_inv_ge_half {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) :
    (1 / 2 : ℝ) ≤ 1 - Real.exp (-(1 / T)) := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos h1
  have h3 : -(1 / T) ≤ -1 := by
    rw [neg_le_neg_iff, one_le_div hT0]
    exact hT1
  linarith [Real.exp_le_exp.mpr h3]

/-- For `δ, R, T ∈ (0, 1]` and `exp (1 / T) ≤ Q`, the backward time horizon
`h₀ = δ³ R² / (8 (1 + δ)² log Q)` lies in `(0, T / 32]`. -/
theorem backwardHeatScale_le_div_32 {δ R T Q : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hR0 : 0 < R) (hR1 : R ≤ 1) (hT : 0 < T) (hQ : Real.exp (1 / T) ≤ Q) :
    δ ^ 3 * R ^ 2 / (8 * (1 + δ) ^ 2 * Real.log Q) ∈ Ioc 0 (T / 32) := by
  have hlog_ge : 1 / T ≤ Real.log Q := by
    calc 1 / T = Real.log (Real.exp (1 / T)) := (Real.log_exp _).symm
      _ ≤ Real.log Q := Real.log_le_log (Real.exp_pos _) hQ
  have hlog_pos : 0 < Real.log Q := lt_of_lt_of_le (one_div_pos.mpr hT) hlog_ge
  refine ⟨div_pos (by positivity) (by positivity), ?_⟩
  have hRsq : R ^ 2 ≤ 1 := by nlinarith
  have hcub := backward_delta_cubic_bound hδ0 hδ1
  calc δ ^ 3 * R ^ 2 / (8 * (1 + δ) ^ 2 * Real.log Q)
      ≤ δ ^ 3 * 1 / (8 * (4 * δ ^ 3) * (1 / T)) := by gcongr
    _ = T / 32 := by field_simp [hδ0.ne', hT.ne']; norm_num

private lemma annulus_cutoff_rhs_bound {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (x₀ : EuclideanSpace ℝ (Fin n))
    {k T R δ h c_cut C₀ : ℝ} (hT1 : T ≤ 1) (hR : 0 < R) (hδ : 0 < δ) (hh : 0 < h)
    (hC₀ : 256 * c_cut ^ 2 ≤ C₀) {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hgradψ : ∀ x, ‖∇ ψ x‖ ≤ c_cut / (δ * R / 8))
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u) {s : ℝ} (hs : s ∈ Icc 0 T) :
    4 * (∫ x in (Ω : Set _) ∩
          (ball x₀ ((1 + δ) * R) \ closedBall x₀ ((1 + 3 * δ / 4) * R)),
        ‖∇ ψ x‖ ^ 2 * (u s x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h)) ≤
      (C₀ / (δ ^ 2 * R ^ 2) * Real.exp (-((1 + 3 * δ / 4) ^ 2 * R ^ 2) / h)) *
        Real.exp (4 * k ^ 2) * ‖u 0‖ ^ 2 := by
  let A := ball x₀ ((1 + δ) * R) \ closedBall x₀ ((1 + 3 * δ / 4) * R)
  let B := C₀ / (δ ^ 2 * R ^ 2) * Real.exp (-((1 + 3 * δ / 4) ^ 2 * R ^ 2) / h)
  have hC₀0 : 0 ≤ C₀ := (by positivity : 0 ≤ 256 * c_cut ^ 2).trans hC₀
  have hB0 : 0 ≤ B := mul_nonneg (div_nonneg hC₀0 (by positivity)) (Real.exp_pos _).le
  have hmeas_A : MeasurableSet ((Ω : Set _) ∩ A) :=
    Ω.isOpen.measurableSet.inter (measurableSet_ball.diff measurableSet_closedBall)
  have hu_int : Integrable (fun x ↦ (u s x) ^ 2) (volume.restrict ((Ω : Set _) ∩ A)) := by
    have h1 : Integrable (fun x ↦ (u s x) ^ 2) (volume.restrict (Ω : Set _)) := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (u s))).mp (Lp.memLp (u s))
    exact h1.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hpt : ∀ x ∈ (Ω : Set _) ∩ A,
      4 * (‖∇ ψ x‖ ^ 2 * (u s x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h)) ≤ B * (u s x) ^ 2 := by
    intro x hx
    have hnot : x ∉ closedBall x₀ ((1 + 3 * δ / 4) * R) := hx.2.2
    have hdist : (1 + 3 * δ / 4) * R ≤ ‖x - x₀‖ := by
      rw [mem_closedBall, dist_eq_norm, not_le] at hnot
      exact hnot.le
    have hsq : (1 + 3 * δ / 4) ^ 2 * R ^ 2 ≤ ‖x - x₀‖ ^ 2 := by
      calc (1 + 3 * δ / 4) ^ 2 * R ^ 2
          = ((1 + 3 * δ / 4) * R) ^ 2 := by ring
        _ ≤ ‖x - x₀‖ ^ 2 := pow_le_pow_left₀ (by positivity) hdist 2
    have hexp : Real.exp (-‖x - x₀‖ ^ 2 / h) ≤
        Real.exp (-((1 + 3 * δ / 4) ^ 2 * R ^ 2) / h) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) hh.le)
    have hg4 : 4 * ‖∇ ψ x‖ ^ 2 ≤ C₀ / (δ ^ 2 * R ^ 2) := by
      have h1 : ‖∇ ψ x‖ ^ 2 ≤ (c_cut / (δ * R / 8)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hgradψ x) 2
      have h2 : 4 * (c_cut / (δ * R / 8)) ^ 2 = (256 * c_cut ^ 2) / (δ ^ 2 * R ^ 2) := by
        field_simp [hδ.ne', hR.ne']; ring
      calc 4 * ‖∇ ψ x‖ ^ 2 ≤ 4 * (c_cut / (δ * R / 8)) ^ 2 := by gcongr
        _ = (256 * c_cut ^ 2) / (δ ^ 2 * R ^ 2) := h2
        _ ≤ C₀ / (δ ^ 2 * R ^ 2) := div_le_div_of_nonneg_right hC₀ (by positivity)
    calc 4 * (‖∇ ψ x‖ ^ 2 * (u s x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h))
        = (4 * ‖∇ ψ x‖ ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h)) * (u s x) ^ 2 := by ring
      _ ≤ B * (u s x) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hg4 hexp (Real.exp_pos _).le (div_nonneg hC₀0 (by positivity)))
            (sq_nonneg _)
  have hgrad_c : Continuous (fun x ↦ ‖∇ ψ x‖ ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h)) :=
    (((hψ.of_le (by simp) : ContDiff ℝ 1 ψ).continuous_gradient one_ne_zero).norm.pow 2).mul
      (contDiff_exp_neg_div x₀ h).continuous
  have hint_lhs : Integrable (fun x ↦ 4 * (‖∇ ψ x‖ ^ 2 * (u s x) ^ 2 *
      Real.exp (-‖x - x₀‖ ^ 2 / h))) (volume.restrict ((Ω : Set _) ∩ A)) := by
    refine (hu_int.const_mul B).mono' ((hgrad_c.aestronglyMeasurable.mul
      hu_int.aestronglyMeasurable).const_mul 4 |>.congr
      (.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)) ?_
    filter_upwards [ae_restrict_mem hmeas_A] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt x hx
  have hint_eq : 4 * (∫ x in (Ω : Set _) ∩ A, ‖∇ ψ x‖ ^ 2 * (u s x) ^ 2 *
        Real.exp (-‖x - x₀‖ ^ 2 / h)) =
      ∫ x in (Ω : Set _) ∩ A, 4 * (‖∇ ψ x‖ ^ 2 * (u s x) ^ 2 *
        Real.exp (-‖x - x₀‖ ^ 2 / h)) := (integral_const_mul 4 _).symm
  have hmono : ∫ x in (Ω : Set _) ∩ A, 4 * (‖∇ ψ x‖ ^ 2 * (u s x) ^ 2 *
        Real.exp (-‖x - x₀‖ ^ 2 / h)) ≤
      B * ∫ x in (Ω : Set _) ∩ A, (u s x) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_ae hint_lhs (hu_int.const_mul B) ?_
    filter_upwards [ae_restrict_mem hmeas_A] with x hx
    exact hpt x hx
  have hL2 : ∫ x in (Ω : Set _) ∩ A, (u s x) ^ 2 ≤ ‖u s‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using
      MeasureTheory.Lp.setIntegral_norm_sq_le_norm_sq (u s) inter_subset_left
  have hfwd := forward_energy_exp_4k_sq hn hT1 hu hs
  calc 4 * (∫ x in (Ω : Set _) ∩ A, ‖∇ ψ x‖ ^ 2 * (u s x) ^ 2 *
        Real.exp (-‖x - x₀‖ ^ 2 / h))
      = ∫ x in (Ω : Set _) ∩ A, 4 * (‖∇ ψ x‖ ^ 2 * (u s x) ^ 2 *
          Real.exp (-‖x - x₀‖ ^ 2 / h)) := hint_eq
    _ ≤ B * ∫ x in (Ω : Set _) ∩ A, (u s x) ^ 2 := hmono
    _ ≤ B * ‖u s‖ ^ 2 := mul_le_mul_of_nonneg_left hL2 hB0
    _ ≤ B * (Real.exp (4 * k ^ 2) * ‖u 0‖ ^ 2) := mul_le_mul_of_nonneg_left hfwd hB0
    _ = B * Real.exp (4 * k ^ 2) * ‖u 0‖ ^ 2 := by ring

private lemma localized_energy_ode_integrate {E_loc : ℝ → ℝ} {A M t T : ℝ}
    (htT : t ≤ T) (hT1 : T - t ≤ 1) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hcont : ContinuousOn E_loc (Icc t T))
    (hdiff : ∀ s ∈ Ioo t T, DifferentiableAt ℝ E_loc s ∧ deriv E_loc s ≤ A * E_loc s + M) :
    E_loc T ≤ Real.exp (A * (T - t)) * E_loc t + Real.exp (A * (T - t)) * M := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (-A * s) * E_loc s - (Real.exp (-A * t) * M) * s
  have hF_cont : ContinuousOn F (Icc t T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont).sub
      (continuous_const.mul continuous_id).continuousOn
  have hF_deriv : ∀ s ∈ Ioo t T,
      HasDerivAt F (Real.exp (-A * s) * (deriv E_loc s - A * E_loc s) -
        Real.exp (-A * t) * M) s := fun s hs ↦ by
    have he : HasDerivAt (fun τ : ℝ ↦ Real.exp (-A * τ)) (-A * Real.exp (-A * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-A)).exp
    have h2 : HasDerivAt (fun τ : ℝ ↦ (Real.exp (-A * t) * M) * τ)
        (Real.exp (-A * t) * M) s := by
      simpa using (hasDerivAt_id s).const_mul (Real.exp (-A * t) * M)
    exact ((he.mul (hdiff s hs).1.hasDerivAt).sub h2).congr_deriv (by ring)
  have hF_anti : AntitoneOn F (Icc t T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t T) hF_cont
      (fun s hs ↦ (hF_deriv s (by rw [interior_Icc] at hs; exact hs)).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        have hle := (hdiff s hs).2
        have hexp_le : Real.exp (-A * s) ≤ Real.exp (-A * t) :=
          Real.exp_le_exp.mpr (by nlinarith only [hA, hs.1])
        nlinarith only [Real.exp_pos (-A * s), hM, hexp_le, hle])
  have hFT := hF_anti (left_mem_Icc.mpr htT) (right_mem_Icc.mpr htT) htT
  dsimp only [F] at hFT
  have hmul := mul_le_mul_of_nonneg_left hFT (Real.exp_pos (A * T)).le
  have h1 : Real.exp (A * T) * Real.exp (-A * T) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 : Real.exp (A * T) * Real.exp (-A * t) = Real.exp (A * (T - t)) := by
    rw [← Real.exp_add]; ring_nf
  have hexp1 : Real.exp (A * T) * (Real.exp (-A * T) * E_loc T - Real.exp (-A * t) * M * T) =
      E_loc T - Real.exp (A * (T - t)) * M * T := by
    calc _ = (Real.exp (A * T) * Real.exp (-A * T)) * E_loc T -
            (Real.exp (A * T) * Real.exp (-A * t)) * M * T := by ring
      _ = _ := by rw [h1, h2, one_mul]
  have hexp2 : Real.exp (A * T) * (Real.exp (-A * t) * E_loc t - Real.exp (-A * t) * M * t) =
      Real.exp (A * (T - t)) * E_loc t - Real.exp (A * (T - t)) * M * t := by
    calc _ = (Real.exp (A * T) * Real.exp (-A * t)) * E_loc t -
            (Real.exp (A * T) * Real.exp (-A * t)) * M * t := by ring
      _ = _ := by rw [h2]
  rw [hexp1, hexp2] at hmul
  have hTt : Real.exp (A * (T - t)) * M * (T - t) ≤ Real.exp (A * (T - t)) * M * 1 :=
    mul_le_mul_of_nonneg_left hT1 (mul_nonneg (Real.exp_pos _).le hM)
  linarith only [hmul, hTt]

private lemma localizedGaussianEnergy_lower_upper_ball {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (x₀ : EuclideanSpace ℝ (Fin n))
    {R δ h : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hh : 0 < h)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_range : range ψ ⊆ Icc 0 1)
    (hψ_one : EqOn ψ 1 (closedBall x₀ ((1 + 3 * δ / 4) * R)))
    (hψ_supp : tsupport ψ ⊆ ball x₀ ((1 + δ) * R))
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) (T t : ℝ) :
    Real.exp (-R ^ 2 / h) * (∫ x in (Ω : Set _) ∩ ball x₀ R, (u T x) ^ 2) ≤
      localizedGaussianEnergy Ω ψ x₀ h u T ∧
    localizedGaussianEnergy Ω ψ x₀ h u t ≤
      ∫ x in (Ω : Set _) ∩ ball x₀ ((1 + δ) * R), (u t x) ^ 2 := by
  have hint : ∀ τ, Integrable (fun x ↦ (u τ x) ^ 2) (volume.restrict (Ω : Set _)) := fun τ ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (u τ))).mp (Lp.memLp (u τ))
  have hη_c : Continuous (fun x ↦ ψ x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h)) :=
    (hψ.continuous.pow 2).mul (contDiff_exp_neg_div x₀ h).continuous
  have hiE : ∀ τ, Integrable (fun x ↦ (ψ x * u τ x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h))
      (volume.restrict (Ω : Set _)) := fun τ ↦ by
    refine (hint τ).mono' (((hint τ).aestronglyMeasurable.mul
      hη_c.aestronglyMeasurable).congr (.of_forall fun _ ↦ by
        simp only [Pi.mul_apply]; ring)) ?_
    refine .of_forall fun x ↦ ?_
    have h01 := hψ_range (mem_range_self x)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
      mul_pow, mul_assoc, mul_comm (u τ x ^ 2), ← mul_assoc]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    exact (mul_le_of_le_one_right (sq_nonneg _) (exp_neg_div_le_one x₀ hh.le x)).trans
      (by nlinarith only [h01.1, h01.2])
  refine ⟨?_, ?_⟩
  · rw [localizedGaussianEnergy_apply]
    have hsub : (Ω : Set _) ∩ ball x₀ R ⊆ (Ω : Set _) := inter_subset_left
    have h1 : (∫ x in (Ω : Set _) ∩ ball x₀ R, (ψ x * u T x) ^ 2 *
          Real.exp (-‖x - x₀‖ ^ 2 / h)) ≤
        ∫ x in (Ω : Set _), (ψ x * u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h) :=
      setIntegral_mono_set (hiE T) (.of_forall fun _ ↦ by positivity) hsub.eventuallySubset
    have h2 : Real.exp (-R ^ 2 / h) * (∫ x in (Ω : Set _) ∩ ball x₀ R, (u T x) ^ 2) ≤
        ∫ x in (Ω : Set _) ∩ ball x₀ R,
          (ψ x * u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h) := by
      rw [← integral_const_mul]
      refine integral_mono_ae
        (((hint T).mono_measure (Measure.restrict_mono hsub le_rfl)).const_mul _)
        ((hiE T).mono_measure (Measure.restrict_mono hsub le_rfl)) ?_
      filter_upwards [ae_restrict_mem (Ω.isOpen.measurableSet.inter measurableSet_ball)]
        with x hx
      have hxB : x ∈ closedBall x₀ ((1 + 3 * δ / 4) * R) := by
        rw [mem_closedBall, dist_eq_norm]
        have hlt : ‖x - x₀‖ < R := by simpa [dist_eq_norm] using hx.2
        nlinarith only [hlt, hR, hδ]
      have hψ1 : ψ x = 1 := hψ_one hxB
      have hsq : ‖x - x₀‖ ^ 2 ≤ R ^ 2 := by
        have hlt : ‖x - x₀‖ < R := by simpa [dist_eq_norm] using hx.2
        exact pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
      have hexp : Real.exp (-R ^ 2 / h) ≤ Real.exp (-‖x - x₀‖ ^ 2 / h) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) hh.le)
      rw [hψ1, one_mul]
      exact (mul_le_mul_of_nonneg_right hexp (sq_nonneg _)).trans_eq (mul_comm _ _)
    exact h2.trans h1
  · rw [localizedGaussianEnergy_apply]
    let B := ball x₀ ((1 + δ) * R)
    have hind : B.indicator (fun x ↦ (ψ x * u t x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h)) =
        fun x ↦ (ψ x * u t x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / h) := by
      ext x
      by_cases hx : x ∈ B
      · simp [indicator_of_mem hx]
      · have h0 := (val_grad_eq_zero_of_notMem_tsupport hψ_supp hx).1
        simp [indicator_of_notMem hx, h0]
    rw [← hind, MeasureTheory.setIntegral_indicator measurableSet_ball]
    refine integral_mono_ae
      ((hiE t).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
      ((hint t).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)) ?_
    refine .of_forall fun x ↦ ?_
    have h01 := hψ_range (mem_range_self x)
    dsimp only
    rw [mul_pow, mul_assoc, mul_comm (u t x ^ 2), ← mul_assoc]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    exact (mul_le_of_le_one_right (sq_nonneg _) (exp_neg_div_le_one x₀ hh.le x)).trans
      (by nlinarith only [h01.1, h01.2])

/-- **Lemma 5 (`Eq. (3.1)` and `Eq. (3.2)`)**: for any `3 ≤ n`,
bounded open `Ω ⊂ ℝⁿ`, and Coulomb coupling `k`, there exist constants `C(k) > 0` and
`C₁(k) ≥ 1` such that for any `x₀ ∈ Ω`, `0 < T ≤ 1`, `0 < R ≤ 1`, `0 < δ ≤ 1`, and any Coulomb
heat solution `u` on `[0, T]` with `u 0 ≠ 0` and `0 < ∫_{Ω ∩ B_R(x₀)} u(T)²`, setting `h₀` by
`Eq. (3.2)` gives `h₀ ∈ (0, T)` and for every `t ∈ [T - h₀, T]`,
`‖u₀‖² ≤ C(k) exp(1 / h₀) ∫_{Ω ∩ B_{(1+δ)R}(x₀)} u(t)²`. -/
theorem backwardenergyestimate {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (k : ℝ) :
    ∃ C C₁ : ℝ, 0 < C ∧ 1 ≤ C₁ ∧
      ∀ {x₀ : EuclideanSpace ℝ (Fin n)}, x₀ ∈ (Ω : Set _) →
      ∀ {T R δ : ℝ}, 0 < T → T ≤ 1 → 0 < R → R ≤ 1 → 0 < δ → δ ≤ 1 →
      ∀ {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set _))},
        IsCoulombHeatSolutionOn hn Ω k T u →
        u 0 ≠ 0 →
        0 < ∫ x in (Ω : Set _) ∩ ball x₀ R, (u T x) ^ 2 →
        let h₀ := δ ^ 3 * R ^ 2 / (8 * (1 + δ) ^ 2 * Real.log
          (C₁ / (δ ^ 2 * R ^ 2) * Real.exp (1 / T) *
            (‖u 0‖ ^ 2 / ∫ x in (Ω : Set _) ∩ ball x₀ R, (u T x) ^ 2)));
        h₀ ∈ Ioo 0 T ∧
        ∀ t ∈ Icc (T - h₀) T,
          ‖u 0‖ ^ 2 ≤ C * Real.exp (1 / h₀) *
            ∫ x in (Ω : Set _) ∩ ball x₀ ((1 + δ) * R), (u t x) ^ 2 := by
  obtain ⟨c_cut, _, hcut⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin n))
  let C₀ : ℝ := max 1 (256 * c_cut ^ 2)
  let K₀ : ℝ := 2 * improvedHardyConst |k| 1
  let C : ℝ := 2 * Real.exp K₀
  let C₁ : ℝ := C₀ * Real.exp (K₀ + 4 * k ^ 2)
  have hC₀_ge : 1 ≤ C₀ := le_max_left _ _
  have hC₀_256 : 256 * c_cut ^ 2 ≤ C₀ := le_max_right _ _
  have hK₀_pos : 0 < K₀ :=
    mul_pos two_pos (improvedHardyConst_pos (abs_nonneg k) ⟨zero_lt_one, one_lt_two⟩)
  have hC_pos : 0 < C := mul_pos two_pos (Real.exp_pos K₀)
  have hC₁_ge : 1 ≤ C₁ :=
    one_le_mul_of_one_le_of_one_le hC₀_ge (Real.one_le_exp (by positivity))
  refine ⟨C, C₁, hC_pos, hC₁_ge, fun {x₀} _ {T R δ} hT0 hT1 hR0 hR1 hδ0 hδ1 {u} hu hu0 hI ↦ ?_⟩
  set I_R := ∫ x in (Ω : Set _) ∩ ball x₀ R, (u T x) ^ 2
  set Q := C₁ / (δ ^ 2 * R ^ 2) * Real.exp (1 / T) * (‖u 0‖ ^ 2 / I_R)
  have hu0_pos : 0 < ‖u 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  have hIR_le_T : I_R ≤ ‖u T‖ ^ 2 := by
    simpa [I_R, Real.norm_eq_abs, sq_abs] using
      MeasureTheory.Lp.setIntegral_norm_sq_le_norm_sq (u T) inter_subset_left
  have hIR_le_0 : I_R ≤ Real.exp (4 * k ^ 2) * ‖u 0‖ ^ 2 :=
    hIR_le_T.trans (forward_energy_exp_4k_sq hn hT1 hu ⟨hT0.le, le_rfl⟩)
  have hratio_ge : Real.exp (-(4 * k ^ 2)) ≤ ‖u 0‖ ^ 2 / I_R := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) hI, one_mul]
    exact hIR_le_0.trans_eq (mul_comm _ _)
  have hδ_sq : δ ^ 2 ≤ 1 := by nlinarith only [hδ0, hδ1]
  have hR_sq : R ^ 2 ≤ 1 := by nlinarith only [hR0, hR1]
  have hδR_le : δ ^ 2 * R ^ 2 ≤ 1 :=
    ((mul_le_mul_of_nonneg_right hδ_sq (sq_nonneg R)).trans_eq (one_mul _)).trans hR_sq
  have hδR_pos : 0 < δ ^ 2 * R ^ 2 := by positivity
  have hfac_ge : 1 ≤ C₁ / (δ ^ 2 * R ^ 2) * (‖u 0‖ ^ 2 / I_R) := by
    have h1 : Real.exp K₀ ≤ C₁ / (δ ^ 2 * R ^ 2) * Real.exp (-(4 * k ^ 2)) := by
      have hC_ge : C₀ ≤ C₀ / (δ ^ 2 * R ^ 2) := le_div_self (by positivity) hδR_pos hδR_le
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hC₀_ge.trans hC_ge)
          (Real.exp_pos (K₀ + 4 * k ^ 2)).le)
        (Real.exp_pos (-(4 * k ^ 2))).le
      calc Real.exp K₀ = 1 * Real.exp (K₀ + 4 * k ^ 2) * Real.exp (-(4 * k ^ 2)) := by
            rw [one_mul, ← Real.exp_add]; ring_nf
        _ ≤ C₀ / (δ ^ 2 * R ^ 2) * Real.exp (K₀ + 4 * k ^ 2) * Real.exp (-(4 * k ^ 2)) := hmul
        _ = C₁ / (δ ^ 2 * R ^ 2) * Real.exp (-(4 * k ^ 2)) := by dsimp [C₁]; ring
    exact (Real.one_le_exp hK₀_pos.le).trans
      (h1.trans (mul_le_mul_of_nonneg_left hratio_ge (by positivity)))
  have hQ : Real.exp (1 / T) ≤ Q := by
    calc Real.exp (1 / T) = Real.exp (1 / T) * 1 := (mul_one _).symm
      _ ≤ Real.exp (1 / T) * (C₁ / (δ ^ 2 * R ^ 2) * (‖u 0‖ ^ 2 / I_R)) :=
          mul_le_mul_of_nonneg_left hfac_ge (Real.exp_pos _).le
      _ = Q := by dsimp [Q]; ring
  have hlog_ge : 1 / T ≤ Real.log Q :=
    (Real.log_exp (1 / T)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hQ)
  have hlog_pos : 0 < Real.log Q := lt_of_lt_of_le (one_div_pos.mpr hT0) hlog_ge
  let h₀ := δ ^ 3 * R ^ 2 / (8 * (1 + δ) ^ 2 * Real.log Q)
  have hh₀_Ioc : h₀ ∈ Ioc 0 (T / 32) :=
    backwardHeatScale_le_div_32 hδ0 hδ1 hR0 hR1 hT0 hQ
  have hh₀_Ioo : h₀ ∈ Ioo 0 T := ⟨hh₀_Ioc.1, lt_of_le_of_lt hh₀_Ioc.2 (by linarith only [hT0])⟩
  refine ⟨hh₀_Ioo, fun t ht ↦ ?_⟩
  have hh₀_le1 : h₀ ≤ 1 := hh₀_Ioc.2.trans (by linarith only [hT0, hT1])
  let D : ℝ := δ / (4 * (1 + δ) ^ 2)
  let h : ℝ := δ ^ 2 * R ^ 2 / (2 * Real.log Q)
  have hD_pos : 0 < D := by positivity
  have hh_pos : 0 < h := by positivity
  have hDh : D * h = h₀ := by dsimp [D, h, h₀]; field_simp [hlog_pos.ne']; ring
  let r₁ := (1 + 3 * δ / 4) * R
  let r₂ := (1 + 7 * δ / 8) * R
  have hr₁₂ : r₁ < r₂ := by dsimp [r₁, r₂]; nlinarith only [hR0, hδ0]
  obtain ⟨ψ, hψ, hψ_range, hψ_one, hψ_ts, hgradψ, _⟩ := hcut x₀ (by positivity) hr₁₂
  have hψ_supp : tsupport ψ ⊆ ball x₀ ((1 + δ) * R) :=
    hψ_ts.trans (closedBall_subset_ball (by dsimp [r₂]; nlinarith only [hR0, hδ0]))
  have hgradψ' : ∀ x, ‖∇ ψ x‖ ≤ c_cut / (δ * R / 8) := fun x ↦ by
    have hgap : r₂ - r₁ = δ * R / 8 := by dsimp [r₁, r₂]; ring
    simpa only [hgap] using hgradψ x
  obtain ⟨hE_cont, hE_diff⟩ := localizedGaussianEnergy_continuousOn_and_deriv_le hn hΩ hu x₀
    hR0 hδ0 hh_pos hψ hψ_range hψ_one hψ_supp
  let A : ℝ := 6 * (1 + δ) ^ 2 * R ^ 2 / h ^ 2 + K₀
  let B : ℝ := C₀ / (δ ^ 2 * R ^ 2) * Real.exp (-((1 + 3 * δ / 4) ^ 2 * R ^ 2) / h)
  let M : ℝ := B * Real.exp (4 * k ^ 2) * ‖u 0‖ ^ 2
  have hA0 : 0 ≤ A := by positivity
  have hM0 : 0 ≤ M := by positivity
  have ht0 : 0 < t := lt_of_lt_of_le (sub_pos.mpr hh₀_Ioo.2) ht.1
  have hode := localized_energy_ode_integrate ht.2 (by linarith only [ht.1, hh₀_le1]) hA0 hM0
    (hE_cont.mono (Icc_subset_Icc ht0.le le_rfl)) (fun s hs ↦ by
      have hs0 := Ioo_subset_Ioo ht0.le le_rfl hs
      obtain ⟨hd, hle⟩ := hE_diff s hs0
      have hrhs := annulus_cutoff_rhs_bound hn x₀ hT1 hR0 hδ0 hh_pos hC₀_256 hψ hgradψ' hu
        (Ioo_subset_Icc_self hs0)
      exact ⟨hd, (hle.trans (add_le_add le_rfl hrhs)).trans_eq (by dsimp [A, B, M, K₀])⟩)
  have hTt_le : T - t ≤ D * h := by linarith only [ht.1, hDh]
  have hE_nn : 0 ≤ localizedGaussianEnergy Ω ψ x₀ h u t := by
    rw [localizedGaussianEnergy_apply]
    exact integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hexp_ADh : Real.exp (A * (T - t)) ≤ Real.exp (A * D * h) :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hTt_le hA0).trans_eq (by ring))
  have hode' : localizedGaussianEnergy Ω ψ x₀ h u T ≤
      Real.exp (A * D * h) * localizedGaussianEnergy Ω ψ x₀ h u t +
        Real.exp (A * D * h) * M :=
    hode.trans (add_le_add (mul_le_mul_of_nonneg_right hexp_ADh hE_nn)
      (mul_le_mul_of_nonneg_right hexp_ADh hM0))
  obtain ⟨hlb, hub⟩ := localizedGaussianEnergy_lower_upper_ball x₀ hR0 hδ0 hh_pos hψ hψ_range
    hψ_one hψ_supp u T t
  set I_t := ∫ x in (Ω : Set _) ∩ ball x₀ ((1 + δ) * R), (u t x) ^ 2
  have hIR_bound : I_R ≤ Real.exp (A * D * h + R ^ 2 / h) * I_t +
      Real.exp (A * D * h + R ^ 2 / h) * M := by
    have hmul := mul_le_mul_of_nonneg_left hlb (Real.exp_pos (R ^ 2 / h)).le
    have hcan : Real.exp (R ^ 2 / h) * Real.exp (-R ^ 2 / h) = 1 := by
      rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
    have hIR1 : I_R ≤ Real.exp (R ^ 2 / h) * localizedGaussianEnergy Ω ψ x₀ h u T :=
      (by rw [← mul_assoc, hcan, one_mul] :
        I_R = Real.exp (R ^ 2 / h) * (Real.exp (-R ^ 2 / h) * I_R)).trans_le hmul
    have hstep := hIR1.trans (mul_le_mul_of_nonneg_left hode' (Real.exp_pos _).le)
    have hIt_bd : Real.exp (A * D * h + R ^ 2 / h) * localizedGaussianEnergy Ω ψ x₀ h u t ≤
        Real.exp (A * D * h + R ^ 2 / h) * I_t :=
      mul_le_mul_of_nonneg_left hub (Real.exp_pos (A * D * h + R ^ 2 / h)).le
    have hsum1 : Real.exp (R ^ 2 / h) * (Real.exp (A * D * h) *
          localizedGaussianEnergy Ω ψ x₀ h u t + Real.exp (A * D * h) * M) =
        Real.exp (A * D * h + R ^ 2 / h) * localizedGaussianEnergy Ω ψ x₀ h u t +
          Real.exp (A * D * h + R ^ 2 / h) * M := by rw [Real.exp_add]; ring
    rw [hsum1] at hstep
    exact hstep.trans (add_le_add hIt_bd le_rfl)
  have hccan11 : A * D * h + R ^ 2 / h ≤ (1 + 3 * δ / 2) * R ^ 2 / h + K₀ := by
    have h1 : A * D * h + R ^ 2 / h = (1 + 3 * δ / 2) * R ^ 2 / h + K₀ * h₀ := by
      calc A * D * h + R ^ 2 / h
          = (6 * (1 + δ) ^ 2 * R ^ 2 / h ^ 2) * (δ / (4 * (1 + δ) ^ 2)) * h +
              K₀ * (D * h) + R ^ 2 / h := by dsimp [A, D]; ring
        _ = (3 * δ / 2) * (R ^ 2 / h) + K₀ * h₀ + R ^ 2 / h := by
            rw [hDh]; field_simp [hh_pos.ne']; ring
        _ = (1 + 3 * δ / 2) * R ^ 2 / h + K₀ * h₀ := by ring
    have hK₀_le : K₀ * h₀ ≤ K₀ := mul_le_of_le_one_right hK₀_pos.le hh₀_le1
    linarith only [h1, hK₀_le]
  have h10111 : Real.exp (A * D * h + R ^ 2 / h) * M ≤
      C₁ / (δ ^ 2 * R ^ 2) * Real.exp (-(δ ^ 2 * R ^ 2) / (2 * h)) * ‖u 0‖ ^ 2 := by
    have hexp_le1 := Real.exp_le_exp.mpr hccan11
    have hpoly_id : (1 + 3 * δ / 2) - (1 + 3 * δ / 4) ^ 2 = -(δ ^ 2 / 2) - δ ^ 2 / 16 := by ring
    have hpoly : (1 + 3 * δ / 2) - (1 + 3 * δ / 4) ^ 2 ≤ -(δ ^ 2 / 2) := by
      linarith only [hpoly_id, sq_nonneg δ]
    have hexp_le2 : Real.exp ((1 + 3 * δ / 2) * R ^ 2 / h + K₀) *
          Real.exp (-((1 + 3 * δ / 4) ^ 2 * R ^ 2) / h) * Real.exp (4 * k ^ 2) ≤
        Real.exp (K₀ + 4 * k ^ 2) * Real.exp (-(δ ^ 2 * R ^ 2) / (2 * h)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hrhs : K₀ + 4 * k ^ 2 + -(δ ^ 2 * R ^ 2) / (2 * h) =
          K₀ + 4 * k ^ 2 + (-(δ ^ 2 / 2)) * (R ^ 2 / h) := by ring
      have hlhs : (1 + 3 * δ / 2) * R ^ 2 / h + K₀ + -((1 + 3 * δ / 4) ^ 2 * R ^ 2) / h +
            4 * k ^ 2 =
          K₀ + 4 * k ^ 2 + ((1 + 3 * δ / 2) - (1 + 3 * δ / 4) ^ 2) * (R ^ 2 / h) := by ring
      rw [hlhs, hrhs]; gcongr
    have hmul1 : Real.exp (A * D * h + R ^ 2 / h) * M ≤
        C₀ / (δ ^ 2 * R ^ 2) * (Real.exp ((1 + 3 * δ / 2) * R ^ 2 / h + K₀) *
          Real.exp (-((1 + 3 * δ / 4) ^ 2 * R ^ 2) / h) * Real.exp (4 * k ^ 2)) * ‖u 0‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right hexp_le1 hM0).trans_eq (by dsimp [M, B]; ring)
    calc Real.exp (A * D * h + R ^ 2 / h) * M
        ≤ C₀ / (δ ^ 2 * R ^ 2) * (Real.exp ((1 + 3 * δ / 2) * R ^ 2 / h + K₀) *
            Real.exp (-((1 + 3 * δ / 4) ^ 2 * R ^ 2) / h) * Real.exp (4 * k ^ 2)) *
            ‖u 0‖ ^ 2 := hmul1
      _ ≤ C₀ / (δ ^ 2 * R ^ 2) * (Real.exp (K₀ + 4 * k ^ 2) *
            Real.exp (-(δ ^ 2 * R ^ 2) / (2 * h))) * ‖u 0‖ ^ 2 := by gcongr
      _ = C₁ / (δ ^ 2 * R ^ 2) * Real.exp (-(δ ^ 2 * R ^ 2) / (2 * h)) * ‖u 0‖ ^ 2 := by
          dsimp [C₁]; ring
  have hh_log : δ ^ 2 * R ^ 2 / (2 * h) = Real.log Q := by
    dsimp [h]; field_simp [hδ0.ne', hR0.ne', hlog_pos.ne']
  have hQ_pos : 0 < Q := lt_of_lt_of_le (Real.exp_pos _) hQ
  have hccan10 : C₁ / (δ ^ 2 * R ^ 2) * Real.exp (-(δ ^ 2 * R ^ 2) / (2 * h)) * ‖u 0‖ ^ 2 =
      Real.exp (-(1 / T)) * I_R := by
    have hexp_Q : Real.exp (-(δ ^ 2 * R ^ 2) / (2 * h)) = Q⁻¹ := by
      rw [neg_div, hh_log, Real.exp_neg, Real.exp_log hQ_pos]
    rw [hexp_Q]; dsimp [Q]
    have hC₁_pos : 0 < C₁ := by positivity
    field_simp [hC₁_pos.ne', hδ0.ne', hR0.ne', (Real.exp_pos (1 / T)).ne', hu0_pos.ne', hI.ne']
    rw [Real.exp_neg]; field_simp [(Real.exp_pos (1 / T)).ne']
  have hvalid : I_R ≤ C * Real.exp ((1 + 3 * δ / 2) * R ^ 2 / h) * I_t := by
    have hIR2 : (1 - Real.exp (-(1 / T))) * I_R ≤
        Real.exp ((1 + 3 * δ / 2) * R ^ 2 / h + K₀) * I_t := by
      have hsub := hIR_bound.trans (add_le_add le_rfl (h10111.trans_eq hccan10))
      have hexp_It : Real.exp (A * D * h + R ^ 2 / h) * I_t ≤
          Real.exp ((1 + 3 * δ / 2) * R ^ 2 / h + K₀) * I_t :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hccan11) (by
          dsimp [I_t]; exact integral_nonneg fun _ ↦ sq_nonneg _)
      linarith only [hsub, hexp_It]
    have hhalf : (1 / 2 : ℝ) * I_R ≤ (1 - Real.exp (-(1 / T))) * I_R :=
      mul_le_mul_of_nonneg_right (one_sub_exp_neg_inv_ge_half hT0 hT1) hI.le
    calc I_R = 2 * ((1 / 2 : ℝ) * I_R) := by ring
      _ ≤ 2 * (Real.exp ((1 + 3 * δ / 2) * R ^ 2 / h + K₀) * I_t) :=
          mul_le_mul_of_nonneg_left (hhalf.trans hIR2) zero_le_two
      _ = C * Real.exp ((1 + 3 * δ / 2) * R ^ 2 / h) * I_t := by
          dsimp [C]; rw [Real.exp_add]; ring
  have hu0_IR : ‖u 0‖ ^ 2 ≤ Real.exp (δ ^ 2 * R ^ 2 / (2 * h)) * I_R := by
    have hexp_eq : ‖u 0‖ ^ 2 = (δ ^ 2 * R ^ 2 / C₁) * Real.exp (-(1 / T)) *
        Real.exp (δ ^ 2 * R ^ 2 / (2 * h)) * I_R := by
      have hmul := congrArg (fun z ↦ (δ ^ 2 * R ^ 2 / C₁) *
        Real.exp (δ ^ 2 * R ^ 2 / (2 * h)) * z) hccan10
      have hcan : Real.exp (δ ^ 2 * R ^ 2 / (2 * h)) *
          Real.exp (-(δ ^ 2 * R ^ 2) / (2 * h)) = 1 := by
        rw [← Real.exp_add]; simp [neg_div]
      have hC₁_pos : 0 < C₁ := by positivity
      calc ‖u 0‖ ^ 2 = ((δ ^ 2 * R ^ 2 / C₁) * (C₁ / (δ ^ 2 * R ^ 2))) *
            (Real.exp (δ ^ 2 * R ^ 2 / (2 * h)) * Real.exp (-(δ ^ 2 * R ^ 2) / (2 * h))) *
            ‖u 0‖ ^ 2 := by rw [hcan, mul_one]; field_simp [hC₁_pos.ne', hδ0.ne', hR0.ne']
        _ = (δ ^ 2 * R ^ 2 / C₁) * Real.exp (δ ^ 2 * R ^ 2 / (2 * h)) *
            (C₁ / (δ ^ 2 * R ^ 2) * Real.exp (-(δ ^ 2 * R ^ 2) / (2 * h)) * ‖u 0‖ ^ 2) := by ring
        _ = (δ ^ 2 * R ^ 2 / C₁) * Real.exp (δ ^ 2 * R ^ 2 / (2 * h)) *
            (Real.exp (-(1 / T)) * I_R) := hmul
        _ = (δ ^ 2 * R ^ 2 / C₁) * Real.exp (-(1 / T)) *
            Real.exp (δ ^ 2 * R ^ 2 / (2 * h)) * I_R := by ring
    have hcoeff1 : δ ^ 2 * R ^ 2 / C₁ ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hδR_le.trans hC₁_ge
    have hcoeff2 : Real.exp (-(1 / T)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (one_div_nonneg.mpr hT0.le))
    have hprod : (δ ^ 2 * R ^ 2 / C₁) * Real.exp (-(1 / T)) ≤ 1 :=
      (mul_le_mul hcoeff1 hcoeff2 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
    rw [hexp_eq, mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le hI.le) hprod
  have hIt_exp : Real.exp (δ ^ 2 * R ^ 2 / (2 * h)) * I_R ≤ C * Real.exp (1 / h₀) * I_t := by
    have hcomb := mul_le_mul_of_nonneg_left hvalid (Real.exp_pos (δ ^ 2 * R ^ 2 / (2 * h))).le
    have hsum : Real.exp (δ ^ 2 * R ^ 2 / (2 * h)) *
          (C * Real.exp ((1 + 3 * δ / 2) * R ^ 2 / h) * I_t) =
        C * Real.exp ((1 + 3 * δ / 2 + δ ^ 2 / 2) * R ^ 2 / h) * I_t := by
      have he : Real.exp (δ ^ 2 * R ^ 2 / (2 * h)) * Real.exp ((1 + 3 * δ / 2) * R ^ 2 / h) =
          Real.exp ((1 + 3 * δ / 2 + δ ^ 2 / 2) * R ^ 2 / h) := by
        rw [← Real.exp_add]; congr 1; ring
      calc _ = C * (Real.exp (δ ^ 2 * R ^ 2 / (2 * h)) *
              Real.exp ((1 + 3 * δ / 2) * R ^ 2 / h)) * I_t := by ring
        _ = C * Real.exp ((1 + 3 * δ / 2 + δ ^ 2 / 2) * R ^ 2 / h) * I_t := by rw [he]
    have hexp_h0 : (1 + 3 * δ / 2 + δ ^ 2 / 2) * R ^ 2 / h ≤ 1 / h₀ := by
      have hpoly := backward_delta_poly_le hδ0 hδ1
      have hRsq : R ^ 2 ≤ 1 := by nlinarith only [hR0, hR1]
      calc (1 + 3 * δ / 2 + δ ^ 2 / 2) * R ^ 2 / h
          = (D * (1 + 3 * δ / 2 + δ ^ 2 / 2)) * R ^ 2 / (D * h) := by
              field_simp [hD_pos.ne', hh_pos.ne']
        _ = (D * (1 + 3 * δ / 2 + δ ^ 2 / 2)) * R ^ 2 / h₀ := by rw [hDh]
        _ ≤ 1 * 1 / h₀ := by gcongr
        _ = 1 / h₀ := by ring
    refine (hcomb.trans_eq hsum).trans ?_
    have hIt_nn : 0 ≤ I_t := integral_nonneg fun _ ↦ sq_nonneg _
    gcongr
  exact hu0_IR.trans hIt_exp

/-- Intended-domain non-vacuity witness for `backwardenergyestimate` on `Ω = ball 0 1 ⊂ ℝ³`. -/
theorem exists_backwardenergyestimate_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 1, isOpen_ball⟩
    ∃ (C C₁ : ℝ) (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))),
      0 < C ∧ 1 ≤ C₁ ∧ IsCoulombHeatSolutionOn (by decide : 3 ≤ 3) Ω 1 1 u ∧ u 0 ≠ 0 ∧
      0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))) ∩ ball 0 1, (u 1 x) ^ 2 ∧
      let h₀ := (1 : ℝ) ^ 3 * (1 : ℝ) ^ 2 / (8 * (1 + (1 : ℝ)) ^ 2 * Real.log
        (C₁ / ((1 : ℝ) ^ 2 * (1 : ℝ) ^ 2) * Real.exp (1 / 1) *
          (‖u 0‖ ^ 2 / ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))) ∩ ball 0 1, (u 1 x) ^ 2)));
      h₀ ∈ Ioo 0 1 ∧
      ∀ t ∈ Icc (1 - h₀) 1,
        ‖u 0‖ ^ 2 ≤ C * Real.exp (1 / h₀) *
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))) ∩ ball 0 ((1 + (1 : ℝ)) * 1),
            (u t x) ^ 2 := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 1, isOpen_ball⟩
  have hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))) := isBounded_ball
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ (Ω : Set (EuclideanSpace ℝ (Fin 3))) :=
    mem_ball_self zero_lt_one
  obtain ⟨C, C₁, hC, hC₁, hback⟩ := backwardenergyestimate (by decide : 3 ≤ 3) hbdd 1
  obtain ⟨w, hw⟩ := TauCeti.W1p0.exists_value_ne_zero (mu := volume) (Omega := Ω) (p := 2) ⟨0, h0⟩
  obtain ⟨u, hu, hu0⟩ := exists_isCoulombHeatSolution (by decide : 3 ≤ 3) hbdd 1
    (TauCeti.W1p0.valueL w)
  have hw0 : u 0 ≠ 0 := by
    rw [hu0, TauCeti.W1p0.valueL_apply]
    exact hw
  have huOn : IsCoulombHeatSolutionOn (by decide : 3 ≤ 3) Ω 1 1 u := hu.on zero_lt_one
  have hu1 : u 1 ≠ 0 :=
    ne_zero_of_isCoulombHeatSolutionOn_initial_ne_zero hbdd huOn hw0 ⟨zero_le_one, le_rfl⟩
  have hI : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))) ∩ ball 0 1, (u 1 x) ^ 2 := by
    have heq : (Ω : Set (EuclideanSpace ℝ (Fin 3))) ∩ ball 0 1 =
        (Ω : Set (EuclideanSpace ℝ (Fin 3))) := inter_self _
    rw [heq]
    have hnorm : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))), (u 1 x) ^ 2 = ‖u 1‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (u 1)
    rw [hnorm]
    exact sq_pos_of_pos (norm_pos_iff.mpr hu1)
  obtain ⟨hh₀, hmain⟩ := hback h0 zero_lt_one le_rfl zero_lt_one le_rfl zero_lt_one le_rfl huOn
    hw0 hI
  exact ⟨C, C₁, u, hC, hC₁, huOn, hw0, hI, hh₀, hmain⟩

end BackwardEstimate

end Papers.arxiv_1707_07744

end
