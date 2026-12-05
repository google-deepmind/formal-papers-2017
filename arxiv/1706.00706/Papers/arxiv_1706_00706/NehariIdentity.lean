module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wanwan Wang, "Existence and nonexistence of
solutions to Choquard equations", arXiv:1706.00706v1, https://arxiv.org/abs/1706.00706v1.
Original paper copyright (c) 2017 Wanwan Wang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_1706_00706.Defs

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Nehari Identity and Energy Formulas for Choquard Weak Solutions

This module establishes local integrability of the Choquard nonlinearity, test-function extension
to bounded compactly supported Sobolev functions in $H^1(\mathbb{R}^N)$, product-measure
integrability of the two-point Riesz kernel pairing, the exact whole-space Nehari identity, and
variational energy formulas for arbitrary weak solutions $u \in H^1(\mathbb{R}^N)$ of the
two-exponent Choquard equation across all exponents $0 < \alpha < N$, $p > 0$, and $q > 0$.

## Main declarations

* `Papers.arxiv_1706_00706.integrableOn_choquardNonlinearity_ball`,
  `Papers.arxiv_1706_00706.locallyIntegrable_choquardNonlinearity`: local integrability of
  `choquardNonlinearity α p q (W1p.value u)` on $\mathbb{R}^N$ for any weak solution
  `IsChoquardWeakSol α p q u`.
* `Papers.arxiv_1706_00706.choquardWeakSol_test_bounded_compactSupport`: testing
  `IsChoquardWeakSol`
  against any bounded compactly supported $v \in H^1(\mathbb{R}^N)$ via normalized bump
  mollification and dominated convergence.
* `Papers.arxiv_1706_00706.integrable_prod_of_isChoquardWeakSol`,
  `Papers.arxiv_1706_00706.choquardH1NormSq_eq_mul_nonlocal_of_isChoquardWeakSol`: two-point
  product
  integrability and the exact Nehari identity
  $\|u\|_{H^1(\mathbb{R}^N)}^2 = (p + q) \int_{\mathbb{R}^N} (I_\alpha * |u|^p) |u|^q\,dx$
  obtained by two-sided Sobolev truncation and smooth radial cutoffs.
* `Papers.arxiv_1706_00706.choquardEnergy_eq_mul_nonlocal_of_isChoquardWeakSol`,
  `Papers.arxiv_1706_00706.choquardEnergy_eq_mul_h1NormSq_of_isChoquardWeakSol`: exact
  representations
  of `choquardEnergy α p q u` on weak solutions in terms of `choquardNonlocalTerm` and
  `choquardH1NormSq`.

## Source correspondence

From `main.tex` (`arXiv:1706.00706v1`):

* Eq. (1.1) (lines 161–163, 213–215): `integrableOn_choquardNonlinearity_ball`,
  `locallyIntegrable_choquardNonlinearity`, `choquardWeakSol_test_bounded_compactSupport`,
  `choquardEnergy_eq_mul_nonlocal_of_isChoquardWeakSol`,
  `choquardEnergy_eq_mul_h1NormSq_of_isChoquardWeakSol`.
* Theorem 1.2 proof (lines 475–476): `integrable_prod_of_isChoquardWeakSol`,
  `choquardH1NormSq_eq_mul_nonlocal_of_isChoquardWeakSol`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_1706_00706

open TauCeti ContinuousLinearMap Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped Convolution ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### 1. Local integrability of `choquardNonlinearity` for weak solutions -/

section LocalIntegrability

/-- For any weak solution `IsChoquardWeakSol α p q u`, the Euler–Lagrange nonlinearity
`choquardNonlinearity α p q (W1p.value u)` is integrable on every open ball
`Metric.ball x₀ R` in $\mathbb{R}^N$. -/
theorem integrableOn_choquardNonlinearity_ball {N : ℕ} {α p q : ℝ} {u : ChoquardH1 N}
    (hu : IsChoquardWeakSol α p q u) (x₀ : ℝ^[N]) (R : ℝ) :
    IntegrableOn (choquardNonlinearity α p q (W1p.value u)) (ball x₀ R) volume := by
  rcases le_or_gt R 0 with hR | hR
  · rw [ball_eq_empty.mpr hR]
    exact integrableOn_empty
  · let χ : ContDiffBump x₀ := ⟨R, R + 1, hR, lt_add_one R⟩
    obtain ⟨hint, _⟩ := (isChoquardWeakSol_iff.mp hu).2 χ χ.contDiff χ.hasCompactSupport
    refine hint.integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_ball
    dsimp only
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hx), mul_one]

/-- For any weak solution `IsChoquardWeakSol α p q u`, the Euler–Lagrange nonlinearity
`choquardNonlinearity α p q (W1p.value u)` is locally integrable on $\mathbb{R}^N$. -/
theorem locallyIntegrable_choquardNonlinearity {N : ℕ} {α p q : ℝ} {u : ChoquardH1 N}
    (hu : IsChoquardWeakSol α p q u) :
    LocallyIntegrable (choquardNonlinearity α p q (W1p.value u)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball (0 : ℝ^[N])
  exact (integrableOn_choquardNonlinearity_ball hu 0 R).mono_set hKR

end LocalIntegrability

/-! ### 2. Testing `IsChoquardWeakSol` against bounded compactly supported $H^1(\mathbb{R}^N)$ -/

section TestBoundedCompactSupport

private def shrinkBump (N : ℕ) (j : ℕ) : ContDiffBump (0 : ℝ^[N]) :=
  ⟨1 / (2 * ((j : ℝ) + 1)), 1 / ((j : ℝ) + 1), by positivity, by
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    linarith⟩

private lemma tendsto_shrinkBump_rOut (N : ℕ) :
    Tendsto (fun j : ℕ ↦ (shrinkBump N j).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma ae_restrict_top_iff {N : ℕ} {P : ℝ^[N] → Prop} :
    (∀ᵐ x ∂(volume.restrict (⊤Ω[N] : Set ℝ^[N])), P x) ↔ ∀ᵐ x : ℝ^[N], P x := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma ae_eq_volume_of_restrict_top {N : ℕ} {α : Type*} {f g : ℝ^[N] → α}
    (h : f =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])] g) : f =ᵐ[volume] g :=
  ae_restrict_top_iff.mp h

private lemma setIntegral_top_eq {N : ℕ} (f : ℝ^[N] → ℝ) :
    (∫ x in (⊤Ω[N] : Set ℝ^[N]), f x) = ∫ x : ℝ^[N], f x := by
  rw [Opens.coe_top, setIntegral_univ]

private lemma integrable_volume_of_restrict_top {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : ℝ^[N] → E} (h : Integrable f (volume.restrict (⊤Ω[N] : Set ℝ^[N]))) :
    Integrable f volume := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private lemma aestronglyMeasurable_volume_of_restrict_top {N : ℕ} {E : Type*} [TopologicalSpace E]
    {f : ℝ^[N] → E} (h : AEStronglyMeasurable f (volume.restrict (⊤Ω[N] : Set ℝ^[N]))) :
    AEStronglyMeasurable f volume := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private lemma h1Pairing_eq_inner {N : ℕ} (u v : ChoquardH1 N) :
    (∫ x : ℝ^[N], ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ) +
      (∫ x : ℝ^[N], W1p.value u x * W1p.value v x) =
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ + ⟪W1p.value u, W1p.value v⟫_ℝ := by
  have hg : (∫ x : ℝ^[N], ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ) =
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
    rw [L2.inner_def]
    exact (setIntegral_top_eq _).symm
  have hv : (∫ x : ℝ^[N], W1p.value u x * W1p.value v x) =
      ⟪W1p.value u, W1p.value v⟫_ℝ := by
    rw [W1p.inner_value_eq_setIntegral, setIntegral_top_eq]
  rw [hg, hv]

private lemma tendsto_h1Pairing {N : ℕ} (u : ChoquardH1 N) {v : ChoquardH1 N}
    {w : ℕ → ChoquardH1 N} (hw : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun j ↦ (∫ x : ℝ^[N], ⟪W1p.gradient u x, W1p.gradient (w j) x⟫_ℝ) +
      (∫ x : ℝ^[N], W1p.value u x * W1p.value (w j) x))
      atTop (𝓝 ((∫ x : ℝ^[N], ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ) +
        (∫ x : ℝ^[N], W1p.value u x * W1p.value v x))) := by
  simp_rw [h1Pairing_eq_inner]
  have ⟨hw_val, hw_grad⟩ := W1p.tendsto_iff_value_gradient.mp hw
  exact ((continuous_const.inner continuous_id).tendsto _ |>.comp hw_grad).add
    ((continuous_const.inner continuous_id).tendsto _ |>.comp hw_val)

local instance {N : ℕ} : (volume.restrict (⊤Ω[N] : Set ℝ^[N])).IsAddHaarMeasure := by
  rw [Opens.coe_top, Measure.restrict_univ]
  infer_instance

private lemma exists_smooth_mollifier_rep {N : ℕ} (v : ChoquardH1 N) {M R : ℝ}
    (hM : 0 ≤ M)
    (hv_bdd : ∀ᵐ x : ℝ^[N], |W1p.value v x| ≤ M)
    (hv_supp : ∀ᵐ x : ℝ^[N], x ∉ ball 0 R → W1p.value v x = 0 ∧ W1p.gradient v x = 0)
    (j : ℕ) :
    ∃ Φ : ℝ^[N] → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) Φ ∧
      HasCompactSupport Φ ∧
      (W1p.value (W1p.normedBumpL (by norm_num) (shrinkBump N j) v) : ℝ^[N] → ℝ) =ᵐ[volume] Φ ∧
      (W1p.gradient (W1p.normedBumpL (by norm_num) (shrinkBump N j) v) : ℝ^[N] → ℝ^[N])
        =ᵐ[volume] ∇ Φ ∧
      (∀ x : ℝ^[N], |Φ x| ≤ M) ∧
      (∀ x : ℝ^[N], x ∉ ball 0 (R + 2) → Φ x = 0) := by
  set nu : Measure ℝ^[N] := volume.restrict (⊤Ω[N] : Set ℝ^[N])
  let φ := shrinkBump N j
  set w := W1p.normedBumpL (by norm_num) φ v with hw_def
  have hjet_supp : ∀ᵐ x ∂nu,
      x ∉ closedBall (0 : ℝ^[N]) R → (v : Sobolev1JetLp volume ⊤Ω[N] 2) x = 0 := by
    rw [ae_restrict_top_iff]
    filter_upwards [ae_eq_volume_of_restrict_top (W1p.coe_ae_eq_toLp_value_gradient v),
      hv_supp] with x hcoe hx hxK
    have hxB : x ∉ ball (0 : ℝ^[N]) R := fun h ↦ hxK (ball_subset_closedBall h)
    rcases hx hxB with ⟨hv0, hg0⟩
    rw [hcoe, hv0, hg0]
    rfl
  obtain ⟨Phi, hPhi_eq⟩ :=
    W1p.normedBumpL_mem_range_of_ae_eq_zero (by norm_num) φ (isCompact_closedBall (0 : ℝ^[N]) R)
      hjet_supp
  let Φ : ℝ^[N] → ℝ := Phi
  have hΦ_val : (W1p.value w : ℝ^[N] → ℝ) =ᵐ[volume] Φ := by
    rw [hw_def, ← hPhi_eq]
    exact W1p.value_ofTestFunctionₗ_top_ae Phi
  have hΦ_grad : (W1p.gradient w : ℝ^[N] → ℝ^[N]) =ᵐ[volume] ∇ Φ := by
    rw [hw_def, ← hPhi_eq]
    exact W1p.gradient_ofTestFunctionₗ_top_ae Phi
  let f₀ : ℝ^[N] → ℝ := fun x ↦ max (-M) (min M ((ball (0 : ℝ^[N]) R).indicator (W1p.value v) x))
  have hf₀_ae : (W1p.value v : ℝ^[N] → ℝ) =ᵐ[nu] f₀ := by
    apply ae_restrict_top_iff.mpr
    filter_upwards [hv_bdd, hv_supp] with x hbx hsx
    dsimp only [f₀]
    by_cases hxB : x ∈ ball (0 : ℝ^[N]) R
    · rw [indicator_of_mem hxB, min_eq_right (abs_le.mp hbx).2, max_eq_right (abs_le.mp hbx).1]
    · rw [indicator_of_notMem hxB, (hsx hxB).1, min_eq_right hM, max_eq_right (neg_nonpos.mpr hM)]
  have hf₀_mem : MemLp f₀ 2 nu := (Lp.memLp (W1p.value v)).ae_eq hf₀_ae
  have htoLp_eq : hf₀_mem.toLp f₀ = W1p.value v :=
    Lp.ext (hf₀_mem.coeFn_toLp.trans hf₀_ae.symm)
  have hf₀_bdd : ∀ y : ℝ^[N], ‖f₀ y‖ ≤ M := fun y ↦ by
    dsimp only [f₀]
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hf₀_supp : ∀ y : ℝ^[N], y ∉ ball (0 : ℝ^[N]) R → f₀ y = 0 := fun y hy ↦ by
    dsimp only [f₀]
    rw [indicator_of_notMem hy, min_eq_right hM, max_eq_right (neg_nonpos.mpr hM)]
  let ψ : ℝ^[N] → ℝ := φ.normed nu ⋆[lsmul ℝ ℝ, nu] f₀
  have hψ_cont : Continuous ψ :=
    (φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (φ.contDiff_normed (n := (⊤ : ℕ∞))) (hf₀_mem.locallyIntegrable (by norm_num))).continuous
  have hconv_ae : (W1p.value w : ℝ^[N] → ℝ) =ᵐ[volume] ψ := by
    apply ae_eq_volume_of_restrict_top
    rw [hw_def, W1p.value_normedBumpL, ← htoLp_eq]
    exact normedBumpLp_ae_eq_convolution (by norm_num) φ hf₀_mem
  have hΦ_eq_ψ : Φ = ψ := by
    have hnull : (volume : Measure ℝ^[N]) {x | Φ x ≠ ψ x} = 0 :=
      ae_iff.mp (hΦ_val.symm.trans hconv_ae)
    have hempty : {x : ℝ^[N] | Φ x ≠ ψ x} = ∅ :=
      ((isOpen_ne_fun Phi.continuous hψ_cont).measure_eq_zero_iff volume).mp hnull
    funext x
    by_contra hne
    exact eq_empty_iff_forall_notMem.mp hempty x hne
  have hrOut_le : φ.rOut ≤ 1 := by
    change 1 / ((j : ℝ) + 1) ≤ 1
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
  refine ⟨Φ, Phi.contDiff, Phi.hasCompactSupport, hΦ_val, hΦ_grad, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hΦ_eq_ψ, ← Real.norm_eq_abs]
    exact norm_convolution_lsmul_le_of_forall_norm_le φ.support_normed_eq.subset φ.nonneg_normed
      φ.integral_normed fun y _ ↦ hf₀_bdd y
  · rw [hΦ_eq_ψ]
    dsimp only [ψ]
    rw [convolution_def]
    refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
    by_cases ht : φ.normed nu t = 0
    · simp [ht]
    · have ht_ball : t ∈ ball (0 : ℝ^[N]) φ.rOut := φ.support_normed_eq.subset ht
      have hxt : x - t ∉ ball (0 : ℝ^[N]) R := by
        intro hmem
        apply hx
        rw [mem_ball_zero_iff] at ht_ball hmem ⊢
        have htri := norm_add_le (x - t) t
        rw [sub_add_cancel] at htri
        linarith
      simp [hf₀_supp (x - t) hxt]

/-- **Testing `IsChoquardWeakSol` against bounded compactly supported $H^1(\mathbb{R}^N)$
functions.** If `IsChoquardWeakSol α p q u` holds and $v \in H^1(\mathbb{R}^N)$ is essentially
bounded and vanishes almost everywhere outside a ball, then the nonlinear pairing
`choquardNonlinearity α p q (W1p.value u) * W1p.value v` is globally integrable and the weak
Euler–Lagrange identity holds against $v$. -/
theorem choquardWeakSol_test_bounded_compactSupport {N : ℕ} {α p q : ℝ}
    {u v : ChoquardH1 N} (hu : IsChoquardWeakSol α p q u)
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x : ℝ^[N], |W1p.value v x| ≤ M)
    (hv_supp : ∃ R : ℝ, 0 < R ∧ ∀ᵐ x : ℝ^[N],
      x ∉ ball 0 R → W1p.value v x = 0 ∧ W1p.gradient v x = 0) :
    Integrable (fun x ↦ choquardNonlinearity α p q (W1p.value u) x * W1p.value v x) volume ∧
    (∫ x, ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ) + (∫ x, W1p.value u x * W1p.value v x) =
      ∫ x, choquardNonlinearity α p q (W1p.value u) x * W1p.value v x := by
  obtain ⟨M, hM, hvM⟩ := hv_bdd
  obtain ⟨R, -, hvR⟩ := hv_supp
  set nl : ℝ^[N] → ℝ := choquardNonlinearity α p q (W1p.value u)
  have hnl_ball : IntegrableOn nl (ball 0 (R + 2)) volume :=
    integrableOn_choquardNonlinearity_ball hu 0 (R + 2)
  let bnd : ℝ^[N] → ℝ := (ball (0 : ℝ^[N]) (R + 2)).indicator (fun x ↦ M * |nl x|)
  have hbnd_int : Integrable bnd volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (hnl_ball.norm.const_mul M)
  have hw_tendsto : Tendsto (fun j ↦ W1p.normedBumpL (by norm_num) (shrinkBump N j) v)
      atTop (𝓝 v) :=
    W1p.tendsto_normedBumpL (by norm_num) (tendsto_shrinkBump_rOut N) v
  have hval_tendsto : Tendsto (fun j ↦ W1p.value
      (W1p.normedBumpL (by norm_num) (shrinkBump N j) v)) atTop (𝓝 (W1p.value v)) :=
    (W1p.tendsto_iff_value_gradient.mp hw_tendsto).1
  obtain ⟨ns, hns, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hval_tendsto).exists_seq_tendsto_ae
  have hns_ae' : ∀ᵐ x : ℝ^[N], Tendsto
      (fun i ↦ W1p.value (W1p.normedBumpL (by norm_num) (shrinkBump N (ns i)) v) x)
      atTop (𝓝 (W1p.value v x)) :=
    ae_restrict_top_iff.mp hns_ae
  choose Φ hΦ_cd hΦ_cs hΦ_val hΦ_grad hΦ_bdd hΦ_supp using
    exists_smooth_mollifier_rep v hM hvM hvR
  have hΦ_sub_ae : ∀ᵐ x : ℝ^[N], Tendsto (fun k ↦ Φ (ns k) x) atTop (𝓝 (W1p.value v x)) := by
    filter_upwards [hns_ae', ae_all_iff.mpr fun k ↦ hΦ_val (ns k)] with x hx hvalk
    exact hx.congr' (.of_forall fun k ↦ hvalk k)
  have hnl_meas : AEStronglyMeasurable nl volume :=
    (locallyIntegrable_choquardNonlinearity hu).aestronglyMeasurable
  have hint_target : Integrable (fun x ↦ nl x * W1p.value v x) volume := by
    refine hbnd_int.mono' (hnl_meas.mul (W1p.memLp_value v).aestronglyMeasurable) ?_
    filter_upwards [hvM, hvR] with x hbx hsx
    dsimp only [bnd]
    by_cases hx2 : x ∈ ball (0 : ℝ^[N]) (R + 2)
    · rw [indicator_of_mem hx2, Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hbx (abs_nonneg _)
    · have hxR : x ∉ ball (0 : ℝ^[N]) R := fun h ↦
        hx2 (ball_subset_ball (by linarith) h)
      rw [indicator_of_notMem hx2, (hsx hxR).1, mul_zero, norm_zero]
  refine ⟨hint_target, ?_⟩
  have hlhs_sub : Tendsto (fun k ↦
      (∫ x, ⟪W1p.gradient u x, ∇ (Φ (ns k)) x⟫_ℝ) + (∫ x, W1p.value u x * Φ (ns k) x))
      atTop (𝓝 ((∫ x, ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ) +
        (∫ x, W1p.value u x * W1p.value v x))) := by
    refine (tendsto_h1Pairing u (hw_tendsto.comp hns.tendsto_atTop)).congr fun k ↦ ?_
    dsimp only [Function.comp_def]
    have hg_eq : (∫ x, ⟪W1p.gradient u x,
        W1p.gradient (W1p.normedBumpL (by norm_num) (shrinkBump N (ns k)) v) x⟫_ℝ) =
        ∫ x, ⟪W1p.gradient u x, ∇ (Φ (ns k)) x⟫_ℝ :=
      integral_congr_ae ((hΦ_grad (ns k)).mono fun x hx ↦ by dsimp only; rw [hx])
    have hv_eq : (∫ x, W1p.value u x *
        W1p.value (W1p.normedBumpL (by norm_num) (shrinkBump N (ns k)) v) x) =
        ∫ x, W1p.value u x * Φ (ns k) x :=
      integral_congr_ae ((hΦ_val (ns k)).mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hg_eq, hv_eq]
  have hrhs_sub : Tendsto (fun k ↦ ∫ x, nl x * Φ (ns k) x)
      atTop (𝓝 (∫ x, nl x * W1p.value v x)) := by
    refine tendsto_integral_of_dominated_convergence bnd
      (fun k ↦ hnl_meas.mul (hΦ_cd (ns k)).continuous.aestronglyMeasurable) hbnd_int
      (fun k ↦ .of_forall fun x ↦ ?_)
      (hΦ_sub_ae.mono fun x hx ↦ tendsto_const_nhds.mul hx)
    dsimp only [bnd]
    by_cases hx2 : x ∈ ball (0 : ℝ^[N]) (R + 2)
    · rw [indicator_of_mem hx2, Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hΦ_bdd (ns k) x) (abs_nonneg _)
    · rw [indicator_of_notMem hx2, hΦ_supp (ns k) x hx2, mul_zero, norm_zero]
  have heq_k : ∀ k : ℕ,
      (∫ x, ⟪W1p.gradient u x, ∇ (Φ (ns k)) x⟫_ℝ) + (∫ x, W1p.value u x * Φ (ns k) x) =
        ∫ x, nl x * Φ (ns k) x := fun k ↦
    ((isChoquardWeakSol_iff.mp hu).2 (Φ (ns k)) (hΦ_cd (ns k)) (hΦ_cs (ns k))).2
  exact tendsto_nhds_unique hlhs_sub (hrhs_sub.congr fun k ↦ (heq_k k).symm)

end TestBoundedCompactSupport

/-! ### 3. Product-measure integrability and exact whole-space Nehari identity -/

section NehariIdentity

private def clampW1p {N : ℕ} (k : ℕ) (u : ChoquardH1 N) : ChoquardH1 N :=
  (W1p.posPart (by norm_num) u -
      W1p.posPartAbove (by norm_num) (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) u) -
    (W1p.posPart (by norm_num) (-u) -
      W1p.posPartAbove (by norm_num) (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) (-u))

private lemma value_clampW1p_ae {N : ℕ} (k : ℕ) (u : ChoquardH1 N) :
    ∀ᵐ x : ℝ^[N],
      W1p.value (clampW1p k u) x = max (-((k : ℝ) + 1)) (min ((k : ℝ) + 1) (W1p.value u x)) := by
  set K : ℝ := (k : ℝ) + 1
  have hK : 0 ≤ K := by positivity
  let p₁ := W1p.posPart (by norm_num) u
  let q₁ := W1p.posPartAbove (by norm_num) hK u
  let p₂ := W1p.posPart (by norm_num) (-u)
  let q₂ := W1p.posPartAbove (by norm_num) hK (-u)
  have hsub_all := ae_eq_volume_of_restrict_top (W1p.value_sub_ae (p₁ - q₁) (p₂ - q₂))
  have hsub₁ := ae_eq_volume_of_restrict_top (W1p.value_sub_ae p₁ q₁)
  have hsub₂ := ae_eq_volume_of_restrict_top (W1p.value_sub_ae p₂ q₂)
  have hp₁ : (W1p.value p₁ : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ max (W1p.value u x) 0 := by
    apply ae_eq_volume_of_restrict_top
    rw [W1p.value_posPart]
    exact Lp.coeFn_posPart (W1p.value u)
  have hq₁ := ae_eq_volume_of_restrict_top
    (W1p.value_posPartAbove_ae (by norm_num) hK u)
  have hp₂ : (W1p.value p₂ : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ max (W1p.value (-u) x) 0 := by
    apply ae_eq_volume_of_restrict_top
    rw [W1p.value_posPart]
    exact Lp.coeFn_posPart (W1p.value (-u))
  have hq₂ := ae_eq_volume_of_restrict_top
    (W1p.value_posPartAbove_ae (by norm_num) hK (-u))
  have hneg := ae_eq_volume_of_restrict_top (W1p.value_neg_ae u)
  filter_upwards [hsub_all, hsub₁, hsub₂, hp₁, hq₁, hp₂, hq₂, hneg] with
    x hsall hs1 hs2 hp1x hq1x hp2x hq2x hnegx
  change W1p.value ((p₁ - q₁) - (p₂ - q₂)) x = max (-K) (min K (W1p.value u x))
  rw [hsall, Pi.sub_apply, hs1, hs2, Pi.sub_apply, Pi.sub_apply,
    hp1x, hq1x, hp2x, hq2x, hnegx, Pi.neg_apply]
  set t := W1p.value u x
  rcases lt_or_ge t (-K) with ht | ht
  · rw [max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith),
      min_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rcases lt_or_ge t 0 with ht0 | ht0
    · rw [max_eq_right ht0.le, max_eq_right (by linarith),
        max_eq_left (by linarith), max_eq_right (by linarith),
        min_eq_right (by linarith), max_eq_right ht]
      ring
    · rcases le_or_gt t K with htK | htK
      · rw [max_eq_left ht0, max_eq_right (by linarith),
          max_eq_right (by linarith), max_eq_right (by linarith),
          min_eq_right htK, max_eq_right ht]
        ring
      · rw [max_eq_left ht0, max_eq_left (by linarith),
          max_eq_right (by linarith), max_eq_right (by linarith),
          min_eq_left htK.le, max_eq_right (by linarith)]
        ring

private lemma tendsto_posPartAbove_zero {N : ℕ} (u : ChoquardH1 N) :
    Tendsto (fun k : ℕ ↦
      W1p.posPartAbove (by norm_num) (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) u)
      atTop (𝓝 0) := by
  let qk : ℕ → ChoquardH1 N := fun k ↦
    W1p.posPartAbove (by norm_num) (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) u
  have hv0 : W1p.value (0 : ChoquardH1 N) = 0 := by
    rw [← W1p.valueL_apply, map_zero]
  have hg0 : W1p.gradient (0 : ChoquardH1 N) = 0 := by
    rw [← W1p.gradientL_apply, map_zero]
  rw [W1p.tendsto_iff_value_gradient, hv0, hg0]
  refine ⟨?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [sub_zero]
    have hsq : Tendsto (fun k : ℕ ↦ ‖W1p.value (qk k)‖ ^ 2) atTop (𝓝 0) := by
      let fk : ℕ → ℝ^[N] → ℝ := fun k x ↦ (max (W1p.value u x - ((k : ℝ) + 1)) 0) ^ 2
      have heq : ∀ k : ℕ, ‖W1p.value (qk k)‖ ^ 2 = ∫ x, fk k x := fun k ↦ by
        rw [← Lp.integral_norm_sq_eq_norm_sq, setIntegral_top_eq]
        refine integral_congr_ae ?_
        filter_upwards [ae_eq_volume_of_restrict_top
          (W1p.value_posPartAbove_ae (by norm_num)
            (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) u)] with x hv
        dsimp only [qk, fk] at hv ⊢
        rw [hv, Real.norm_eq_abs, sq_abs]
      simp_rw [heq]
      have hint_u : Integrable (fun x : ℝ^[N] ↦ |W1p.value u x| ^ 2) volume := by
        simpa only [sq_abs] using (W1p.memLp_value u).integrable_sq
      have hfk_meas : ∀ k : ℕ, AEStronglyMeasurable (fk k) volume := fun k ↦
        (((continuous_id.sub continuous_const).max continuous_const).pow
          2).comp_aestronglyMeasurable (W1p.memLp_value u).aestronglyMeasurable
      simpa only [integral_zero] using
        tendsto_integral_of_dominated_convergence (F := fk) (f := fun _ ↦ 0)
          (fun x ↦ |W1p.value u x| ^ 2) hfk_meas hint_u
          (fun k ↦ .of_forall fun x ↦ by
            dsimp only [fk]
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have hle : max (W1p.value u x - ((k : ℝ) + 1)) 0 ≤ |W1p.value u x| :=
              max_le ((sub_le_self _ (by positivity)).trans (le_abs_self _)) (abs_nonneg _)
            exact pow_le_pow_left₀ (le_max_right _ _) hle 2)
          (.of_forall fun x ↦ by
            dsimp only [fk]
            refine tendsto_const_nhds.congr' ?_
            obtain ⟨k₀, hk₀⟩ := exists_nat_gt |W1p.value u x|
            filter_upwards [eventually_ge_atTop k₀] with k hk
            have hu_le : W1p.value u x ≤ (k : ℝ) + 1 := by
              have : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
              linarith [le_abs_self (W1p.value u x)]
            rw [max_eq_right (sub_nonpos.mpr hu_le), zero_pow two_ne_zero])
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq |>.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [sub_zero]
    have hsq : Tendsto (fun k : ℕ ↦ ‖W1p.gradient (qk k)‖ ^ 2) atTop (𝓝 0) := by
      let gk : ℕ → ℝ^[N] → ℝ := fun k x ↦
        {y | (k : ℝ) + 1 < W1p.value u y}.indicator (fun y ↦ ‖W1p.gradient u y‖ ^ 2) x
      have heq : ∀ k : ℕ, ‖W1p.gradient (qk k)‖ ^ 2 = ∫ x, gk k x := fun k ↦ by
        rw [← Lp.integral_norm_sq_eq_norm_sq, setIntegral_top_eq]
        refine integral_congr_ae ?_
        filter_upwards [ae_eq_volume_of_restrict_top
          (W1p.gradient_posPartAbove_ae (by norm_num)
            (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) u)] with x hg
        dsimp only [qk, gk] at hg ⊢
        rw [hg]
        by_cases hx : (k : ℝ) + 1 < W1p.value u x <;> simp [hx]
      simp_rw [heq]
      have hint_g : Integrable (fun x : ℝ^[N] ↦ ‖W1p.gradient u x‖ ^ 2) volume :=
        integrable_volume_of_restrict_top (Lp.memLp (W1p.gradient u)).norm.integrable_sq
      have hgk_meas : ∀ k : ℕ, AEStronglyMeasurable (gk k) volume := fun k ↦
        hint_g.aestronglyMeasurable.indicator
          (measurableSet_lt measurable_const (Lp.stronglyMeasurable (W1p.value u)).measurable)
      simpa only [integral_zero] using
        tendsto_integral_of_dominated_convergence (F := gk) (f := fun _ ↦ 0)
          (fun x ↦ ‖W1p.gradient u x‖ ^ 2) hgk_meas hint_g
          (fun k ↦ .of_forall fun x ↦ by
            dsimp only [gk]
            by_cases hx : (k : ℝ) + 1 < W1p.value u x <;> simp [hx])
          (.of_forall fun x ↦ by
            dsimp only [gk]
            refine tendsto_const_nhds.congr' ?_
            obtain ⟨k₀, hk₀⟩ := exists_nat_gt |W1p.value u x|
            filter_upwards [eventually_ge_atTop k₀] with k hk
            have hx_not : x ∉ {y | (k : ℝ) + 1 < W1p.value u y} := by
              rw [mem_ofPred_eq, not_lt]
              have : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
              linarith [le_abs_self (W1p.value u x)]
            rw [indicator_of_notMem hx_not])
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq |>.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

private lemma posPart_sub_posPart_neg_eq {N : ℕ} (u : ChoquardH1 N) :
    W1p.posPart (by norm_num) u - W1p.posPart (by norm_num) (-u) = u := by
  refine W1p.ext_value (Lp.ext ?_)
  apply ae_restrict_top_iff.mpr
  have hsub := ae_eq_volume_of_restrict_top
    (W1p.value_sub_ae (W1p.posPart (by norm_num) u) (W1p.posPart (by norm_num) (-u)))
  have hp₁ : (W1p.value (W1p.posPart (by norm_num) u) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ max (W1p.value u x) 0 := by
    apply ae_eq_volume_of_restrict_top
    rw [W1p.value_posPart]
    exact Lp.coeFn_posPart (W1p.value u)
  have hp₂ : (W1p.value (W1p.posPart (by norm_num) (-u)) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ max (W1p.value (-u) x) 0 := by
    apply ae_eq_volume_of_restrict_top
    rw [W1p.value_posPart]
    exact Lp.coeFn_posPart (W1p.value (-u))
  have hneg := ae_eq_volume_of_restrict_top (W1p.value_neg_ae u)
  filter_upwards [hsub, hp₁, hp₂, hneg] with x hs h1 h2 hn
  rw [hs, Pi.sub_apply, h1, h2, hn, Pi.neg_apply]
  rcases le_or_gt 0 (W1p.value u x) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h.le, max_eq_left (neg_pos.mpr h).le, zero_sub, neg_neg]

private lemma tendsto_clampW1p {N : ℕ} (u : ChoquardH1 N) :
    Tendsto (fun k : ℕ ↦ clampW1p k u) atTop (𝓝 u) := by
  have h1 := (tendsto_const_nhds (x := W1p.posPart (by norm_num) u)).sub
    (tendsto_posPartAbove_zero u)
  have h2 := (tendsto_const_nhds (x := W1p.posPart (by norm_num) (-u))).sub
    (tendsto_posPartAbove_zero (-u))
  simpa only [clampW1p, sub_zero, posPart_sub_posPart_neg_eq] using h1.sub h2

private def baseBump (N : ℕ) : ContDiffBump (0 : ℝ^[N]) :=
  ⟨1, 2, one_pos, one_lt_two⟩

private def radialCutoff (N : ℕ) (m : ℕ) (x : ℝ^[N]) : ℝ :=
  baseBump N (((m : ℝ) + 1)⁻¹ • x)

private lemma exists_radialCutoff_bounds (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ,
      ContDiff ℝ (⊤ : ℕ∞) (radialCutoff N m) ∧
      (∀ x : ℝ^[N], 0 ≤ radialCutoff N m x ∧ radialCutoff N m x ≤ 1) ∧
      (∀ x ∈ ball (0 : ℝ^[N]) ((m : ℝ) + 1), radialCutoff N m x = 1) ∧
      (∀ x : ℝ^[N], x ∉ ball 0 (2 * ((m : ℝ) + 1)) → radialCutoff N m x = 0) ∧
      (∀ x : ℝ^[N], |radialCutoff N m x| ≤ C) ∧
      (∀ x : ℝ^[N], ‖∇ (radialCutoff N m) x‖ ≤ C * ((m : ℝ) + 1)⁻¹) ∧
      (∀ x : ℝ^[N], ‖∇ (radialCutoff N m) x‖ ≤ C) := by
  let β := baseBump N
  obtain ⟨C₀, hC₀_b⟩ := ((β.contDiff (n := 1)).continuous_fderiv
    one_ne_zero).norm.bddAbove_range_of_hasCompactSupport (β.hasCompactSupport.fderiv ℝ).norm
  let C : ℝ := max 1 C₀
  have hC1 : 1 ≤ C := le_max_left 1 C₀
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hC₀_le : ∀ z : ℝ^[N], ‖fderiv ℝ (β : ℝ^[N] → ℝ) z‖ ≤ C := fun z ↦
    (hC₀_b ⟨z, rfl⟩).trans (le_max_right 1 C₀)
  refine ⟨C, hC1, fun m ↦ ?_⟩
  set R : ℝ := (m : ℝ) + 1
  have hR1 : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (radialCutoff N m) :=
    β.contDiff.comp (contDiff_id.const_smul R⁻¹)
  have hrange : ∀ x : ℝ^[N], 0 ≤ radialCutoff N m x ∧ radialCutoff N m x ≤ 1 :=
    fun _ ↦ ⟨β.nonneg, β.le_one⟩
  have hone : ∀ x ∈ ball (0 : ℝ^[N]) R, radialCutoff N m x = 1 := fun x hx ↦ by
    apply β.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR0.le)]
    exact (inv_mul_le_one₀ hR0).mpr (mem_ball_zero_iff.mp hx).le
  have hzero : ∀ x : ℝ^[N], x ∉ ball 0 (2 * R) → radialCutoff N m x = 0 := fun x hx ↦ by
    apply β.zero_of_le_dist
    rw [mem_ball_zero_iff, not_lt] at hx
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR0.le)]
    exact (le_inv_mul_iff₀' hR0).mpr hx
  have hgrad : ∀ x : ℝ^[N], ‖∇ (radialCutoff N m) x‖ ≤ C * R⁻¹ := fun x ↦ by
    rw [norm_gradient_eq_norm_fderiv]
    have hd1 : DifferentiableAt ℝ (β : ℝ^[N] → ℝ) (R⁻¹ • x) :=
      ((β.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt
    have hd2 : HasFDerivAt (fun y : ℝ^[N] ↦ R⁻¹ • y)
        (R⁻¹ • ContinuousLinearMap.id ℝ ℝ^[N]) x :=
      (hasFDerivAt_id x).const_smul R⁻¹
    have hfd : fderiv ℝ (radialCutoff N m) x = R⁻¹ • fderiv ℝ (β : ℝ^[N] → ℝ) (R⁻¹ • x) := by
      change fderiv ℝ ((β : ℝ^[N] → ℝ) ∘ fun y ↦ R⁻¹ • y) x = _
      rw [fderiv_comp x hd1 hd2.differentiableAt, hd2.fderiv]
      ext v; simp
    rw [hfd, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR0.le), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC₀_le _) (inv_nonneg.mpr hR0.le)
  refine ⟨hcd, hrange, hone, hzero, ?_, hgrad, ?_⟩
  · intro x
    rw [abs_of_nonneg (hrange x).1]
    exact (hrange x).2.trans hC1
  · intro x
    exact (hgrad x).trans (mul_le_of_le_one_right hC0 (inv_le_one_of_one_le₀ hR1))

private lemma tendsto_inv_add_one_zero :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun m ↦ one_div ((m : ℝ) + 1)

private lemma tendsto_radialCutoff_one {N : ℕ} (x : ℝ^[N]) :
    Tendsto (fun m : ℕ ↦ radialCutoff N m x) atTop (𝓝 1) := by
  have hsmul0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ • x) atTop (𝓝 0) := by
    simpa only [zero_smul] using tendsto_inv_add_one_zero.smul_const x
  have hc := ((baseBump N).continuous.tendsto 0).comp hsmul0
  rwa [(baseBump N).one_of_mem_closedBall (mem_closedBall_self (baseBump N).rIn_pos.le)] at hc

private lemma tendsto_radialCutoff_smul {N : ℕ} (u : ChoquardH1 N)
    {C : ℝ} (hC : 0 ≤ C)
    (hcd : ∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (radialCutoff N m))
    (hrange : ∀ (m : ℕ) (x : ℝ^[N]), 0 ≤ radialCutoff N m x ∧ radialCutoff N m x ≤ 1)
    (habs : ∀ m : ℕ, ∀ x ∈ ⊤Ω[N], |radialCutoff N m x| ≤ C)
    (hgrad_unif : ∀ (m : ℕ) (x : ℝ^[N]), ‖∇ (radialCutoff N m) x‖ ≤ C * ((m : ℝ) + 1)⁻¹)
    (hgradC : ∀ m : ℕ, ∀ x ∈ ⊤Ω[N], ‖∇ (radialCutoff N m) x‖ ≤ C) :
    Tendsto (fun m : ℕ ↦
      W1p.contDiffSMul (radialCutoff N m) (hcd m) hC (habs m) (hgradC m) u) atTop (𝓝 u) := by
  let wm : ℕ → ChoquardH1 N := fun m ↦
    W1p.contDiffSMul (radialCutoff N m) (hcd m) hC (habs m) (hgradC m) u
  have hgradχ_tendsto : ∀ x : ℝ^[N],
      Tendsto (fun m : ℕ ↦ ‖∇ (radialCutoff N m) x‖) atTop (𝓝 0) := fun x ↦
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ hgrad_unif m x)
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul tendsto_inv_add_one_zero)
  rw [W1p.tendsto_iff_value_gradient]
  refine ⟨?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun m : ℕ ↦ ‖W1p.value (wm m) - W1p.value u‖ ^ 2) atTop (𝓝 0) := by
      let fm : ℕ → ℝ^[N] → ℝ := fun m x ↦ |(radialCutoff N m x - 1) * W1p.value u x| ^ 2
      have heq : ∀ m : ℕ, ‖W1p.value (wm m) - W1p.value u‖ ^ 2 = ∫ x, fm m x := fun m ↦ by
        rw [← Lp.integral_norm_sq_eq_norm_sq, setIntegral_top_eq]
        refine integral_congr_ae ?_
        filter_upwards [ae_eq_volume_of_restrict_top
          (Lp.coeFn_sub (W1p.value (wm m)) (W1p.value u)),
          ae_restrict_top_iff.mp
            (W1p.value_contDiffSMul_ae (hcd m) hC (habs m) (hgradC m) u)] with x hsub hv
        dsimp only [fm]
        rw [hsub, Pi.sub_apply, hv, smul_eq_mul, Real.norm_eq_abs]
        congr 2; ring
      simp_rw [heq]
      have hint_u : Integrable (fun x : ℝ^[N] ↦ |W1p.value u x| ^ 2) volume := by
        simpa only [sq_abs] using (W1p.memLp_value u).integrable_sq
      have hfm_meas : ∀ m : ℕ, AEStronglyMeasurable (fm m) volume := fun m ↦ by
        have hm1 : AEStronglyMeasurable
            (fun x : ℝ^[N] ↦ (radialCutoff N m x - 1) * W1p.value u x) volume :=
          ((hcd m).continuous.sub (continuous_const (y := (1 : ℝ)))).aestronglyMeasurable.mul
            (W1p.memLp_value u).aestronglyMeasurable
        exact (hm1.norm.aemeasurable.pow_const 2).aestronglyMeasurable
      simpa only [integral_zero] using
        tendsto_integral_of_dominated_convergence (F := fm) (f := fun _ ↦ 0)
          (fun x ↦ |W1p.value u x| ^ 2) hfm_meas hint_u
          (fun m ↦ .of_forall fun x ↦ by
            dsimp only [fm]
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_mul, mul_pow]
            have h1 : |radialCutoff N m x - 1| ≤ 1 := by
              rw [abs_le]
              exact ⟨by linarith [(hrange m x).1], by linarith [(hrange m x).2]⟩
            exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) h1))
          (.of_forall fun x ↦ by
            dsimp only [fm]
            have h0 : Tendsto (fun m : ℕ ↦ |(radialCutoff N m x - 1) * W1p.value u x| ^ 2)
                atTop (𝓝 (|(1 - 1) * W1p.value u x| ^ 2)) :=
              ((((tendsto_radialCutoff_one x).sub tendsto_const_nhds).mul
                tendsto_const_nhds).abs).pow 2
            simpa using h0)
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq |>.congr fun m ↦ Real.sqrt_sq (norm_nonneg _)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun m : ℕ ↦ ‖W1p.gradient (wm m) - W1p.gradient u‖ ^ 2)
        atTop (𝓝 0) := by
      let gm : ℕ → ℝ^[N] → ℝ := fun m x ↦
        ‖(radialCutoff N m x - 1) • W1p.gradient u x +
          W1p.value u x • ∇ (radialCutoff N m) x‖ ^ 2
      have heq : ∀ m : ℕ, ‖W1p.gradient (wm m) - W1p.gradient u‖ ^ 2 = ∫ x, gm m x := fun m ↦ by
        rw [← Lp.integral_norm_sq_eq_norm_sq, setIntegral_top_eq]
        refine integral_congr_ae ?_
        filter_upwards [ae_eq_volume_of_restrict_top
          (Lp.coeFn_sub (W1p.gradient (wm m)) (W1p.gradient u)),
          ae_restrict_top_iff.mp
            (W1p.gradient_contDiffSMul_ae (hcd m) hC (habs m) (hgradC m) u)] with x hsub hg
        dsimp only [gm]
        rw [hsub, Pi.sub_apply, hg, sub_smul, one_smul]
        congr 2; abel
      simp_rw [heq]
      have hint_g : Integrable (fun x : ℝ^[N] ↦ ‖W1p.gradient u x‖ ^ 2) volume :=
        integrable_volume_of_restrict_top (Lp.memLp (W1p.gradient u)).norm.integrable_sq
      have hint_u : Integrable (fun x : ℝ^[N] ↦ |W1p.value u x| ^ 2) volume := by
        simpa only [sq_abs] using (W1p.memLp_value u).integrable_sq
      have hbnd_int : Integrable (fun x : ℝ^[N] ↦
          2 * ‖W1p.gradient u x‖ ^ 2 + 2 * C ^ 2 * |W1p.value u x| ^ 2) volume :=
        (hint_g.const_mul 2).add (hint_u.const_mul (2 * C ^ 2))
      have hgm_meas : ∀ m : ℕ, AEStronglyMeasurable (gm m) volume := fun m ↦ by
        have hm1 : AEStronglyMeasurable
            (fun x : ℝ^[N] ↦ (radialCutoff N m x - 1) • W1p.gradient u x) volume :=
          ((hcd m).continuous.sub (continuous_const (y := (1 : ℝ)))).aestronglyMeasurable.smul
            (aestronglyMeasurable_volume_of_restrict_top
              (Lp.memLp (W1p.gradient u)).aestronglyMeasurable)
        have hm2 : AEStronglyMeasurable
            (fun x : ℝ^[N] ↦ W1p.value u x • ∇ (radialCutoff N m) x) volume :=
          (W1p.memLp_value u).aestronglyMeasurable.smul
            (ContDiff.continuous_gradient (hcd m) (by simp)).aestronglyMeasurable
        exact ((hm1.add hm2).norm.aemeasurable.pow_const 2).aestronglyMeasurable
      simpa only [integral_zero] using
        tendsto_integral_of_dominated_convergence (F := gm) (f := fun _ ↦ 0)
          (fun x ↦ 2 * ‖W1p.gradient u x‖ ^ 2 + 2 * C ^ 2 * |W1p.value u x| ^ 2)
          hgm_meas hbnd_int
          (fun m ↦ .of_forall fun x ↦ by
            dsimp only [gm]
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have htri := norm_add_le ((radialCutoff N m x - 1) • W1p.gradient u x)
              (W1p.value u x • ∇ (radialCutoff N m) x)
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at htri
            have h1 : |radialCutoff N m x - 1| ≤ 1 := by
              rw [abs_le]
              exact ⟨by linarith [(hrange m x).1], by linarith [(hrange m x).2]⟩
            have h2 : ‖∇ (radialCutoff N m) x‖ ≤ C := hgradC m x trivial
            have ha : |radialCutoff N m x - 1| * ‖W1p.gradient u x‖ ≤ ‖W1p.gradient u x‖ :=
              mul_le_of_le_one_left (norm_nonneg _) h1
            have hb : |W1p.value u x| * ‖∇ (radialCutoff N m) x‖ ≤ C * |W1p.value u x| := by
              rw [mul_comm C]
              exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
            have hsum : ‖(radialCutoff N m x - 1) • W1p.gradient u x +
                W1p.value u x • ∇ (radialCutoff N m) x‖ ≤
                ‖W1p.gradient u x‖ + C * |W1p.value u x| := htri.trans (add_le_add ha hb)
            have hsqle := pow_le_pow_left₀ (norm_nonneg _) hsum 2
            nlinarith [sq_nonneg (‖W1p.gradient u x‖ - C * |W1p.value u x|)])
          (.of_forall fun x ↦ by
            dsimp only [gm]
            have h1 : Tendsto (fun m : ℕ ↦ ‖(radialCutoff N m x - 1) • W1p.gradient u x‖)
                atTop (𝓝 0) := by
              simp_rw [norm_smul, Real.norm_eq_abs]
              have h := (((tendsto_radialCutoff_one x).sub
                (tendsto_const_nhds (x := (1 : ℝ)))).abs).mul
                (tendsto_const_nhds (x := ‖W1p.gradient u x‖))
              simpa using h
            have h2 : Tendsto (fun m : ℕ ↦ ‖W1p.value u x • ∇ (radialCutoff N m) x‖)
                atTop (𝓝 0) := by
              simp_rw [norm_smul, Real.norm_eq_abs]
              simpa using tendsto_const_nhds.mul (hgradχ_tendsto x)
            have hnorm0 : Tendsto (fun m : ℕ ↦ ‖(radialCutoff N m x - 1) • W1p.gradient u x +
                W1p.value u x • ∇ (radialCutoff N m) x‖) atTop (𝓝 0) :=
              squeeze_zero (fun _ ↦ norm_nonneg _)
                (fun m ↦ norm_add_le _ _) (by simpa using h1.add h2)
            simpa using hnorm0.pow 2)
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq |>.congr fun m ↦ Real.sqrt_sq (norm_nonneg _)

private lemma rpow_sub_two_mul_clamp_eq {r t : ℝ} (k : ℕ) :
    |t| ^ (r - 2) * t * max (-((k : ℝ) + 1)) (min ((k : ℝ) + 1) t) =
      if t = 0 then 0 else |t| ^ (r - 1) * min ((k : ℝ) + 1) |t| := by
  set K : ℝ := (k : ℝ) + 1
  have hK : 0 < K := by positivity
  by_cases ht0 : t = 0
  · subst ht0
    simp
  · simp only [ht0, ↓reduceIte]
    rcases lt_or_gt_of_ne ht0 with ht | ht
    · have habs : |t| = -t := abs_of_neg ht
      have hclamp : max (-K) (min K t) = -min K (-t) := by
        rw [min_eq_right (by linarith)]
        rcases le_or_gt (-t) K with hle | hgt
        · rw [max_eq_right (by linarith), min_eq_right hle, neg_neg]
        · rw [max_eq_left (by linarith), min_eq_left hgt.le]
      rw [hclamp, habs]
      have hpos : 0 < -t := neg_pos.mpr ht
      have hpow : (-t) ^ (r - 2) * (-t) = (-t) ^ (r - 1) := by
        conv_rhs => rw [show r - 1 = (r - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
      calc (-t) ^ (r - 2) * t * -min K (-t)
          = ((-t) ^ (r - 2) * (-t)) * min K (-t) := by ring
        _ = (-t) ^ (r - 1) * min K (-t) := by rw [hpow]
    · have habs : |t| = t := abs_of_pos ht
      have hclamp : max (-K) (min K t) = min K t := by
        refine max_eq_right ?_
        exact (neg_nonpos.mpr hK.le).trans (le_min hK.le ht.le)
      rw [hclamp, habs]
      have hpow : t ^ (r - 2) * t = t ^ (r - 1) := by
        conv_rhs => rw [show r - 1 = (r - 2) + 1 by ring, Real.rpow_add ht, Real.rpow_one]
      rw [hpow]

private lemma tendsto_rpow_sub_one_mul_min {r t : ℝ} (hr : 0 < r) :
    Tendsto (fun k : ℕ ↦ if t = 0 then (0 : ℝ) else |t| ^ (r - 1) * min ((k : ℝ) + 1) |t|)
      atTop (𝓝 (|t| ^ r)) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp [Real.zero_rpow hr.ne']
  · simp only [ht0, ↓reduceIte]
    have hpos : 0 < |t| := abs_pos.mpr ht0
    have hpow : |t| ^ (r - 1) * |t| = |t| ^ r := by
      conv_rhs => rw [show r = (r - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
    rw [← hpow]
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt |t|
    filter_upwards [eventually_ge_atTop k₀] with k hk
    have hk' : |t| ≤ (k : ℝ) + 1 := by
      have : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    rw [min_eq_right hk']

private lemma measurable_choquardRieszKernel_sub (N : ℕ) (α : ℝ) :
    Measurable fun z : ℝ^[N] × ℝ^[N] ↦ choquardRieszKernel N α (z.1 - z.2) := by
  have heq : (fun z : ℝ^[N] × ℝ^[N] ↦ choquardRieszKernel N α (z.1 - z.2)) =
      fun z ↦ rieszNormConst N α * ‖z.1 - z.2‖ ^ (α - (N : ℝ)) :=
    funext fun z ↦ choquardRieszKernel_def N α (z.1 - z.2)
  rw [heq]
  exact measurable_const.mul ((measurable_fst.sub measurable_snd).norm.pow_const _)

private lemma aestronglyMeasurable_choquardRieszConv_rpow {N : ℕ} (α r : ℝ)
    {f : ℝ^[N] → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (choquardRieszConv α (fun y ↦ |f y| ^ r)) volume := by
  let g := hf.mk f
  have hfg : f =ᵐ[volume] g := hf.ae_eq_mk
  have hK_meas : Measurable fun z : ℝ^[N] × ℝ^[N] ↦
      choquardRieszKernel N α (z.1 - z.2) * |g z.2| ^ r :=
    (measurable_choquardRieszKernel_sub N α).mul
      ((continuous_abs.measurable.comp (hf.stronglyMeasurable_mk.measurable.comp
        measurable_snd)).pow_const r)
  have hg_meas : StronglyMeasurable (choquardRieszConv α (fun y ↦ |g y| ^ r)) := by
    have heq : choquardRieszConv α (fun y ↦ |g y| ^ r) =
        fun x ↦ ∫ y : ℝ^[N], choquardRieszKernel N α (x - y) * |g y| ^ r :=
      funext fun x ↦ choquardRieszConv_def α _ x
    rw [heq]
    exact hK_meas.stronglyMeasurable.integral_prod_right'
  exact hg_meas.aestronglyMeasurable.congr (.of_forall fun x ↦
    choquardRieszConv_congr_ae α (hfg.symm.mono fun _ hy ↦ congrArg (|·| ^ r) hy) x)

private lemma integrable_and_integral_eq_of_monotone_tendsto {N : ℕ}
    {F : ℕ → ℝ^[N] → ℝ} {G : ℝ^[N] → ℝ} {L : ℝ}
    (hG_meas : AEStronglyMeasurable G volume)
    (hG_nn : ∀ x : ℝ^[N], 0 ≤ G x)
    (hF_int : ∀ k : ℕ, Integrable (F k) volume)
    (hF_nn : ∀ (k : ℕ) (x : ℝ^[N]), 0 ≤ F k x)
    (hF_mono : ∀ x : ℝ^[N], Monotone (fun k ↦ F k x))
    (hF_tendsto : ∀ x : ℝ^[N], Tendsto (fun k ↦ F k x) atTop (𝓝 (G x)))
    (hint_tendsto : Tendsto (fun k : ℕ ↦ ∫ x, F k x) atTop (𝓝 L)) :
    Integrable G volume ∧ (∫ x, G x) = L := by
  have hlint_tendsto : Tendsto (fun k : ℕ ↦ ∫⁻ x, ENNReal.ofReal (F k x))
      atTop (𝓝 (ENNReal.ofReal L)) := by
    have heq_lint : ∀ k : ℕ, (∫⁻ x, ENNReal.ofReal (F k x)) =
        ENNReal.ofReal (∫ x, F k x) := fun k ↦
      (ofReal_integral_eq_lintegral_ofReal (hF_int k) (.of_forall (hF_nn k))).symm
    simp_rw [heq_lint]
    exact (ENNReal.continuous_ofReal.tendsto L).comp hint_tendsto
  have hlint_mct : Tendsto (fun k : ℕ ↦ ∫⁻ x, ENNReal.ofReal (F k x))
      atTop (𝓝 (∫⁻ x, ENNReal.ofReal (G x))) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun k ↦ (hF_int k).aemeasurable.ennreal_ofReal)
      (.of_forall fun x _ _ hij ↦ ENNReal.ofReal_le_ofReal (hF_mono x hij))
      (.of_forall fun x ↦ (ENNReal.continuous_ofReal.tendsto _).comp (hF_tendsto x))
  have hlint_eq : (∫⁻ x, ENNReal.ofReal (G x)) = ENNReal.ofReal L :=
    tendsto_nhds_unique hlint_mct hlint_tendsto
  have hG_int : Integrable G volume := by
    refine ⟨hG_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hG_nn), hlint_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hG_int, ?_⟩
  have hL_nn : 0 ≤ L :=
    ge_of_tendsto hint_tendsto (.of_forall fun k ↦ integral_nonneg (hF_nn k))
  have hofReal := (ofReal_integral_eq_lintegral_ofReal hG_int (.of_forall hG_nn)).trans hlint_eq
  have htoReal := congrArg ENNReal.toReal hofReal
  rw [ENNReal.toReal_ofReal (integral_nonneg hG_nn), ENNReal.toReal_ofReal hL_nn] at htoReal
  exact htoReal

private lemma integrable_and_integral_eq_of_radialCutoff_tendsto {N : ℕ}
    {G : ℝ^[N] → ℝ} {L : ℝ}
    (hG_meas : AEStronglyMeasurable G volume)
    (hG_nn : ∀ x : ℝ^[N], 0 ≤ G x)
    (hrange : ∀ (m : ℕ) (x : ℝ^[N]), 0 ≤ radialCutoff N m x ∧ radialCutoff N m x ≤ 1)
    (hone : ∀ (m : ℕ), ∀ x ∈ ball (0 : ℝ^[N]) ((m : ℝ) + 1), radialCutoff N m x = 1)
    (hGm_int : ∀ m : ℕ, Integrable (fun x : ℝ^[N] ↦ radialCutoff N m x * G x) volume)
    (hint_tendsto : Tendsto (fun m : ℕ ↦ ∫ x, radialCutoff N m x * G x) atTop (𝓝 L)) :
    Integrable G volume ∧ L = ∫ x, G x := by
  have hG_int : Integrable G volume := by
    let Hm : ℕ → ℝ^[N] → ℝ≥0∞ := fun m x ↦
      (ball (0 : ℝ^[N]) ((m : ℝ) + 1)).indicator (fun y ↦ ENNReal.ofReal (G y)) x
    have hHm_meas : ∀ m : ℕ, AEMeasurable (Hm m) volume := fun m ↦
      hG_meas.aemeasurable.ennreal_ofReal.indicator measurableSet_ball
    have hHm_mono : ∀ x : ℝ^[N], Monotone (fun m ↦ Hm m x) := fun x i j hij ↦ by
      refine indicator_le_indicator_of_subset (ball_subset_ball ?_) (fun _ ↦ bot_le) x
      have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
      linarith
    have hHm_tendsto : ∀ x : ℝ^[N],
        Tendsto (fun m ↦ Hm m x) atTop (𝓝 (ENNReal.ofReal (G x))) := fun x ↦ by
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨m₀, hm₀⟩ := exists_nat_gt ‖x‖
      filter_upwards [eventually_ge_atTop m₀] with m hm
      have hxm : x ∈ ball (0 : ℝ^[N]) ((m : ℝ) + 1) := by
        rw [mem_ball_zero_iff]
        have : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith
      dsimp only [Hm]
      rw [indicator_of_mem hxm]
    have hHm_le : ∀ m : ℕ,
        (∫⁻ x, Hm m x) ≤ ENNReal.ofReal (∫ x, radialCutoff N m x * G x) := fun m ↦ by
      rw [ofReal_integral_eq_lintegral_ofReal (hGm_int m)
        (.of_forall fun x ↦ mul_nonneg (hrange m x).1 (hG_nn x))]
      refine lintegral_mono fun x ↦ ?_
      dsimp only [Hm]
      by_cases hxm : x ∈ ball (0 : ℝ^[N]) ((m : ℝ) + 1)
      · rw [indicator_of_mem hxm, hone m x hxm, one_mul]
      · rw [indicator_of_notMem hxm]
        exact bot_le
    have hlint_mct := lintegral_tendsto_of_tendsto_of_monotone hHm_meas
      (.of_forall hHm_mono) (.of_forall hHm_tendsto)
    have hlint_ub := (ENNReal.continuous_ofReal.tendsto _).comp hint_tendsto
    have hle_fin : (∫⁻ x, ENNReal.ofReal (G x)) ≤ ENNReal.ofReal L :=
      le_of_tendsto_of_tendsto hlint_mct hlint_ub (.of_forall hHm_le)
    refine ⟨hG_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hG_nn)]
    exact hle_fin.trans_lt ENNReal.ofReal_lt_top
  have hdct : Tendsto (fun m : ℕ ↦ ∫ x, radialCutoff N m x * G x) atTop (𝓝 (∫ x, G x)) := by
    refine tendsto_integral_of_dominated_convergence G
      (fun m ↦ (hGm_int m).aestronglyMeasurable) hG_int
      (fun m ↦ .of_forall fun x ↦ ?_)
      (.of_forall fun x ↦ by
        simpa only [one_mul] using (tendsto_radialCutoff_one x).mul tendsto_const_nhds)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hrange m x).1 (hG_nn x))]
    exact mul_le_of_le_one_left (hG_nn x) (hrange m x).2
  exact ⟨hG_int, tendsto_nhds_unique hint_tendsto hdct⟩

private lemma fixed_cutoff_clamp_limit {N : ℕ} {α p q C : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp : 0 < p) (hq : 0 < q) (hC0 : 0 ≤ C)
    (hcd : ∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (radialCutoff N m))
    (hrange : ∀ (m : ℕ) (x : ℝ^[N]), 0 ≤ radialCutoff N m x ∧ radialCutoff N m x ≤ 1)
    (hzero : ∀ (m : ℕ) (x : ℝ^[N]), x ∉ ball 0 (2 * ((m : ℝ) + 1)) → radialCutoff N m x = 0)
    (habs : ∀ m : ℕ, ∀ x ∈ ⊤Ω[N], |radialCutoff N m x| ≤ C)
    (hgradC : ∀ m : ℕ, ∀ x ∈ ⊤Ω[N], ‖∇ (radialCutoff N m) x‖ ≤ C)
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α p q u) (m : ℕ) :
    let f : ℝ^[N] → ℝ := ⇑(W1p.value u)
    let G : ℝ^[N] → ℝ := fun x ↦
      q * choquardRieszConv α (fun y ↦ |f y| ^ p) x * |f x| ^ q +
        p * choquardRieszConv α (fun y ↦ |f y| ^ q) x * |f x| ^ p
    let um := W1p.contDiffSMul (radialCutoff N m) (hcd m) hC0 (habs m) (hgradC m) u
    Integrable (fun x : ℝ^[N] ↦ radialCutoff N m x * G x) volume ∧
    (∫ x, ⟪W1p.gradient u x, W1p.gradient um x⟫_ℝ) +
      (∫ x, W1p.value u x * W1p.value um x) =
      ∫ x, radialCutoff N m x * G x := by
  set f : ℝ^[N] → ℝ := ⇑(W1p.value u)
  have hf_meas : AEStronglyMeasurable f volume := (W1p.memLp_value u).aestronglyMeasurable
  set Cp : ℝ^[N] → ℝ := choquardRieszConv α (fun y ↦ |f y| ^ p)
  set Cq : ℝ^[N] → ℝ := choquardRieszConv α (fun y ↦ |f y| ^ q)
  have hCp_nn : ∀ x : ℝ^[N], 0 ≤ Cp x := fun x ↦
    choquardRieszConv_nonneg hα₀ hαN (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) x
  have hCq_nn : ∀ x : ℝ^[N], 0 ≤ Cq x := fun x ↦
    choquardRieszConv_nonneg hα₀ hαN (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) x
  have hCp_meas := aestronglyMeasurable_choquardRieszConv_rpow α p hf_meas
  have hCq_meas := aestronglyMeasurable_choquardRieszConv_rpow α q hf_meas
  set G : ℝ^[N] → ℝ := fun x ↦ q * Cp x * |f x| ^ q + p * Cq x * |f x| ^ p
  have hG_nn : ∀ x : ℝ^[N], 0 ≤ G x := fun x ↦
    add_nonneg
      (mul_nonneg (mul_nonneg hq.le (hCp_nn x)) (Real.rpow_nonneg (abs_nonneg _) _))
      (mul_nonneg (mul_nonneg hp.le (hCq_nn x)) (Real.rpow_nonneg (abs_nonneg _) _))
  have hG_meas : AEStronglyMeasurable G volume :=
    ((hCp_meas.const_mul q).mul (hf_meas.norm.aemeasurable.pow_const q).aestronglyMeasurable).add
      ((hCq_meas.const_mul p).mul (hf_meas.norm.aemeasurable.pow_const p).aestronglyMeasurable)
  let um := W1p.contDiffSMul (radialCutoff N m) (hcd m) hC0 (habs m) (hgradC m) u
  let vmk : ℕ → ChoquardH1 N := fun k ↦
    W1p.contDiffSMul (radialCutoff N m) (hcd m) hC0 (habs m) (hgradC m) (clampW1p k u)
  let Fmk : ℕ → ℝ^[N] → ℝ := fun k x ↦
    radialCutoff N m x *
      (q * Cp x * (if f x = 0 then 0 else |f x| ^ (q - 1) * min ((k : ℝ) + 1) |f x|) +
        p * Cq x * (if f x = 0 then 0 else |f x| ^ (p - 1) * min ((k : ℝ) + 1) |f x|))
  have hFmk_nn : ∀ (k : ℕ) (x : ℝ^[N]), 0 ≤ Fmk k x := fun k x ↦ by
    dsimp only [Fmk]
    refine mul_nonneg (hrange m x).1 (add_nonneg ?_ ?_)
    · split_ifs
      · exact mul_nonneg (mul_nonneg hq.le (hCp_nn x)) le_rfl
      · exact mul_nonneg (mul_nonneg hq.le (hCp_nn x))
          (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (le_min (by positivity) (abs_nonneg _)))
    · split_ifs
      · exact mul_nonneg (mul_nonneg hp.le (hCq_nn x)) le_rfl
      · exact mul_nonneg (mul_nonneg hp.le (hCq_nn x))
          (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (le_min (by positivity) (abs_nonneg _)))
  have hFmk_mono : ∀ x : ℝ^[N], Monotone (fun k ↦ Fmk k x) := fun x i j hij ↦ by
    dsimp only [Fmk]
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by
      have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
      linarith
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (hrange m x).1
    · split_ifs
      · exact le_rfl
      · exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (min_le_min_right _ hij') (Real.rpow_nonneg (abs_nonneg _) _))
          (mul_nonneg hq.le (hCp_nn x))
    · split_ifs
      · exact le_rfl
      · exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (min_le_min_right _ hij') (Real.rpow_nonneg (abs_nonneg _) _))
          (mul_nonneg hp.le (hCq_nn x))
  have hFmk_tendsto : ∀ x : ℝ^[N],
      Tendsto (fun k ↦ Fmk k x) atTop (𝓝 (radialCutoff N m x * G x)) := fun x ↦ by
    dsimp only [Fmk, G]
    exact tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul (tendsto_rpow_sub_one_mul_min hq)).add
        (tendsto_const_nhds.mul (tendsto_rpow_sub_one_mul_min hp)))
  have htest_k : ∀ k : ℕ,
      Integrable (Fmk k) volume ∧
      (∫ x, ⟪W1p.gradient u x, W1p.gradient (vmk k) x⟫_ℝ) +
        (∫ x, W1p.value u x * W1p.value (vmk k) x) = ∫ x, Fmk k x := by
    intro k
    have hval_vmk : ∀ᵐ x : ℝ^[N],
        W1p.value (vmk k) x =
          radialCutoff N m x * max (-((k : ℝ) + 1)) (min ((k : ℝ) + 1) (f x)) := by
      filter_upwards [ae_restrict_top_iff.mp
        (W1p.value_contDiffSMul_ae (hcd m) hC0 (habs m) (hgradC m) (clampW1p k u)),
        value_clampW1p_ae k u] with x hv hcl
      dsimp only [vmk, f] at hv hcl ⊢
      rw [hv, hcl, smul_eq_mul]
    have hgrad_vmk : ∀ᵐ x : ℝ^[N],
        W1p.gradient (vmk k) x =
          radialCutoff N m x • W1p.gradient (clampW1p k u) x +
            W1p.value (clampW1p k u) x • ∇ (radialCutoff N m) x :=
      ae_restrict_top_iff.mp
        (W1p.gradient_contDiffSMul_ae (hcd m) hC0 (habs m) (hgradC m) (clampW1p k u))
    have hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x : ℝ^[N], |W1p.value (vmk k) x| ≤ M := by
      refine ⟨(k : ℝ) + 1, by positivity, hval_vmk.mono fun x hx ↦ ?_⟩
      rw [hx, abs_mul, abs_of_nonneg (hrange m x).1]
      have hcl_le : |max (-((k : ℝ) + 1)) (min ((k : ℝ) + 1) (f x))| ≤ (k : ℝ) + 1 := by
        rw [abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
          (min_le_left _ _)⟩
      exact (mul_le_of_le_one_left (abs_nonneg _) (hrange m x).2).trans hcl_le
    have hv_supp : ∃ R : ℝ, 0 < R ∧ ∀ᵐ x : ℝ^[N],
        x ∉ ball 0 R → W1p.value (vmk k) x = 0 ∧ W1p.gradient (vmk k) x = 0 := by
      refine ⟨2 * ((m : ℝ) + 1) + 1, by positivity, ?_⟩
      filter_upwards [hval_vmk, hgrad_vmk] with x hv hg hxR
      have hx_out : ∀ᶠ y in 𝓝 x, radialCutoff N m y = 0 := by
        have hlt : 2 * ((m : ℝ) + 1) < ‖x‖ := by
          rw [mem_ball_zero_iff, not_lt] at hxR
          linarith
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlt] with y hy
        exact hzero m y (by rw [mem_ball_zero_iff, not_lt]; exact hy.le)
      have hgχ0 : ∇ (radialCutoff N m) x = 0 := by
        have hev : radialCutoff N m =ᶠ[𝓝 x] 0 := hx_out
        rw [hev.gradient_eq, Pi.zero_def, gradient_fun_const]
      rw [hv, hg, hx_out.self_of_nhds, hgχ0, zero_mul, zero_smul, smul_zero, add_zero]
      exact ⟨rfl, rfl⟩
    obtain ⟨hint_nl, heq_nl⟩ := choquardWeakSol_test_bounded_compactSupport hu hv_bdd hv_supp
    have hae_eq : (fun x : ℝ^[N] ↦ choquardNonlinearity α p q f x * W1p.value (vmk k) x)
        =ᵐ[volume] Fmk k := by
      filter_upwards [hval_vmk] with x hv
      rw [hv, choquardNonlinearity_def]
      dsimp only [Fmk, Cp, Cq, f]
      have h1 := rpow_sub_two_mul_clamp_eq (r := q) (t := f x) k
      have h2 := rpow_sub_two_mul_clamp_eq (r := p) (t := f x) k
      calc (q * Cp x * |f x| ^ (q - 2) * f x + p * Cq x * |f x| ^ (p - 2) * f x) *
            (radialCutoff N m x * max (-((k : ℝ) + 1)) (min ((k : ℝ) + 1) (f x)))
          = radialCutoff N m x *
              (q * Cp x * (|f x| ^ (q - 2) * f x *
                  max (-((k : ℝ) + 1)) (min ((k : ℝ) + 1) (f x))) +
                p * Cq x * (|f x| ^ (p - 2) * f x *
                  max (-((k : ℝ) + 1)) (min ((k : ℝ) + 1) (f x)))) := by ring
        _ = _ := by rw [h1, h2]
    exact ⟨hint_nl.congr hae_eq, heq_nl.trans (integral_congr_ae hae_eq)⟩
  have hvmk_tendsto : Tendsto vmk atTop (𝓝 um) := by
    have hc := (W1p.contDiffSMulL (mu := volume) (Omega := ⊤Ω[N]) (p := 2)
      (radialCutoff N m) (hcd m) hC0 (habs m) (hgradC m)).continuous
    simpa only [W1p.contDiffSMulL_apply, Function.comp_def] using
      (hc.tendsto u).comp (tendsto_clampW1p u)
  obtain ⟨hGm_int, hGm_eq⟩ := integrable_and_integral_eq_of_monotone_tendsto
    ((hcd m).continuous.aestronglyMeasurable.mul hG_meas)
    (fun x ↦ mul_nonneg (hrange m x).1 (hG_nn x))
    (fun k ↦ (htest_k k).1) hFmk_nn hFmk_mono hFmk_tendsto
    ((tendsto_h1Pairing u hvmk_tendsto).congr fun k ↦ (htest_k k).2)
  exact ⟨hGm_int, hGm_eq.symm⟩

private lemma core_integrable_and_asymmetric_nehari {N : ℕ} {α p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp : 0 < p) (hq : 0 < q)
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α p q u) :
    Integrable (fun x : ℝ^[N] ↦
      choquardRieszConv α (fun y ↦ |W1p.value u y| ^ p) x * |W1p.value u x| ^ q) volume ∧
    Integrable (fun x : ℝ^[N] ↦
      choquardRieszConv α (fun y ↦ |W1p.value u y| ^ q) x * |W1p.value u x| ^ p) volume ∧
    choquardH1NormSq u =
      q * choquardNonlocalTerm α p q (W1p.value u) +
        p * choquardNonlocalTerm α q p (W1p.value u) := by
  set f : ℝ^[N] → ℝ := ⇑(W1p.value u)
  have hf_meas : AEStronglyMeasurable f volume := (W1p.memLp_value u).aestronglyMeasurable
  set Cp : ℝ^[N] → ℝ := choquardRieszConv α (fun y ↦ |f y| ^ p)
  set Cq : ℝ^[N] → ℝ := choquardRieszConv α (fun y ↦ |f y| ^ q)
  have hCp_nn : ∀ x : ℝ^[N], 0 ≤ Cp x := fun x ↦
    choquardRieszConv_nonneg hα₀ hαN (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) x
  have hCq_nn : ∀ x : ℝ^[N], 0 ≤ Cq x := fun x ↦
    choquardRieszConv_nonneg hα₀ hαN (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) x
  have hCp_meas := aestronglyMeasurable_choquardRieszConv_rpow α p hf_meas
  have hCq_meas := aestronglyMeasurable_choquardRieszConv_rpow α q hf_meas
  set G : ℝ^[N] → ℝ := fun x ↦ q * Cp x * |f x| ^ q + p * Cq x * |f x| ^ p
  have hG_nn : ∀ x : ℝ^[N], 0 ≤ G x := fun x ↦
    add_nonneg
      (mul_nonneg (mul_nonneg hq.le (hCp_nn x)) (Real.rpow_nonneg (abs_nonneg _) _))
      (mul_nonneg (mul_nonneg hp.le (hCq_nn x)) (Real.rpow_nonneg (abs_nonneg _) _))
  have hG_meas : AEStronglyMeasurable G volume :=
    ((hCp_meas.const_mul q).mul (hf_meas.norm.aemeasurable.pow_const q).aestronglyMeasurable).add
      ((hCq_meas.const_mul p).mul (hf_meas.norm.aemeasurable.pow_const p).aestronglyMeasurable)
  obtain ⟨C, hC1, hcut⟩ := exists_radialCutoff_bounds N
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hcd : ∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (radialCutoff N m) := fun m ↦ (hcut m).1
  have hrange : ∀ (m : ℕ) (x : ℝ^[N]), 0 ≤ radialCutoff N m x ∧ radialCutoff N m x ≤ 1 :=
    fun m ↦ (hcut m).2.1
  have hone : ∀ (m : ℕ), ∀ x ∈ ball (0 : ℝ^[N]) ((m : ℝ) + 1), radialCutoff N m x = 1 :=
    fun m ↦ (hcut m).2.2.1
  have hzero : ∀ (m : ℕ) (x : ℝ^[N]), x ∉ ball 0 (2 * ((m : ℝ) + 1)) → radialCutoff N m x = 0 :=
    fun m ↦ (hcut m).2.2.2.1
  have habs : ∀ m : ℕ, ∀ x ∈ ⊤Ω[N], |radialCutoff N m x| ≤ C :=
    fun m x _ ↦ (hcut m).2.2.2.2.1 x
  have hgrad_unif : ∀ (m : ℕ) (x : ℝ^[N]), ‖∇ (radialCutoff N m) x‖ ≤ C * ((m : ℝ) + 1)⁻¹ :=
    fun m ↦ (hcut m).2.2.2.2.2.1
  have hgradC : ∀ m : ℕ, ∀ x ∈ ⊤Ω[N], ‖∇ (radialCutoff N m) x‖ ≤ C :=
    fun m x _ ↦ (hcut m).2.2.2.2.2.2 x
  let um : ℕ → ChoquardH1 N := fun m ↦
    W1p.contDiffSMul (radialCutoff N m) (hcd m) hC0 (habs m) (hgradC m) u
  have hstep_m := fixed_cutoff_clamp_limit hα₀ hαN hp hq hC0 hcd hrange hzero habs hgradC hu
  have hum_tendsto := tendsto_radialCutoff_smul u hC0 hcd hrange habs hgrad_unif hgradC
  have hlhs_um : Tendsto (fun m : ℕ ↦
      (∫ x, ⟪W1p.gradient u x, W1p.gradient (um m) x⟫_ℝ) +
        (∫ x, W1p.value u x * W1p.value (um m) x))
      atTop (𝓝 (choquardH1NormSq u)) := by
    have hself : (∫ x, ⟪W1p.gradient u x, W1p.gradient u x⟫_ℝ) +
        (∫ x, W1p.value u x * W1p.value u x) = choquardH1NormSq u := by
      rw [choquardH1NormSq_def]
      congr 1
      · exact integral_congr_ae (.of_forall fun x ↦ real_inner_self_eq_norm_sq (W1p.gradient u x))
      · exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [sq_abs, sq])
    simpa only [hself] using tendsto_h1Pairing u hum_tendsto
  obtain ⟨hG_int, hint_G_eq⟩ := integrable_and_integral_eq_of_radialCutoff_tendsto
    hG_meas hG_nn hrange hone (fun m ↦ (hstep_m m).1) (hlhs_um.congr fun m ↦ (hstep_m m).2)
  have hp_int : Integrable (fun x : ℝ^[N] ↦ Cp x * |f x| ^ q) volume := by
    refine (hG_int.const_mul q⁻¹).mono'
      (hCp_meas.mul (hf_meas.norm.aemeasurable.pow_const q).aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    dsimp only [G]
    have hnn1 : 0 ≤ Cp x * |f x| ^ q :=
      mul_nonneg (hCp_nn x) (Real.rpow_nonneg (abs_nonneg _) _)
    have hnn2 : 0 ≤ p * Cq x * |f x| ^ p :=
      mul_nonneg (mul_nonneg hp.le (hCq_nn x)) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn1]
    calc Cp x * |f x| ^ q
        = q⁻¹ * (q * Cp x * |f x| ^ q) := by field_simp [hq.ne']
      _ ≤ q⁻¹ * (q * Cp x * |f x| ^ q + p * Cq x * |f x| ^ p) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnn2) (inv_nonneg.mpr hq.le)
  have hq_int : Integrable (fun x : ℝ^[N] ↦ Cq x * |f x| ^ p) volume := by
    refine (hG_int.const_mul p⁻¹).mono'
      (hCq_meas.mul (hf_meas.norm.aemeasurable.pow_const p).aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    dsimp only [G]
    have hnn1 : 0 ≤ q * Cp x * |f x| ^ q :=
      mul_nonneg (mul_nonneg hq.le (hCp_nn x)) (Real.rpow_nonneg (abs_nonneg _) _)
    have hnn2 : 0 ≤ Cq x * |f x| ^ p :=
      mul_nonneg (hCq_nn x) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn2]
    calc Cq x * |f x| ^ p
        = p⁻¹ * (p * Cq x * |f x| ^ p) := by field_simp [hp.ne']
      _ ≤ p⁻¹ * (q * Cp x * |f x| ^ q + p * Cq x * |f x| ^ p) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hnn1) (inv_nonneg.mpr hp.le)
  have hsplit : (∫ x, G x) =
      q * choquardNonlocalTerm α p q f + p * choquardNonlocalTerm α q p f := by
    have hG_eq : G = fun x ↦ q * (Cp x * |f x| ^ q) + p * (Cq x * |f x| ^ p) :=
      funext fun _ ↦ by dsimp only [G]; ring
    rw [hG_eq, integral_add (hp_int.const_mul q) (hq_int.const_mul p),
      integral_const_mul, integral_const_mul,
      choquardNonlocalTerm_def, choquardNonlocalTerm_def]
  exact ⟨hp_int, hq_int, hint_G_eq.trans hsplit⟩

/-- **Two-point product-measure integrability for Choquard weak solutions.**
For $0 < \alpha < N$, $p > 0$, $q > 0$, and any weak solution `IsChoquardWeakSol α p q u`, the
two-point Riesz kernel integrand $I_\alpha(x - y) |u(y)|^p |u(x)|^q$ is integrable with respect to
`volume.prod volume` on $\mathbb{R}^N \times \mathbb{R}^N$. -/
theorem integrable_prod_of_isChoquardWeakSol {N : ℕ} {α p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp : 0 < p) (hq : 0 < q)
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α p q u) :
    Integrable (fun z : ℝ^[N] × ℝ^[N] ↦
      choquardRieszKernel N α (z.1 - z.2) * |W1p.value u z.2| ^ p * |W1p.value u z.1| ^ q)
      (volume.prod volume) := by
  obtain ⟨hp_int, -, -⟩ := core_integrable_and_asymmetric_nehari hα₀ hαN hp hq hu
  set f : ℝ^[N] → ℝ := ⇑(W1p.value u)
  have hf_meas : AEStronglyMeasurable f volume := (W1p.memLp_value u).aestronglyMeasurable
  have hk_meas : Measurable fun z : ℝ^[N] × ℝ^[N] ↦ choquardRieszKernel N α (z.1 - z.2) :=
    measurable_choquardRieszKernel_sub N α
  have hprod_meas : AEStronglyMeasurable (fun z : ℝ^[N] × ℝ^[N] ↦
      choquardRieszKernel N α (z.1 - z.2) * |f z.2| ^ p * |f z.1| ^ q) (volume.prod volume) :=
    ((hk_meas.aestronglyMeasurable.mul
      ((hf_meas.norm.aemeasurable.pow_const p).aestronglyMeasurable.comp_snd)).mul
      ((hf_meas.norm.aemeasurable.pow_const q).aestronglyMeasurable.comp_fst))
  rw [integrable_prod_iff hprod_meas]
  have hae_conv := (isChoquardWeakSol_iff.mp hu).1
  have hae_slice : ∀ᵐ x : ℝ^[N], Integrable (fun y : ℝ^[N] ↦
      choquardRieszKernel N α (x - y) * |f y| ^ p * |f x| ^ q) volume := by
    filter_upwards [hae_conv] with x hx
    by_cases hfx : f x = 0
    · simp [hfx, Real.zero_rpow hq.ne']
    · exact (hx hfx).1.mul_const (|f x| ^ q)
  refine ⟨hae_slice, ?_⟩
  refine hp_int.congr ?_
  filter_upwards [hae_conv] with x hx
  by_cases hfx : f x = 0
  · simp [hfx, Real.zero_rpow hq.ne']
  · rw [choquardRieszConv_def, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    have hnn : 0 ≤ choquardRieszKernel N α (x - y) * |f y| ^ p * |f x| ^ q :=
      mul_nonneg (mul_nonneg (choquardRieszKernel_nonneg hα₀ hαN _)
        (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]

/-- **Exact whole-space Nehari identity for Choquard weak solutions.**
For $0 < \alpha < N$, $p > 0$, $q > 0$, and any weak solution `IsChoquardWeakSol α p q u`,
$$
  \|u\|_{H^1(\mathbb{R}^N)}^2 = (p + q) \int_{\mathbb{R}^N} (I_\alpha * |u|^p)(x) |u(x)|^q\,dx.
$$ -/
theorem choquardH1NormSq_eq_mul_nonlocal_of_isChoquardWeakSol {N : ℕ} {α p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp : 0 < p) (hq : 0 < q)
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α p q u) :
    choquardH1NormSq u = (p + q) * choquardNonlocalTerm α p q (W1p.value u) := by
  obtain ⟨-, -, hasym⟩ := core_integrable_and_asymmetric_nehari hα₀ hαN hp hq hu
  have hprod := integrable_prod_of_isChoquardWeakSol hα₀ hαN hp hq hu
  rw [hasym, ← choquardNonlocalTerm_symm hprod]
  ring

end NehariIdentity

/-! ### 4. Variational energy formulas on Choquard weak solutions -/

section EnergyFormulas

/-- **Energy formula on Choquard weak solutions in terms of `choquardNonlocalTerm`.**
For $0 < \alpha < N$, $p > 0$, $q > 0$, and any weak solution `IsChoquardWeakSol α p q u`,
`choquardEnergy α p q u = ((p + q) / 2 - 1) * choquardNonlocalTerm α p q (W1p.value u)`. -/
theorem choquardEnergy_eq_mul_nonlocal_of_isChoquardWeakSol {N : ℕ} {α p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp : 0 < p) (hq : 0 < q)
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α p q u) :
    choquardEnergy α p q u =
      ((p + q) / 2 - 1) * choquardNonlocalTerm α p q (W1p.value u) := by
  rw [choquardEnergy_def, choquardH1NormSq_eq_mul_nonlocal_of_isChoquardWeakSol hα₀ hαN hp hq hu]
  ring

/-- **Energy formula on Choquard weak solutions in terms of `choquardH1NormSq`.**
For $0 < \alpha < N$, $p > 0$, $q > 0$, and any weak solution `IsChoquardWeakSol α p q u`,
`choquardEnergy α p q u = (1 / 2 - 1 / (p + q)) * choquardH1NormSq u`. -/
theorem choquardEnergy_eq_mul_h1NormSq_of_isChoquardWeakSol {N : ℕ} {α p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp : 0 < p) (hq : 0 < q)
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α p q u) :
    choquardEnergy α p q u = (1 / 2 - 1 / (p + q)) * choquardH1NormSq u := by
  have hpq : p + q ≠ 0 := (add_pos hp hq).ne'
  rw [choquardEnergy_eq_mul_nonlocal_of_isChoquardWeakSol hα₀ hαN hp hq hu,
    choquardH1NormSq_eq_mul_nonlocal_of_isChoquardWeakSol hα₀ hαN hp hq hu]
  field_simp [hpq]

end EnergyFormulas

end Papers.arxiv_1706_00706
