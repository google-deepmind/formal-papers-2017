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

public import Papers.arxiv_1707_07744.FrequencyEnergy
public import PaperLib.Analysis.PDE.StarShapedRellich

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# `C¹` Weighted Frequency Monotonicity and Gronwall Comparison (Lemma 1(ii))

Smooth-trajectory frequency monotonicity (Lemma 1(ii)) on star-convex and
convex bounded domains `Ω ⊂ ℝⁿ` (`deriv_weightedFrequency_le_half`, `deriv_weightedFrequency_le`,
and integrated forms `mul_weightedFrequency_sub_le*`), together with the endpoint-free Gronwall
comparison lemma `exp_mul_sub_weighted_le_of_deriv_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_1707_07744

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### `C¹` Lemma 1(ii): Frequency Monotonicity and Gronwall Comparison -/

section Lemma1PartII

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

private lemma hasDerivAt_clm_comp {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : A →L[ℝ] B) {uV : ℝ → A} {w' : A} {t : ℝ}
    (h : HasDerivAt uV w' t) : HasDerivAt (fun τ ↦ L (uV τ)) (L w') t :=
  L.hasFDerivAt.comp_hasDerivAt t h

private lemma real_norm_sq_eq (a : ℝ) : ‖a‖ ^ 2 = a ^ 2 :=
  Real.norm_eq_abs a ▸ sq_abs a

private lemma memLp_two_inner_sub_grad (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) (w : TauCeti.W1p0 volume Ω 2) :
    MemLp (fun x ↦ ⟪x - x₀, TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x⟫_ℝ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨R₀, hR₀⟩ := hΩ.subset_closedBall x₀; let R := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  refine MemLp.of_le ((Lp.memLp (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2))).const_smul R)
    ((continuous_id.sub continuous_const).aestronglyMeasurable.inner (Lp.aestronglyMeasurable _))
    (ae_restrict_mem Ω.isOpen.measurableSet |>.mono fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR_pos.le]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((dist_eq_norm x x₀ ▸ mem_closedBall.mp (hR₀ hx)).trans (le_max_left R₀ 1)) (norm_nonneg _))

private lemma inner_grad_w1p0ContDiffSMulL_backwardCaloricAt
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (T lam t : ℝ) (hs : 0 < T - t + lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |backwardCaloricAt n T lam x₀ x t| ≤ M)
    (hgradM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖∇ (fun y ↦ backwardCaloricAt n T lam x₀ y t) x‖ ≤ M)
    (u₁ u₂ : TauCeti.W1p0 volume Ω 2) :
    ⟪TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume Ω 2),
      TauCeti.W1p.gradient (w1p0ContDiffSMulL Ω 2 (fun y ↦ backwardCaloricAt n T lam x₀ y t)
        (contDiff_backwardCaloricAt n T lam x₀ t) hM hψM hgradM u₂ :
        TauCeti.W1p volume Ω 2)⟫_ℝ =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), backwardCaloricAt n T lam x₀ x t *
          ⟪TauCeti.W1p.gradient (u₂ : TauCeti.W1p volume Ω 2) x,
            TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume Ω 2) x⟫_ℝ) -
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (2 * (T - t + lam))⁻¹ *
          backwardCaloricAt n T lam x₀ x t * TauCeti.W1p0.valueL u₂ x *
          ⟪x - x₀, TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume Ω 2) x⟫_ℝ := by
  have hψ : ContDiff ℝ ∞ (fun y ↦ backwardCaloricAt n T lam x₀ y t) :=
    contDiff_backwardCaloricAt n T lam x₀ t
  have hi_a : Integrable (fun x ↦ backwardCaloricAt n T lam x₀ x t *
      ⟪TauCeti.W1p.gradient (u₂ : TauCeti.W1p volume Ω 2) x,
        TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume Ω 2) x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    ((MeasureTheory.L2.integrable_inner
      (TauCeti.W1p.gradient (u₂ : TauCeti.W1p volume Ω 2))
      (TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume Ω 2))).bdd_mul
      hψ.continuous.aestronglyMeasurable (ae_restrict_mem Ω.isOpen.measurableSet |>.mono
        fun x hx ↦ (Real.norm_eq_abs _).symm ▸ hψM x hx))
  have hi_b : Integrable (fun x ↦ (2 * (T - t + lam))⁻¹ * backwardCaloricAt n T lam x₀ x t *
      TauCeti.W1p0.valueL u₂ x * ⟪x - x₀, TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume Ω 2) x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (integrable_mul_mul_bounded ((Lp.memLp (TauCeti.W1p0.valueL u₂)).const_mul
      (2 * (T - t + lam))⁻¹) (memLp_two_inner_sub_grad hΩ x₀ u₁)
      hψ.continuous.aestronglyMeasurable hM hψM).congr (.of_forall fun x ↦ by dsimp only; ring)
  have hae : (fun x ↦ ⟪TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume Ω 2) x,
        TauCeti.W1p.gradient (w1p0ContDiffSMulL Ω 2 (fun y ↦ backwardCaloricAt n T lam x₀ y t)
          hψ hM hψM hgradM u₂ : TauCeti.W1p volume Ω 2) x⟫_ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ backwardCaloricAt n T lam x₀ x t *
          ⟪TauCeti.W1p.gradient (u₂ : TauCeti.W1p volume Ω 2) x,
            TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume Ω 2) x⟫_ℝ -
        (2 * (T - t + lam))⁻¹ * backwardCaloricAt n T lam x₀ x t * TauCeti.W1p0.valueL u₂ x *
          ⟪x - x₀, TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume Ω 2) x⟫_ℝ := by
    filter_upwards [gradient_w1p0ContDiffSMulL_ae Ω 2
      (fun y ↦ backwardCaloricAt n T lam x₀ y t) hψ hM hψM hgradM u₂] with x hg
    have hg0 : ∇ (fun y ↦ backwardCaloricAt n T lam x₀ y t) x =
        (-(1 / (2 * (T - t + lam))) * backwardCaloricAt n T lam x₀ x t) • (x - x₀) :=
      (hasGradientAt_backwardCaloricAt hs x₀ x).gradient
    have hgrad_x : TauCeti.W1p.gradient (w1p0ContDiffSMulL Ω 2
        (fun y ↦ backwardCaloricAt n T lam x₀ y t) hψ hM hψM hgradM u₂ :
        TauCeti.W1p volume Ω 2) x =
        backwardCaloricAt n T lam x₀ x t • TauCeti.W1p.gradient (u₂ : TauCeti.W1p volume Ω 2) x +
          TauCeti.W1p.value (u₂ : TauCeti.W1p volume Ω 2) x •
            ((-(1 / (2 * (T - t + lam))) * backwardCaloricAt n T lam x₀ x t) • (x - x₀)) :=
      hg.trans (congrArg (fun v ↦ backwardCaloricAt n T lam x₀ x t •
        TauCeti.W1p.gradient (u₂ : TauCeti.W1p volume Ω 2) x +
        TauCeti.W1p.value (u₂ : TauCeti.W1p volume Ω 2) x • v) hg0)
    have hc1 : ⟪TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume Ω 2) x,
        TauCeti.W1p.gradient (u₂ : TauCeti.W1p volume Ω 2) x⟫_ℝ =
        ⟪TauCeti.W1p.gradient (u₂ : TauCeti.W1p volume Ω 2) x,
          TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume Ω 2) x⟫_ℝ := real_inner_comm _ _
    have hc2 : ⟪TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume Ω 2) x, x - x₀⟫_ℝ =
        ⟪x - x₀, TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume Ω 2) x⟫_ℝ := real_inner_comm _ _
    rw [hgrad_x, inner_add_right]
    simp only [real_inner_smul_right, TauCeti.W1p0.valueL_apply, hc1, hc2, one_div]
    ring
  exact (MeasureTheory.L2.inner_def _ _).trans
    ((integral_congr_ae hae).trans (integral_sub hi_a hi_b))

private lemma scalar_dirichlet_inner_aux {A B C D E F G H K : ℝ}
    (hp : A + B = C) (h1 : A = D) (h2 : B = E - F) (h3 : C = G) (h4 : E = H)
    (h5 : K = G - D + F) : H = K := by linarith

private lemma weightedDirichlet_comb_eq_aux
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (x₀ : EuclideanSpace ℝ (Fin n))
    (T lam t : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |backwardCaloricAt n T lam x₀ x t| ≤ M)
    (w : TauCeti.W1p0 volume Ω 2)
    (wL w'L ft : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (gw : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hgw : gw = TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)) :
    -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (w'L x - (2 * (T - t + lam))⁻¹ * ⟪x - x₀, gw x⟫_ℝ - ft x / 2) *
            wL x * backwardCaloricAt n T lam x₀ x t) +
        (1 / 2 : ℝ) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ft x * wL x * backwardCaloricAt n T lam x₀ x t =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          backwardCaloricAt n T lam x₀ x t * (ft x * wL x)) -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          backwardCaloricAt n T lam x₀ x t * (w'L x * wL x)) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (2 * (T - t + lam))⁻¹ *
          backwardCaloricAt n T lam x₀ x t * wL x * ⟪x - x₀, gw x⟫_ℝ := by
  have hψm : AEStronglyMeasurable (fun y ↦ backwardCaloricAt n T lam x₀ y t)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (contDiff_backwardCaloricAt n T lam x₀ t).continuous.aestronglyMeasurable
  have hi_fw : Integrable (fun x ↦ backwardCaloricAt n T lam x₀ x t * (ft x * wL x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (integrable_mul_mul_bounded (Lp.memLp ft) (Lp.memLp wL) hψm hM hψM).congr
      (.of_forall fun x ↦ by dsimp only; ring)
  have hi_ww : Integrable (fun x ↦ backwardCaloricAt n T lam x₀ x t * (w'L x * wL x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (integrable_mul_mul_bounded (Lp.memLp w'L) (Lp.memLp wL) hψm hM hψM).congr
      (.of_forall fun x ↦ by dsimp only; ring)
  have hmg : MemLp (fun x ↦ ⟪x - x₀, gw x⟫_ℝ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    simpa only [hgw] using memLp_two_inner_sub_grad hΩ x₀ w
  have hi_rw : Integrable (fun x ↦ (2 * (T - t + lam))⁻¹ * backwardCaloricAt n T lam x₀ x t *
      wL x * ⟪x - x₀, gw x⟫_ℝ) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (integrable_mul_mul_bounded (hmg.const_mul (2 * (T - t + lam))⁻¹) (Lp.memLp wL)
      hψm hM hψM).congr (.of_forall fun x ↦ by dsimp only; ring)
  have hi_fhalf : MemLp (fun x ↦ ft x / 2) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    MemLp.ae_eq (.of_forall fun x ↦ by dsimp; ring) ((Lp.memLp ft).const_mul (1 / 2 : ℝ))
  have hi_comb := integrable_mul_mul_bounded
    (((Lp.memLp w'L).sub (hmg.const_mul (2 * (T - t + lam))⁻¹)).sub hi_fhalf)
    (Lp.memLp wL) hψm hM hψM
  have hi_c' : Integrable (fun x ↦ -((w'L x - (2 * (T - t + lam))⁻¹ *
        ⟪x - x₀, gw x⟫_ℝ - ft x / 2) * wL x * backwardCaloricAt n T lam x₀ x t))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (hi_comb.congr (.of_forall fun x ↦ by simp only [Pi.sub_apply])).neg
  have hi_f' : Integrable (fun x ↦ (1 / 2 : ℝ) * (ft x * wL x * backwardCaloricAt n T lam x₀ x t))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (hi_fw.congr (.of_forall fun x ↦ by dsimp only; ring)).const_mul (1 / 2 : ℝ)
  have h_lhs : -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (w'L x - (2 * (T - t + lam))⁻¹ * ⟪x - x₀, gw x⟫_ℝ - ft x / 2) *
          wL x * backwardCaloricAt n T lam x₀ x t) +
      (1 / 2 : ℝ) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ft x * wL x * backwardCaloricAt n T lam x₀ x t =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (-((w'L x - (2 * (T - t + lam))⁻¹ * ⟪x - x₀, gw x⟫_ℝ - ft x / 2) * wL x *
            backwardCaloricAt n T lam x₀ x t) +
          (1 / 2 : ℝ) * (ft x * wL x * backwardCaloricAt n T lam x₀ x t)) := by
    rw [← integral_neg, ← integral_const_mul, ← integral_add hi_c' hi_f']
  have h_rhs : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          backwardCaloricAt n T lam x₀ x t * (ft x * wL x)) -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          backwardCaloricAt n T lam x₀ x t * (w'L x * wL x)) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (2 * (T - t + lam))⁻¹ *
          backwardCaloricAt n T lam x₀ x t * wL x * ⟪x - x₀, gw x⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ((backwardCaloricAt n T lam x₀ x t * (ft x * wL x) -
            backwardCaloricAt n T lam x₀ x t * (w'L x * wL x)) +
          (2 * (T - t + lam))⁻¹ * backwardCaloricAt n T lam x₀ x t * wL x *
            ⟪x - x₀, gw x⟫_ℝ) := by
    have hi12 : Integrable (fun x ↦ backwardCaloricAt n T lam x₀ x t * (ft x * wL x) -
        backwardCaloricAt n T lam x₀ x t * (w'L x * wL x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      (hi_fw.sub hi_ww).congr (.of_forall fun _ ↦ rfl)
    rw [← integral_sub hi_fw hi_ww, ← integral_add hi12 hi_rw]
  exact h_lhs.trans ((integral_congr_ae (.of_forall fun x ↦ by ring)).trans h_rhs.symm)

private lemma weightedDirichlet_eq_inner_aux
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (T lam t : ℝ) (hs : 0 < T - t + lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) (w w' : TauCeti.W1p0 volume Ω 2)
    (ft : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL w', TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪ft, TauCeti.W1p0.valueL v⟫_ℝ) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
          backwardCaloricAt n T lam x₀ x t =
      -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (TauCeti.W1p0.valueL w' x -
          (2 * (T - t + lam))⁻¹ *
            ⟪x - x₀, TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x⟫_ℝ - ft x / 2) *
          TauCeti.W1p0.valueL w x * backwardCaloricAt n T lam x₀ x t) +
        (1 / 2 : ℝ) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ft x * TauCeti.W1p0.valueL w x * backwardCaloricAt n T lam x₀ x t := by
  have hψ : ContDiff ℝ ∞ (fun y ↦ backwardCaloricAt n T lam x₀ y t) :=
    contDiff_backwardCaloricAt n T lam x₀ t
  have hM_ex := exists_backwardCaloricAt_spatial_bounds hΩ hs x₀
  let M : ℝ := hM_ex.choose
  have hM_all := hM_ex.choose_spec
  have hM : 0 ≤ M := hM_all.1
  have hψM := hM_all.2.1
  have hgradM := hM_all.2.2.1
  have hpde_v := hpde (w1p0ContDiffSMulL Ω 2 (fun y ↦ backwardCaloricAt n T lam x₀ y t)
    hψ hM hψM hgradM w)
  have hv1 := inner_valueL_w1p0ContDiffSMulL hψ hM hψM hgradM (TauCeti.W1p0.valueL w') w
  have hv2 := inner_grad_w1p0ContDiffSMulL_backwardCaloricAt hΩ T lam t hs x₀ hM hψM hgradM w w
  have hv3 := inner_valueL_w1p0ContDiffSMulL hψ hM hψM hgradM ft w
  have hgrad_sq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        backwardCaloricAt n T lam x₀ x t *
          ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x,
            TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x⟫_ℝ) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
          backwardCaloricAt n T lam x₀ x t :=
    integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [real_inner_self_eq_norm_sq, mul_comm])
  have hcomb := weightedDirichlet_comb_eq_aux hΩ x₀ T lam t hM hψM w (TauCeti.W1p0.valueL w)
    (TauCeti.W1p0.valueL w') ft (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)) rfl
  exact scalar_dirichlet_inner_aux hpde_v hv1 hv2 hv3 hgrad_sq hcomb

private lemma scalar_dirichlet_le {dI I_grad I₁ I₂ I₃ I₄ I₅ I₆ I₇ s : ℝ}
    (h1 : dI = 2 * I_grad + I₄) (h2 : I_grad = I₁)
    (h3 : 2 * I₁ - I₂ = -2 * I₅ + (1 / 2 : ℝ) * I₆)
    (h4 : I₂ ≤ I₃) (h5 : I₃ + I₄ = I₇ / s) :
    dI ≤ -2 * I₅ + (1 / 2 : ℝ) * I₆ + I₇ / s := by linarith

private lemma integral_rel_r_add_deriv_backwardCaloricAt
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (x₀ : EuclideanSpace ℝ (Fin n))
    (T lam t : ℝ) (hs : 0 < T - t + lam) {M : ℝ}
    (hψM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |backwardCaloricAt n T lam x₀ x t| ≤ M)
    (uV_t : TauCeti.W1p0 volume Ω 2)
    (gu : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hgu : gu = TauCeti.W1p.gradient (uV_t : TauCeti.W1p volume Ω 2)) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (-((n : ℝ) / (2 * (T - t + lam))) + (T - t + lam)⁻¹ +
            ‖x - x₀‖ ^ 2 / (4 * (T - t + lam) ^ 2)) *
          ‖gu x‖ ^ 2 * backwardCaloricAt n T lam x₀ x t) +
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        deriv (fun σ ↦ backwardCaloricAt n T lam x₀ x σ) t * ‖w1p0GradL Ω uV_t x‖ ^ 2 =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖gu x‖ ^ 2 * backwardCaloricAt n T lam x₀ x t) / (T - t + lam) := by
  let s := T - t + lam
  have hψm : AEStronglyMeasurable (fun y ↦ backwardCaloricAt n T lam x₀ y t)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (contDiff_backwardCaloricAt n T lam x₀ t).continuous.aestronglyMeasurable
  have hR_ex := hΩ.subset_closedBall x₀
  let R₀ := hR_ex.choose; have hR₀ := hR_ex.choose_spec
  let R := max R₀ 1
  let K := (n : ℝ) / (2 * s) + s⁻¹ + R ^ 2 / (4 * s ^ 2)
  have hi_rel_r : Integrable (fun x ↦ (-((n : ℝ) / (2 * s)) + s⁻¹ + ‖x - x₀‖ ^ 2 / (4 * s ^ 2)) *
      ‖gu x‖ ^ 2 * backwardCaloricAt n T lam x₀ x t)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    refine ((integrable_norm_sq_mul_bounded (Lp.memLp gu) hψm hψM).const_mul K).mono'
      ((((continuous_const.add (((continuous_id.sub continuous_const).norm.pow 2).div_const
        (4 * s ^ 2))).aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable gu).norm.pow 2)).mul hψm)
      (ae_restrict_mem Ω.isOpen.measurableSet |>.mono fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖gu x‖),
      abs_of_pos (backwardCaloricAt_pos hs x₀ x)]
    have hr : ‖x - x₀‖ ≤ R :=
      (dist_eq_norm x x₀ ▸ mem_closedBall.mp (hR₀ hx)).trans (le_max_left R₀ 1)
    have hK : |-((n : ℝ) / (2 * s)) + s⁻¹ + ‖x - x₀‖ ^ 2 / (4 * s ^ 2)| ≤ K := by
      calc |-((n : ℝ) / (2 * s)) + s⁻¹ + ‖x - x₀‖ ^ 2 / (4 * s ^ 2)|
          ≤ |-((n : ℝ) / (2 * s)) + s⁻¹| + |‖x - x₀‖ ^ 2 / (4 * s ^ 2)| := abs_add_le _ _
        _ ≤ (|-((n : ℝ) / (2 * s))| + |s⁻¹|) + ‖x - x₀‖ ^ 2 / (4 * s ^ 2) :=
            add_le_add (abs_add_le _ _) (le_of_eq (abs_of_nonneg (by positivity)))
        _ = (n : ℝ) / (2 * s) + s⁻¹ + ‖x - x₀‖ ^ 2 / (4 * s ^ 2) := by
            rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        _ ≤ K := by dsimp [K]; gcongr
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (sq_nonneg _)) (backwardCaloricAt_pos hs x₀ x).le
  have htay := exists_uniform_taylor_backwardCaloricAt hΩ (a := t) (b := t) hs x₀
  have hdG_bd := htay.choose_spec.2.2.1
  have hi_w' : Integrable (fun x ↦ deriv (fun σ ↦ backwardCaloricAt n T lam x₀ x σ) t *
        ‖w1p0GradL Ω uV_t x‖ ^ 2) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (integrable_norm_sq_mul_bounded (Lp.memLp (w1p0GradL Ω uV_t))
      (aesm_deriv_backwardCaloricAt hs x₀) (fun x hx ↦ hdG_bd t ⟨le_rfl, le_rfl⟩ x hx)).congr
      (.of_forall fun x ↦ by dsimp only; ring)
  rw [← integral_add hi_rel_r hi_w', div_eq_mul_inv _ s, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [(hasDerivAt_backwardCaloricAt hs x₀ x).deriv, w1p0GradL_apply, hgu]
  rw [show s = T - t + lam from rfl]
  ring

private lemma integral_diff_rel_l_eq_aux
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (x₀ : EuclideanSpace ℝ (Fin n))
    (T lam t : ℝ) (hs : 0 < T - t + lam) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |backwardCaloricAt n T lam x₀ x t| ≤ M)
    (uV_t : TauCeti.W1p0 volume Ω 2)
    (w'L ft : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (gu : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hgu : gu = TauCeti.W1p.gradient (uV_t : TauCeti.W1p volume Ω 2)) :
    2 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        backwardCaloricAt n T lam x₀ x t *
          (ft x * w'L x - w'L x * w'L x + (2 * (T - t + lam))⁻¹ * w'L x * ⟪x - x₀, gu x⟫_ℝ)) -
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (ft x - w'L x + (2 * (T - t + lam))⁻¹ *
        ⟪x - x₀, gu x⟫_ℝ) * ((T - t + lam)⁻¹ * ⟪x - x₀, gu x⟫_ℝ) *
        backwardCaloricAt n T lam x₀ x t =
      -2 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (w'L x - (2 * (T - t + lam))⁻¹ * ⟪x - x₀, gu x⟫_ℝ - ft x / 2) ^ 2 *
          backwardCaloricAt n T lam x₀ x t) +
        (1 / 2 : ℝ) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (ft x) ^ 2 * backwardCaloricAt n T lam x₀ x t := by
  have hψm : AEStronglyMeasurable (fun y ↦ backwardCaloricAt n T lam x₀ y t)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (contDiff_backwardCaloricAt n T lam x₀ t).continuous.aestronglyMeasurable
  have hi1 : Integrable (fun x ↦ backwardCaloricAt n T lam x₀ x t * (ft x * w'L x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (integrable_mul_mul_bounded (Lp.memLp ft) (Lp.memLp w'L) hψm hM hψM).congr
      (.of_forall fun x ↦ by dsimp only; ring)
  have hi2 : Integrable (fun x ↦ backwardCaloricAt n T lam x₀ x t * (w'L x * w'L x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (integrable_mul_mul_bounded (Lp.memLp w'L) (Lp.memLp w'L) hψm hM hψM).congr
      (.of_forall fun x ↦ by dsimp only; ring)
  have hmg : MemLp (fun x ↦ ⟪x - x₀, gu x⟫_ℝ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    simpa only [hgu] using memLp_two_inner_sub_grad hΩ x₀ uV_t
  have hi3 : Integrable (fun x ↦ (2 * (T - t + lam))⁻¹ * backwardCaloricAt n T lam x₀ x t *
      w'L x * ⟪x - x₀, gu x⟫_ℝ) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (integrable_mul_mul_bounded ((Lp.memLp w'L).const_mul (2 * (T - t + lam))⁻¹)
      hmg hψm hM hψM).congr (.of_forall fun x ↦ by dsimp only; ring)
  have hi_I1 : Integrable (fun x ↦ backwardCaloricAt n T lam x₀ x t *
      (ft x * w'L x - w'L x * w'L x + (2 * (T - t + lam))⁻¹ * w'L x * ⟪x - x₀, gu x⟫_ℝ))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    ((hi1.sub hi2).add hi3).congr (.of_forall fun x ↦ by
      simp only [Pi.sub_apply, Pi.add_apply]; ring)
  have hi_rel_l := integrable_mul_mul_bounded
    (((Lp.memLp ft).sub (Lp.memLp w'L)).add (hmg.const_mul (2 * (T - t + lam))⁻¹))
    (hmg.const_mul (T - t + lam)⁻¹) hψm hM hψM
  have hi_fhalf : MemLp (fun x ↦ ft x / 2) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    MemLp.ae_eq (.of_forall fun x ↦ by dsimp; ring) ((Lp.memLp ft).const_mul (1 / 2 : ℝ))
  have hi_A_sq := integrable_norm_sq_mul_bounded
    (((Lp.memLp w'L).sub (hmg.const_mul (2 * (T - t + lam))⁻¹)).sub hi_fhalf) hψm hψM
  have hi_f_sq := integrable_norm_sq_mul_bounded (Lp.memLp ft) hψm hψM
  have hi_A' : Integrable (fun x ↦ (w'L x - (2 * (T - t + lam))⁻¹ *
        ⟪x - x₀, gu x⟫_ℝ - ft x / 2) ^ 2 * backwardCaloricAt n T lam x₀ x t)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    hi_A_sq.congr (.of_forall fun x ↦ by simp only [Pi.sub_apply, real_norm_sq_eq])
  have hi_f' : Integrable (fun x ↦ (ft x) ^ 2 * backwardCaloricAt n T lam x₀ x t)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    hi_f_sq.congr (.of_forall fun x ↦ by dsimp only; rw [real_norm_sq_eq])
  have hi_rel_l' : Integrable (fun x ↦ (ft x - w'L x + (2 * (T - t + lam))⁻¹ * ⟪x - x₀, gu x⟫_ℝ) *
        ((T - t + lam)⁻¹ * ⟪x - x₀, gu x⟫_ℝ) * backwardCaloricAt n T lam x₀ x t)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    hi_rel_l.congr (.of_forall fun x ↦ by simp only [Pi.add_apply, Pi.sub_apply])
  rw [← integral_const_mul, ← integral_sub (hi_I1.const_mul 2) hi_rel_l', ← integral_const_mul,
    ← integral_const_mul, ← integral_add (hi_A'.const_mul (-2)) (hi_f'.const_mul (1 / 2))]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; field_simp [hs.ne']; ring

private lemma scalar_grad_inner_aux {A B C D E F G K : ℝ}
    (hp : A + B = C) (h1 : A = D) (h2 : B = E - F) (h3 : C = G)
    (h4 : K = G - D + F) : E = K := by linarith

private lemma weightedDirichlet_grad_split_aux
    (x₀ : EuclideanSpace ℝ (Fin n)) (T lam t : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |backwardCaloricAt n T lam x₀ x t| ≤ M)
    (w'L ft : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (gu : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hmg : MemLp (fun x ↦ ⟪x - x₀, gu x⟫_ℝ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        backwardCaloricAt n T lam x₀ x t * (ft x * w'L x - w'L x * w'L x +
          (2 * (T - t + lam))⁻¹ * w'L x * ⟪x - x₀, gu x⟫_ℝ)) =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          backwardCaloricAt n T lam x₀ x t * (ft x * w'L x)) -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          backwardCaloricAt n T lam x₀ x t * (w'L x * w'L x)) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (2 * (T - t + lam))⁻¹ *
          backwardCaloricAt n T lam x₀ x t * w'L x * ⟪x - x₀, gu x⟫_ℝ := by
  have hψm : AEStronglyMeasurable (fun y ↦ backwardCaloricAt n T lam x₀ y t)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (contDiff_backwardCaloricAt n T lam x₀ t).continuous.aestronglyMeasurable
  have hi1 : Integrable (fun x ↦ backwardCaloricAt n T lam x₀ x t * (ft x * w'L x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (integrable_mul_mul_bounded (Lp.memLp ft) (Lp.memLp w'L) hψm hM hψM).congr
      (.of_forall fun x ↦ by dsimp only; ring)
  have hi2 : Integrable (fun x ↦ backwardCaloricAt n T lam x₀ x t * (w'L x * w'L x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (integrable_mul_mul_bounded (Lp.memLp w'L) (Lp.memLp w'L) hψm hM hψM).congr
      (.of_forall fun x ↦ by dsimp only; ring)
  have hi3 : Integrable (fun x ↦ (2 * (T - t + lam))⁻¹ * backwardCaloricAt n T lam x₀ x t *
      w'L x * ⟪x - x₀, gu x⟫_ℝ) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (integrable_mul_mul_bounded ((Lp.memLp w'L).const_mul (2 * (T - t + lam))⁻¹)
      hmg hψm hM hψM).congr (.of_forall fun x ↦ by dsimp; ring)
  have hi12 : Integrable (fun x ↦ backwardCaloricAt n T lam x₀ x t * (ft x * w'L x) -
      backwardCaloricAt n T lam x₀ x t * (w'L x * w'L x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (hi1.sub hi2).congr (.of_forall fun _ ↦ rfl)
  rw [← integral_sub hi1 hi2, ← integral_add hi12 hi3]
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

private lemma weightedDirichlet_grad_inner_eq_aux
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (x₀ : EuclideanSpace ℝ (Fin n))
    (T lam t : ℝ) (hs : 0 < T - t + lam) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |backwardCaloricAt n T lam x₀ x t| ≤ M)
    (hgradM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖∇ (fun y ↦ backwardCaloricAt n T lam x₀ y t) x‖ ≤ M)
    (uV_t w' : TauCeti.W1p0 volume Ω 2)
    (ft : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL w', TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV_t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪ft, TauCeti.W1p0.valueL v⟫_ℝ) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        backwardCaloricAt n T lam x₀ x t * ⟪w1p0GradL Ω w' x, w1p0GradL Ω uV_t x⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), backwardCaloricAt n T lam x₀ x t *
        (ft x * TauCeti.W1p0.valueL w' x -
          TauCeti.W1p0.valueL w' x * TauCeti.W1p0.valueL w' x +
          (2 * (T - t + lam))⁻¹ * TauCeti.W1p0.valueL w' x *
            ⟪x - x₀, TauCeti.W1p.gradient (uV_t : TauCeti.W1p volume Ω 2) x⟫_ℝ) := by
  have hψ : ContDiff ℝ ∞ (fun y ↦ backwardCaloricAt n T lam x₀ y t) :=
    contDiff_backwardCaloricAt n T lam x₀ t
  have hpde_v := hpde (w1p0ContDiffSMulL Ω 2 (fun y ↦ backwardCaloricAt n T lam x₀ y t)
    hψ hM hψM hgradM w')
  have hv1 := inner_valueL_w1p0ContDiffSMulL hψ hM hψM hgradM (TauCeti.W1p0.valueL w') w'
  have hv2 :=
    inner_grad_w1p0ContDiffSMulL_backwardCaloricAt hΩ T lam t hs x₀ hM hψM hgradM uV_t w'
  have hv3 := inner_valueL_w1p0ContDiffSMulL hψ hM hψM hgradM ft w'
  have hgrad_inner : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      backwardCaloricAt n T lam x₀ x t * ⟪w1p0GradL Ω w' x, w1p0GradL Ω uV_t x⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), backwardCaloricAt n T lam x₀ x t *
        ⟪TauCeti.W1p.gradient (w' : TauCeti.W1p volume Ω 2) x,
          TauCeti.W1p.gradient (uV_t : TauCeti.W1p volume Ω 2) x⟫_ℝ :=
    integral_congr_ae (.of_forall fun x ↦ by simp only [w1p0GradL_apply])
  have hsplit := weightedDirichlet_grad_split_aux x₀ T lam t hM hψM (TauCeti.W1p0.valueL w') ft
    (TauCeti.W1p.gradient (uV_t : TauCeti.W1p volume Ω 2)) (memLp_two_inner_sub_grad hΩ x₀ uV_t)
  exact hgrad_inner.trans (scalar_grad_inner_aux hpde_v hv1 hv2 hv3 hsplit)

private lemma weightedDirichlet_rellich_bound_aux
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (x₀ : EuclideanSpace ℝ (Fin n))
    (hstar : StarConvex ℝ x₀ (Ω : Set (EuclideanSpace ℝ (Fin n)))) (T lam t : ℝ)
    (hs : 0 < T - t + lam) (uV_t w' : TauCeti.W1p0 volume Ω 2)
    (w'L ft : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (gu : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hw'L : w'L = TauCeti.W1p0.valueL w')
    (hgu : gu = TauCeti.W1p.gradient (uV_t : TauCeti.W1p volume Ω 2))
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL w', TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV_t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪ft, TauCeti.W1p0.valueL v⟫_ℝ) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (ft x - w'L x + (2 * (T - t + lam))⁻¹ *
        ⟪x - x₀, gu x⟫_ℝ) * ((T - t + lam)⁻¹ * ⟪x - x₀, gu x⟫_ℝ) *
        backwardCaloricAt n T lam x₀ x t ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (-((n : ℝ) / (2 * (T - t + lam))) + (T - t + lam)⁻¹ +
            ‖x - x₀‖ ^ 2 / (4 * (T - t + lam) ^ 2)) *
          ‖gu x‖ ^ 2 * backwardCaloricAt n T lam x₀ x t := by
  have hrel := mul_le_mul_of_nonneg_left (gaussian_rellich_le_of_starConvex hΩ hstar hs
    (u := uV_t) (g := ft - w'L) fun v ↦ by
      rw [inner_sub_left, hw'L]; linarith [hpde v])
    (div_pos (Real.rpow_pos_of_pos hs (-(n : ℝ) / 2)) hs).le
  have hrel_l : ((T - t + lam) ^ (-(n : ℝ) / 2) / (T - t + lam)) *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ((ft - w'L) x + (2 * (T - t + lam))⁻¹ *
            ⟪x - x₀, TauCeti.W1p.gradient (uV_t : TauCeti.W1p volume Ω 2) x⟫_ℝ) *
          ⟪x - x₀, TauCeti.W1p.gradient (uV_t : TauCeti.W1p volume Ω 2) x⟫_ℝ *
          Real.exp (-‖x - x₀‖ ^ 2 / (4 * (T - t + lam))) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (ft x - w'L x + (2 * (T - t + lam))⁻¹ *
        ⟪x - x₀, gu x⟫_ℝ) * ((T - t + lam)⁻¹ * ⟪x - x₀, gu x⟫_ℝ) *
        backwardCaloricAt n T lam x₀ x t := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ft w'L] with x hx
    rw [hx, Pi.sub_apply, hgu, backwardCaloricAt_apply]; ring
  have hrel_r : ((T - t + lam) ^ (-(n : ℝ) / 2) / (T - t + lam)) *
        (-(1 / 2 : ℝ) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) - 2 -
              ‖x - x₀‖ ^ 2 / (2 * (T - t + lam))) *
            ‖TauCeti.W1p.gradient (uV_t : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
            Real.exp (-‖x - x₀‖ ^ 2 / (4 * (T - t + lam)))) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (-((n : ℝ) / (2 * (T - t + lam))) + (T - t + lam)⁻¹ +
            ‖x - x₀‖ ^ 2 / (4 * (T - t + lam) ^ 2)) *
          ‖gu x‖ ^ 2 * backwardCaloricAt n T lam x₀ x t := by
    rw [mul_left_comm, ← integral_const_mul, ← integral_const_mul, finrank_euclideanSpace_fin]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [hgu, backwardCaloricAt_apply]; field_simp [hs.ne']; ring
  rwa [hrel_l, hrel_r] at hrel

private lemma hasDerivAt_weightedDirichlet_le_aux
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (x₀ : EuclideanSpace ℝ (Fin n))
    (hstar : StarConvex ℝ x₀ (Ω : Set (EuclideanSpace ℝ (Fin n)))) (T lam t : ℝ)
    (hs : 0 < T - t + lam) {uV : ℝ → TauCeti.W1p0 volume Ω 2} {w' : TauCeti.W1p0 volume Ω 2}
    {ft : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hderiv : HasDerivAt uV w' t)
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL w', TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪ft, TauCeti.W1p0.valueL v⟫_ℝ) :
    ∃ dI : ℝ,
      HasDerivAt (fun τ ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖TauCeti.W1p.gradient (uV τ : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
          backwardCaloricAt n T lam x₀ x τ) dI t ∧
      dI ≤ -2 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (TauCeti.W1p0.valueL w' x - (2 * (T - t + lam))⁻¹ *
            ⟪x - x₀, TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2) x⟫_ℝ - ft x / 2) ^ 2 *
          backwardCaloricAt n T lam x₀ x t) +
        (1 / 2 : ℝ) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (ft x) ^ 2 * backwardCaloricAt n T lam x₀ x t) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
            backwardCaloricAt n T lam x₀ x t) / (T - t + lam) := by
  have hraw := (hasDerivAt_integral_backwardCaloric hΩ T lam t hs x₀
    (hasDerivAt_clm_comp (w1p0GradL Ω) hderiv)).congr_of_eventuallyEq (.of_forall fun τ ↦
      integral_congr_ae (.of_forall fun x ↦
        (congrArg (fun g : Lp (EuclideanSpace ℝ (Fin n)) 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ↦
          ‖g x‖ ^ 2 * backwardCaloricAt n T lam x₀ x τ)
          (w1p0GradL_apply (uV τ)).symm).trans (mul_comm _ _)))
  refine ⟨_, hraw, ?_⟩
  have hM_ex := exists_backwardCaloricAt_spatial_bounds hΩ hs x₀
  have hI_grad := weightedDirichlet_grad_inner_eq_aux hΩ x₀ T lam t hs
    hM_ex.choose_spec.1 hM_ex.choose_spec.2.1 hM_ex.choose_spec.2.2.1 (uV t) w' ft hpde
  have hrel := weightedDirichlet_rellich_bound_aux hΩ x₀ hstar T lam t hs
    (uV t) w' (TauCeti.W1p0.valueL w') ft
    (TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2)) rfl rfl hpde
  have hid_A := integral_diff_rel_l_eq_aux hΩ x₀ T lam t hs hM_ex.choose_spec.1
    hM_ex.choose_spec.2.1 (uV t) (TauCeti.W1p0.valueL w') ft
    (TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2)) rfl
  have hid_grad := integral_rel_r_add_deriv_backwardCaloricAt hΩ x₀ T lam t hs
    hM_ex.choose_spec.2.1 (uV t)
    (TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2)) rfl
  exact scalar_dirichlet_le rfl hI_grad hid_A hrel hid_grad

/-- **`HasDerivWithinAt` bound on `I_λ` on `(0, T]`** including `t = T`, for star-convex `Ω`. -/
theorem hasDerivWithinAt_weightedDirichlet_le
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hstar : StarConvex ℝ x₀ (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam : ℝ} (hlam : 0 < lam)
    {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hval : ∀ τ ∈ Ioc 0 T, TauCeti.W1p0.valueL (uV τ) = u τ) {t : ℝ} (ht : t ∈ Ioc 0 T)
    (hderiv : HasDerivWithinAt uV (uV' t) (Ioc 0 T) t)
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' t), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪f t, TauCeti.W1p0.valueL v⟫_ℝ) :
    ∃ dI : ℝ, HasDerivWithinAt (weightedDirichlet Ω T lam x₀ u) dI (Ioc 0 T) t ∧
      dI ≤ -2 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (TauCeti.W1p0.valueL (uV' t) x - (2 * (T - t + lam))⁻¹ *
            ⟪x - x₀, TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2) x⟫_ℝ - f t x / 2) ^ 2 *
          backwardCaloricAt n T lam x₀ x t) +
        (1 / 2 : ℝ) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (f t x) ^ 2 * backwardCaloricAt n T lam x₀ x t) +
        weightedDirichlet Ω T lam x₀ u t / (T - t + lam) := by
  obtain ⟨uVtilde, heq, htilde⟩ := hasDerivAt_extension_of_hasDerivWithinAt_Ioc ht hderiv
  have htu : uVtilde t = uV t := heq t ht
  have hgrad : TauCeti.W1p.gradient (uVtilde t : TauCeti.W1p volume Ω 2) =
      TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2) :=
    congrArg (fun z : TauCeti.W1p0 volume Ω 2 ↦
      TauCeti.W1p.gradient (z : TauCeti.W1p volume Ω 2)) htu
  obtain ⟨dI, hdI, hle⟩ := hasDerivAt_weightedDirichlet_le_aux hΩ x₀ hstar T lam t
    (by linarith [ht.2]) (ft := f t) htilde fun v ↦
      (congrArg (fun g : Lp (EuclideanSpace ℝ (Fin n)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ↦
        ⟪TauCeti.W1p0.valueL (uV' t), TauCeti.W1p0.valueL v⟫_ℝ +
          ⟪g, TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ) hgrad).trans (hpde v)
  have hle' : dI ≤ -2 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (TauCeti.W1p0.valueL (uV' t) x - (2 * (T - t + lam))⁻¹ *
          ⟪x - x₀, TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2) x⟫_ℝ - f t x / 2) ^ 2 *
        backwardCaloricAt n T lam x₀ x t) +
      (1 / 2 : ℝ) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (f t x) ^ 2 * backwardCaloricAt n T lam x₀ x t) +
      weightedDirichlet Ω T lam x₀ u t / (T - t + lam) := by
    have hA : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (TauCeti.W1p0.valueL (uV' t) x - (2 * (T - t + lam))⁻¹ *
            ⟪x - x₀, TauCeti.W1p.gradient (uVtilde t : TauCeti.W1p volume Ω 2) x⟫_ℝ -
            f t x / 2) ^ 2 * backwardCaloricAt n T lam x₀ x t) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (TauCeti.W1p0.valueL (uV' t) x - (2 * (T - t + lam))⁻¹ *
            ⟪x - x₀, TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2) x⟫_ℝ -
            f t x / 2) ^ 2 * backwardCaloricAt n T lam x₀ x t :=
      congrArg (fun g : Lp (EuclideanSpace ℝ (Fin n)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ↦
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (TauCeti.W1p0.valueL (uV' t) x - (2 * (T - t + lam))⁻¹ * ⟪x - x₀, g x⟫_ℝ -
            f t x / 2) ^ 2 * backwardCaloricAt n T lam x₀ x t) hgrad
    have hD : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖TauCeti.W1p.gradient (uVtilde t : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
            backwardCaloricAt n T lam x₀ x t) / (T - t + lam) =
        weightedDirichlet Ω T lam x₀ u t / (T - t + lam) :=
      congrArg (· / (T - t + lam))
        ((congrArg (fun g : Lp (EuclideanSpace ℝ (Fin n)) 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ↦
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖g x‖ ^ 2 * backwardCaloricAt n T lam x₀ x t) hgrad).trans
          (weightedDirichlet_eq_integral_of_valueL_eq (T := T) (lam := lam) x₀ (hval t ht)).symm)
    linarith [hle, hA, hD]
  refine ⟨dI, hdI.hasDerivWithinAt.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun τ hτ ↦ ?_) ?_, hle'⟩
  · have hτg : TauCeti.W1p.gradient (uVtilde τ : TauCeti.W1p volume Ω 2) =
        TauCeti.W1p.gradient (uV τ : TauCeti.W1p volume Ω 2) :=
      congrArg (fun z : TauCeti.W1p0 volume Ω 2 ↦
        TauCeti.W1p.gradient (z : TauCeti.W1p volume Ω 2)) (heq τ hτ)
    exact ((congrArg (fun g : Lp (EuclideanSpace ℝ (Fin n)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ↦
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖g x‖ ^ 2 * backwardCaloricAt n T lam x₀ x τ) hτg).trans
      (weightedDirichlet_eq_integral_of_valueL_eq (T := T) (lam := lam) x₀ (hval τ hτ)).symm).symm
  · exact ((congrArg (fun g : Lp (EuclideanSpace ℝ (Fin n)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ↦
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖g x‖ ^ 2 * backwardCaloricAt n T lam x₀ x t) hgrad).trans
      (weightedDirichlet_eq_integral_of_valueL_eq (T := T) (lam := lam) x₀ (hval t ht)).symm).symm

/-- **Lemma 1(ii), `HasDerivAt` bound on `I_λ` on `(0, T)`** for star-convex `Ω`. -/
theorem hasDerivAt_weightedDirichlet_le
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hstar : StarConvex ℝ x₀ (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam : ℝ} (hlam : 0 < lam)
    {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hval : ∀ τ ∈ Ioc 0 T, TauCeti.W1p0.valueL (uV τ) = u τ) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hderiv : HasDerivAt uV (uV' t) t)
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' t), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪f t, TauCeti.W1p0.valueL v⟫_ℝ) :
    ∃ dI : ℝ, HasDerivAt (weightedDirichlet Ω T lam x₀ u) dI t ∧
      dI ≤ -2 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (TauCeti.W1p0.valueL (uV' t) x - (2 * (T - t + lam))⁻¹ *
            ⟪x - x₀, TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2) x⟫_ℝ - f t x / 2) ^ 2 *
          backwardCaloricAt n T lam x₀ x t) +
        (1 / 2 : ℝ) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (f t x) ^ 2 * backwardCaloricAt n T lam x₀ x t) +
        weightedDirichlet Ω T lam x₀ u t / (T - t + lam) := by
  obtain ⟨dI, hdI, hle⟩ := hasDerivWithinAt_weightedDirichlet_le hΩ hstar hlam hval
    (Ioo_subset_Ioc_self ht) hderiv.hasFDerivAt.hasFDerivWithinAt hpde
  exact ⟨dI, hdI.hasDerivAt (Filter.mem_of_superset
    ((isOpen_Ioo (a := (0 : ℝ)) (b := T)).mem_nhds ht) Ioo_subset_Ioc_self), hle⟩

private lemma scalar_frequency_deriv_le {H I dH dI X Y Z F s : ℝ}
    (hH : 0 < H) (hI : I = -X + (1 / 2 : ℝ) * Y) (hdH : dH = 2 * X + Y)
    (hcs : X ^ 2 ≤ Z * H) (hdI : dI ≤ -2 * Z + (1 / 2 : ℝ) * F + I / s) :
    (dI * H - I * dH) / H ^ 2 ≤ (I / H) / s + F / (2 * H) := by
  have h1 : dI * H ≤ -2 * Z * H + (1 / 2 : ℝ) * F * H + I * H / s := by
    calc dI * H ≤ (-2 * Z + (1 / 2 : ℝ) * F + I / s) * H := mul_le_mul_of_nonneg_right hdI hH.le
      _ = _ := by ring
  have h2 : I * dH = -2 * X ^ 2 + (1 / 2 : ℝ) * Y ^ 2 := by rw [hI, hdH]; ring
  have hnum : dI * H - I * dH ≤ I * H / s + (1 / 2 : ℝ) * F * H := by nlinarith [sq_nonneg Y]
  refine (div_le_div_of_nonneg_right hnum (sq_nonneg H)).trans_eq ?_
  field_simp [hH.ne']

private lemma weightedFrequency_deriv_le_core
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (x₀ : EuclideanSpace ℝ (Fin n))
    (T lam t : ℝ) (hs : 0 < T - t + lam) (w w' : TauCeti.W1p0 volume Ω 2)
    (ut ft : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hut : ut ≠ 0) (hwval : TauCeti.W1p0.valueL w = ut)
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL w', TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪ft, TauCeti.W1p0.valueL v⟫_ℝ)
    {dI : ℝ}
    (hdI_le : dI ≤ -2 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (TauCeti.W1p0.valueL w' x - (2 * (T - t + lam))⁻¹ *
          ⟪x - x₀, TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x⟫_ℝ - ft x / 2) ^ 2 *
        backwardCaloricAt n T lam x₀ x t) +
      (1 / 2 : ℝ) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (ft x) ^ 2 * backwardCaloricAt n T lam x₀ x t) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
          backwardCaloricAt n T lam x₀ x t) / (T - t + lam)) :
    (dI * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (ut x) ^ 2 * backwardCaloricAt n T lam x₀ x t) -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
            backwardCaloricAt n T lam x₀ x t) *
          (2 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (ut x) * (ft x) * backwardCaloricAt n T lam x₀ x t) -
            2 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
              ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
                backwardCaloricAt n T lam x₀ x t)) /
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (ut x) ^ 2 * backwardCaloricAt n T lam x₀ x t) ^ 2 ≤
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
            backwardCaloricAt n T lam x₀ x t) /
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (ut x) ^ 2 * backwardCaloricAt n T lam x₀ x t) / (T - t + lam) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (ft x) ^ 2 * backwardCaloricAt n T lam x₀ x t) /
          (2 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (ut x) ^ 2 * backwardCaloricAt n T lam x₀ x t) := by
  let A_pt : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ TauCeti.W1p0.valueL w' x -
    (2 * (T - t + lam))⁻¹ * ⟪x - x₀, TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x⟫_ℝ -
    ft x / 2
  have hH_pos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (ut x) ^ 2 * backwardCaloricAt n T lam x₀ x t := by
    simpa only [weightedEnergy_def] using
      weightedEnergy_pos_of_ne_zero Ω hs x₀ (u := fun _ ↦ ut) (t := t) hut
  have hI_eq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
          backwardCaloricAt n T lam x₀ x t =
      -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          A_pt x * ut x * backwardCaloricAt n T lam x₀ x t) +
        (1 / 2 : ℝ) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ft x * ut x * backwardCaloricAt n T lam x₀ x t := by
    have h := weightedDirichlet_eq_inner_aux hΩ T lam t hs x₀ w w' ft hpde
    rwa [hwval] at h
  have hcomm : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ut x * ft x * backwardCaloricAt n T lam x₀ x t) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ft x * ut x * backwardCaloricAt n T lam x₀ x t :=
    integral_congr_ae (.of_forall fun x ↦ by ring)
  have hdH_eq : 2 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (ut x) * (ft x) * backwardCaloricAt n T lam x₀ x t) -
        2 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
            backwardCaloricAt n T lam x₀ x t =
      2 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          A_pt x * ut x * backwardCaloricAt n T lam x₀ x t) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ft x * ut x * backwardCaloricAt n T lam x₀ x t := by
    rw [hcomm, hI_eq]; ring
  obtain ⟨M, hM, hψM, _, _⟩ := exists_backwardCaloricAt_spatial_bounds hΩ hs x₀
  have hcs : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        A_pt x * ut x * backwardCaloricAt n T lam x₀ x t) ^ 2 ≤
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (A_pt x) ^ 2 * backwardCaloricAt n T lam x₀ x t) *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (ut x) ^ 2 * backwardCaloricAt n T lam x₀ x t := by
    have hsq_m : AEStronglyMeasurable (fun x ↦ Real.sqrt (backwardCaloricAt n T lam x₀ x t))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      (contDiff_backwardCaloricAt n T lam x₀ t).continuous.sqrt.aestronglyMeasurable
    have hsq_M : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |Real.sqrt (backwardCaloricAt n T lam x₀ x t)| ≤ Real.sqrt M := fun x hx ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((abs_of_pos (backwardCaloricAt_pos hs x₀ x)).symm ▸ hψM x hx)
    have hf_half : MemLp (fun x ↦ ft x / 2) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      MemLp.ae_eq (.of_forall fun x ↦ by dsimp; ring) ((Lp.memLp ft).const_mul (1 / 2 : ℝ))
    have hmA0 : MemLp A_pt 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      ((Lp.memLp (TauCeti.W1p0.valueL w')).sub
        ((memLp_two_inner_sub_grad hΩ x₀ w).const_mul (2 * (T - t + lam))⁻¹)).sub hf_half
    have hcs_raw := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (memLp_mul_bounded hmA0 hsq_m (Real.sqrt_nonneg M) hsq_M)
      (memLp_mul_bounded (Lp.memLp ut) hsq_m (Real.sqrt_nonneg M) hsq_M)
    have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (A_pt x * Real.sqrt (backwardCaloricAt n T lam x₀ x t)) *
            (ut x * Real.sqrt (backwardCaloricAt n T lam x₀ x t)) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          A_pt x * ut x * backwardCaloricAt n T lam x₀ x t :=
      integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [show (A_pt x * Real.sqrt (backwardCaloricAt n T lam x₀ x t)) *
            (ut x * Real.sqrt (backwardCaloricAt n T lam x₀ x t)) = A_pt x * ut x *
            (Real.sqrt (backwardCaloricAt n T lam x₀ x t) *
              Real.sqrt (backwardCaloricAt n T lam x₀ x t)) by ring,
          Real.mul_self_sqrt (backwardCaloricAt_pos hs x₀ x).le])
    have h2 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (A_pt x * Real.sqrt (backwardCaloricAt n T lam x₀ x t)) ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (A_pt x) ^ 2 * backwardCaloricAt n T lam x₀ x t :=
      integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [mul_pow, Real.sq_sqrt (backwardCaloricAt_pos hs x₀ x).le])
    have h3 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (ut x * Real.sqrt (backwardCaloricAt n T lam x₀ x t)) ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (ut x) ^ 2 * backwardCaloricAt n T lam x₀ x t :=
      integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [mul_pow, Real.sq_sqrt (backwardCaloricAt_pos hs x₀ x).le])
    rwa [h1, h2, h3] at hcs_raw
  exact scalar_frequency_deriv_le hH_pos hI_eq hdH_eq hcs hdI_le

/-- Differentiability of `weightedFrequency` on `(0, T)` whenever `uV` is differentiable and
`u t ≠ 0`. -/
theorem differentiableAt_weightedFrequency
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hval : ∀ τ ∈ Ioc 0 T, TauCeti.W1p0.valueL (uV τ) = u τ) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hut : u t ≠ 0) (hderiv : HasDerivAt uV (uV' t) t) :
    DifferentiableAt ℝ (weightedFrequency Ω T lam x₀ u) t := by
  have hs : 0 < T - t + lam := by linarith [ht.2]
  have hnhd : Ioo 0 T ∈ 𝓝 t := (isOpen_Ioo (a := (0 : ℝ)) (b := T)).mem_nhds ht
  have hH_raw := hasDerivAt_integral_backwardCaloric hΩ T lam t hs x₀
    (hasDerivAt_clm_comp TauCeti.W1p0.valueL hderiv)
  have hI_raw := hasDerivAt_integral_backwardCaloric hΩ T lam t hs x₀
    (hasDerivAt_clm_comp (w1p0GradL Ω) hderiv)
  have hH_d : DifferentiableAt ℝ (weightedEnergy Ω T lam x₀ u) t :=
    (hH_raw.congr_of_eventuallyEq (eventually_of_mem hnhd fun τ hτ ↦ by
      have hvt : TauCeti.W1p0.valueL (uV τ) = u τ := hval τ (Ioo_subset_Ioc_self hτ)
      have hveq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            backwardCaloricAt n T lam x₀ x τ * ‖TauCeti.W1p0.valueL (uV τ) x‖ ^ 2 =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (u τ x) ^ 2 * backwardCaloricAt n T lam x₀ x τ :=
        (congrArg (fun g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ↦
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            backwardCaloricAt n T lam x₀ x τ * ‖g x‖ ^ 2) hvt).trans
          (integral_congr_ae (.of_forall fun x ↦
            (congrArg (backwardCaloricAt n T lam x₀ x τ * ·) (real_norm_sq_eq _)).trans
              (mul_comm _ _)))
      exact (weightedEnergy_def Ω T lam x₀ u τ).trans hveq.symm)).differentiableAt
  have hI_d : DifferentiableAt ℝ (weightedDirichlet Ω T lam x₀ u) t :=
    (hI_raw.congr_of_eventuallyEq (eventually_of_mem hnhd fun τ hτ ↦ by
      have hD := weightedDirichlet_eq_integral_of_valueL_eq (T := T) (lam := lam) x₀
        (hval τ (Ioo_subset_Ioc_self hτ))
      exact hD.trans (integral_congr_ae (.of_forall fun x ↦
        (congrArg (fun g : Lp (EuclideanSpace ℝ (Fin n)) 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ↦
          ‖g x‖ ^ 2 * backwardCaloricAt n T lam x₀ x τ) (w1p0GradL_apply (uV τ)).symm).trans
          (mul_comm _ _))))).differentiableAt
  exact (hI_d.div hH_d (weightedEnergy_pos_of_ne_zero Ω hs x₀ hut).ne').congr_of_eventuallyEq
    (.of_forall fun τ ↦ weightedFrequency_def Ω T lam x₀ u τ)

/-- **Sharp Lemma 1(ii) (`HasDerivWithinAt` on `(0, T]`):** `N_λ` has a derivative within `(0, T]`
bounded by `N_λ / (T - t + λ) + (∫_Ω f² G) / (2 H_λ)`. -/
theorem hasDerivWithinAt_weightedFrequency_le_half
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hstar : StarConvex ℝ x₀ (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam : ℝ} (hlam : 0 < lam)
    {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hval : ∀ τ ∈ Ioc 0 T, TauCeti.W1p0.valueL (uV τ) = u τ) {t : ℝ} (ht : t ∈ Ioc 0 T)
    (hut : u t ≠ 0) (hderiv : HasDerivWithinAt uV (uV' t) (Ioc 0 T) t)
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' t), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪f t, TauCeti.W1p0.valueL v⟫_ℝ) :
    ∃ dN : ℝ, HasDerivWithinAt (weightedFrequency Ω T lam x₀ u) dN (Ioc 0 T) t ∧
      dN ≤ weightedFrequency Ω T lam x₀ u t / (T - t + lam) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (f t x) ^ 2 * backwardCaloricAt n T lam x₀ x t) /
          (2 * weightedEnergy Ω T lam x₀ u t) := by
  have hs : 0 < T - t + lam := by linarith [ht.2]
  have hH := hasDerivWithinAt_weightedEnergy hΩ hlam x₀ hval ht hderiv hpde
  obtain ⟨dI, hdI, hdI_le⟩ :=
    hasDerivWithinAt_weightedDirichlet_le hΩ hstar hlam hval ht hderiv hpde
  refine ⟨_, (hdI.div hH (weightedEnergy_pos_of_ne_zero Ω hs x₀ hut).ne').congr_of_eventuallyEq
    (.of_forall fun τ ↦ weightedFrequency_def Ω T lam x₀ u τ)
    (weightedFrequency_def Ω T lam x₀ u t), ?_⟩
  rw [weightedDirichlet_eq_integral_of_valueL_eq x₀ (hval t ht)] at hdI_le
  have hle := weightedFrequency_deriv_le_core hΩ x₀ T lam t hs (uV t) (uV' t) (u t) (f t) hut
    (hval t ht) hpde hdI_le
  rwa [← weightedDirichlet_eq_integral_of_valueL_eq x₀ (hval t ht),
    ← weightedEnergy_def, ← weightedFrequency_def] at hle

/-- **Sharp Lemma 1(ii):** on `(0, T)` for star-convex `Ω`,
`deriv N_λ t ≤ N_λ t / (T - t + λ) + (∫_Ω f² G) / (2 H_λ)`. -/
theorem deriv_weightedFrequency_le_half
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hstar : StarConvex ℝ x₀ (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam : ℝ} (hlam : 0 < lam)
    {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hval : ∀ τ ∈ Ioc 0 T, TauCeti.W1p0.valueL (uV τ) = u τ) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hut : u t ≠ 0) (hderiv : HasDerivAt uV (uV' t) t)
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' t), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪f t, TauCeti.W1p0.valueL v⟫_ℝ) :
    deriv (weightedFrequency Ω T lam x₀ u) t ≤
      weightedFrequency Ω T lam x₀ u t / (T - t + lam) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (f t x) ^ 2 * backwardCaloricAt n T lam x₀ x t) /
          (2 * weightedEnergy Ω T lam x₀ u t) := by
  obtain ⟨dN, hdN, hle⟩ := hasDerivWithinAt_weightedFrequency_le_half hΩ hstar hlam hval
    (Ioo_subset_Ioc_self ht) hut hderiv.hasDerivWithinAt hpde
  rwa [(hdN.hasDerivAt (Filter.mem_of_superset ((isOpen_Ioo (a := (0 : ℝ)) (b := T)).mem_nhds ht)
    Ioo_subset_Ioc_self)).deriv]

/-- **Lemma 1(ii):** on `(0, T)` for star-convex `Ω`,
`deriv N_λ t ≤ N_λ t / (T - t + λ) + (∫_Ω f² G) / H_λ`. -/
theorem deriv_weightedFrequency_le
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hstar : StarConvex ℝ x₀ (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam : ℝ} (hlam : 0 < lam)
    {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hval : ∀ τ ∈ Ioc 0 T, TauCeti.W1p0.valueL (uV τ) = u τ) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hut : u t ≠ 0) (hderiv : HasDerivAt uV (uV' t) t)
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' t), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪f t, TauCeti.W1p0.valueL v⟫_ℝ) :
    deriv (weightedFrequency Ω T lam x₀ u) t ≤
      weightedFrequency Ω T lam x₀ u t / (T - t + lam) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (f t x) ^ 2 * backwardCaloricAt n T lam x₀ x t) /
          weightedEnergy Ω T lam x₀ u t := by
  have hs : 0 < T - t + lam := by linarith [ht.2]
  have hH := weightedEnergy_pos_of_ne_zero Ω hs x₀ hut
  have hF : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (f t x) ^ 2 * backwardCaloricAt n T lam x₀ x t :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (backwardCaloricAt_pos hs x₀ x).le
  have hhalf : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (f t x) ^ 2 * backwardCaloricAt n T lam x₀ x t) / (2 * weightedEnergy Ω T lam x₀ u t) ≤
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (f t x) ^ 2 * backwardCaloricAt n T lam x₀ x t) / weightedEnergy Ω T lam x₀ u t := by
    rw [div_le_div_iff₀ (by positivity) hH]; nlinarith
  exact (deriv_weightedFrequency_le_half hΩ hstar hlam hval ht hut hderiv hpde).trans
    (add_le_add le_rfl hhalf)

/-- Sharp Lemma 1(ii) for a convex domain `Ω` with `x₀ ∈ Ω`. -/
theorem deriv_weightedFrequency_le_half_of_convex
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam : ℝ} (hlam : 0 < lam)
    {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hval : ∀ τ ∈ Ioc 0 T, TauCeti.W1p0.valueL (uV τ) = u τ) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hut : u t ≠ 0) (hderiv : HasDerivAt uV (uV' t) t)
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' t), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪f t, TauCeti.W1p0.valueL v⟫_ℝ) :
    deriv (weightedFrequency Ω T lam x₀ u) t ≤
      weightedFrequency Ω T lam x₀ u t / (T - t + lam) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (f t x) ^ 2 * backwardCaloricAt n T lam x₀ x t) /
          (2 * weightedEnergy Ω T lam x₀ u t) :=
  deriv_weightedFrequency_le_half hΩ (hconv.starConvex hx₀) hlam hval ht hut hderiv hpde

/-- Lemma 1(ii) for a convex domain `Ω` with `x₀ ∈ Ω`. -/
theorem deriv_weightedFrequency_le_of_convex
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam : ℝ} (hlam : 0 < lam)
    {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hval : ∀ τ ∈ Ioc 0 T, TauCeti.W1p0.valueL (uV τ) = u τ) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hut : u t ≠ 0) (hderiv : HasDerivAt uV (uV' t) t)
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' t), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪f t, TauCeti.W1p0.valueL v⟫_ℝ) :
    deriv (weightedFrequency Ω T lam x₀ u) t ≤
      weightedFrequency Ω T lam x₀ u t / (T - t + lam) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (f t x) ^ 2 * backwardCaloricAt n T lam x₀ x t) /
          weightedEnergy Ω T lam x₀ u t :=
  deriv_weightedFrequency_le hΩ (hconv.starConvex hx₀) hlam hval ht hut hderiv hpde

/-- **Endpoint-free Gronwall comparison lemma** on `[a, b]`: if `N` is continuous on `[a, b]`,
differentiable on `(a, b)`, and satisfies `N' ≤ N / (T - τ + λ) + K * N + R` on `(a, b)` for a
continuous `R`, then `e^{-K b} (T - b + λ) N(b) ≤ e^{-K a} (T - a + λ) N(a) +`
`∫_a^b e^{-K τ} (T - τ + λ) R(τ) dτ` (allowing `b = T` without differentiability at `T`). -/
theorem exp_mul_sub_weighted_le_of_deriv_le (N R : ℝ → ℝ) (T lam a b K : ℝ)
    (hab : a ≤ b) (hb : 0 < T - b + lam) (hN_cont : ContinuousOn N (Icc a b))
    (hN_diff : ∀ τ ∈ Ioo a b, DifferentiableAt ℝ N τ) (hR_cont : ContinuousOn R (Icc a b))
    (hle : ∀ τ ∈ Ioo a b, deriv N τ ≤ N τ / (T - τ + lam) + K * N τ + R τ) :
    Real.exp (-K * b) * (T - b + lam) * N b ≤
      Real.exp (-K * a) * (T - a + lam) * N a +
        ∫ τ in a..b, Real.exp (-K * τ) * (T - τ + lam) * R τ := by
  let φ : ℝ → ℝ := fun τ ↦ Real.exp (-K * τ) * (T - τ + lam) * N τ
  let g : ℝ → ℝ := fun τ ↦ Real.exp (-K * τ) * (T - τ + lam) * R τ
  have hwt : Continuous (fun τ : ℝ ↦ Real.exp (-K * τ) * (T - τ + lam)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_const.sub continuous_id).add continuous_const)
  have hg_cont : ContinuousOn g (Icc a b) := hwt.continuousOn.mul hR_cont
  have hG_cont : ContinuousOn (fun t ↦ ∫ τ in a..t, g τ) (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := a) (b := b) (by rw [uIcc_of_le hab]; exact hg_cont.integrableOn_Icc)
    rwa [uIcc_of_le hab] at h
  let F : ℝ → ℝ := fun t ↦ φ t - ∫ τ in a..t, g τ
  let F' : ℝ → ℝ := fun τ ↦
    (-K * Real.exp (-K * τ) * (T - τ + lam) + Real.exp (-K * τ) * -1) * N τ +
      Real.exp (-K * τ) * (T - τ + lam) * deriv N τ - g τ
  have hF_anti : AntitoneOn F (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) (f' := F')
      ((hwt.continuousOn.mul hN_cont).sub hG_cont) (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
    · rw [interior_Icc] at hτ
      have hexp : HasDerivAt (fun σ : ℝ ↦ Real.exp (-K * σ)) (-K * Real.exp (-K * τ)) τ :=
        (((hasDerivAt_id τ).const_mul (-K)).congr_deriv (mul_one _)).exp.congr_deriv
          (mul_comm _ _)
      have hlin : HasDerivAt (fun σ : ℝ ↦ T - σ + lam) (-1) τ := by
        simpa using ((hasDerivAt_id τ).const_sub T).add_const lam
      have hmem : Icc a b ∈ 𝓝 τ :=
        Filter.mem_of_superset ((isOpen_Ioo (a := a) (b := b)).mem_nhds hτ) Ioo_subset_Icc_self
      have hG_d := intervalIntegral.integral_hasDerivAt_right
        ((hg_cont.integrableOn_Icc.mono_set
          (by rw [uIcc_of_le hτ.1.le]; exact Icc_subset_Icc_right hτ.2.le)).intervalIntegrable)
        ((hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ).filter_mono
          (nhdsWithin_eq_nhds.mpr hmem).symm.le)
        ((hg_cont τ (Ioo_subset_Icc_self hτ)).continuousAt hmem)
      exact (((hexp.mul hlin).mul (hN_diff τ hτ).hasDerivAt).sub hG_d).hasDerivWithinAt
    · rw [interior_Icc] at hτ
      have hst : T - τ + lam ≠ 0 := by linarith [hτ.2]
      have hleτ := hle τ hτ
      have hexp_pos : 0 < Real.exp (-K * τ) * (T - τ + lam) :=
        mul_pos (Real.exp_pos _) (by linarith [hτ.2])
      rw [show F' τ = Real.exp (-K * τ) * (T - τ + lam) *
          (deriv N τ - N τ / (T - τ + lam) - K * N τ - R τ) from by
        dsimp only [F', g]; field_simp [hst]; ring]
      exact mul_nonpos_of_nonneg_of_nonpos hexp_pos.le (by linarith)
  have hFb := hF_anti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp only [F, φ, g] at hFb
  rw [intervalIntegral.integral_same, sub_zero] at hFb; linarith

/-- **Integrated Lemma 1(ii) (sharp)** for `C¹` trajectories on `[a, b] ⊆ (0, T]`. -/
theorem mul_weightedFrequency_sub_le_half
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hstar : StarConvex ℝ x₀ (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam a b : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hval : ∀ τ ∈ Ioc 0 T, TauCeti.W1p0.valueL (uV τ) = u τ)
    (huV_cont : ContinuousOn uV (Icc a b)) (hf_cont : ContinuousOn f (Icc a b))
    (hderiv : ∀ τ ∈ Ioo a b, HasDerivAt uV (uV' τ) τ)
    (hpde : ∀ τ ∈ Ioo a b, ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' τ), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV τ : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪f τ, TauCeti.W1p0.valueL v⟫_ℝ)
    (hne : ∀ τ ∈ Icc a b, u τ ≠ 0) :
    (T - b + lam) * weightedFrequency Ω T lam x₀ u b -
        (T - a + lam) * weightedFrequency Ω T lam x₀ u a ≤
      ∫ τ in a..b, (T - τ + lam) *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (f τ x) ^ 2 * backwardCaloricAt n T lam x₀ x τ) /
          (2 * weightedEnergy Ω T lam x₀ u τ) := by
  have hsub_Ioc : Icc a b ⊆ Ioc 0 T := fun τ hτ ↦ ⟨lt_of_lt_of_le ha hτ.1, hτ.2.trans hb⟩
  have hsub_Ioo : Ioo a b ⊆ Ioo 0 T := fun τ hτ ↦ ⟨lt_trans ha hτ.1, hτ.2.trans_le hb⟩
  have hs : ∀ τ ∈ Icc a b, 0 < T - τ + lam := fun τ hτ ↦ by linarith [(hsub_Ioc hτ).2]
  have hu_cont : ContinuousOn u (Icc a b) :=
    (TauCeti.W1p0.valueL.continuous.comp_continuousOn huV_cont).congr
      fun τ hτ ↦ (hval τ (hsub_Ioc hτ)).symm
  have hH_cont := continuousOn_weightedEnergy hΩ x₀ hu_cont hs
  have hH_pos : ∀ τ ∈ Icc a b, 0 < weightedEnergy Ω T lam x₀ u τ := fun τ hτ ↦
    weightedEnergy_pos_of_ne_zero Ω (hs τ hτ) x₀ (hne τ hτ)
  have hgr := exp_mul_sub_weighted_le_of_deriv_le (weightedFrequency Ω T lam x₀ u)
    (fun τ ↦ (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (f τ x) ^ 2 * backwardCaloricAt n T lam x₀ x τ) / (2 * weightedEnergy Ω T lam x₀ u τ))
    T lam a b 0 hab (by linarith)
    (continuousOn_weightedFrequency_of_lift hΩ x₀ huV_cont (fun τ hτ ↦ hval τ (hsub_Ioc hτ)) hne hs)
    (fun τ hτ ↦ differentiableAt_weightedFrequency hΩ hlam x₀ hval (hsub_Ioo hτ)
      (hne τ (Ioo_subset_Icc_self hτ)) (hderiv τ hτ))
    ((continuousOn_integral_sq_backwardCaloricAt hΩ x₀ hf_cont hs).div
      (continuousOn_const.mul hH_cont) fun τ hτ ↦ (mul_pos two_pos (hH_pos τ hτ)).ne')
    (fun τ hτ ↦ by
      simpa only [zero_mul, add_zero] using deriv_weightedFrequency_le_half hΩ hstar hlam hval
        (hsub_Ioo hτ) (hne τ (Ioo_subset_Icc_self hτ)) (hderiv τ hτ) (hpde τ hτ))
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hgr
  rw [show (∫ τ in a..b, (T - τ + lam) *
      ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (f τ x) ^ 2 * backwardCaloricAt n T lam x₀ x τ) / (2 * weightedEnergy Ω T lam x₀ u τ))) =
      ∫ τ in a..b, (T - τ + lam) *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (f τ x) ^ 2 * backwardCaloricAt n T lam x₀ x τ) /
          (2 * weightedEnergy Ω T lam x₀ u τ) from
    intervalIntegral.integral_congr fun τ _ ↦ by ring] at hgr
  linarith

/-- **Integrated Lemma 1(ii)** for `C¹` trajectories on `[a, b] ⊆ (0, T]`. -/
theorem mul_weightedFrequency_sub_le
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hstar : StarConvex ℝ x₀ (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam a b : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hval : ∀ τ ∈ Ioc 0 T, TauCeti.W1p0.valueL (uV τ) = u τ)
    (huV_cont : ContinuousOn uV (Icc a b)) (hf_cont : ContinuousOn f (Icc a b))
    (hderiv : ∀ τ ∈ Ioo a b, HasDerivAt uV (uV' τ) τ)
    (hpde : ∀ τ ∈ Ioo a b, ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' τ), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV τ : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪f τ, TauCeti.W1p0.valueL v⟫_ℝ)
    (hne : ∀ τ ∈ Icc a b, u τ ≠ 0) :
    (T - b + lam) * weightedFrequency Ω T lam x₀ u b -
        (T - a + lam) * weightedFrequency Ω T lam x₀ u a ≤
      ∫ τ in a..b, (T - τ + lam) *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (f τ x) ^ 2 * backwardCaloricAt n T lam x₀ x τ) /
          weightedEnergy Ω T lam x₀ u τ := by
  have hsub_Ioc : Icc a b ⊆ Ioc 0 T := fun τ hτ ↦ ⟨lt_of_lt_of_le ha hτ.1, hτ.2.trans hb⟩
  have hs : ∀ τ ∈ Icc a b, 0 < T - τ + lam := fun τ hτ ↦ by linarith [(hsub_Ioc hτ).2]
  have hu_cont : ContinuousOn u (Icc a b) :=
    (TauCeti.W1p0.valueL.continuous.comp_continuousOn huV_cont).congr
      fun τ hτ ↦ (hval τ (hsub_Ioc hτ)).symm
  have hH_cont := continuousOn_weightedEnergy hΩ x₀ hu_cont hs
  have hH_pos : ∀ τ ∈ Icc a b, 0 < weightedEnergy Ω T lam x₀ u τ := fun τ hτ ↦
    weightedEnergy_pos_of_ne_zero Ω (hs τ hτ) x₀ (hne τ hτ)
  have hnum_cont := (((continuous_const.sub continuous_id).add continuous_const :
      Continuous fun τ : ℝ ↦ T - τ + lam).continuousOn).mul
    (continuousOn_integral_sq_backwardCaloricAt hΩ x₀ hf_cont hs)
  refine (mul_weightedFrequency_sub_le_half hΩ hstar hlam ha hab hb hval huV_cont hf_cont hderiv
    hpde hne).trans (intervalIntegral.integral_mono_on hab
      ((hnum_cont.div (continuousOn_const.mul hH_cont)
        fun τ hτ ↦ (mul_pos two_pos (hH_pos τ hτ)).ne').intervalIntegrable_of_Icc hab)
      ((hnum_cont.div hH_cont fun τ hτ ↦ (hH_pos τ hτ).ne').intervalIntegrable_of_Icc hab)
      fun τ hτ ↦ ?_)
  have hH := hH_pos τ hτ
  have hnum : 0 ≤ (T - τ + lam) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (f τ x) ^ 2 * backwardCaloricAt n T lam x₀ x τ :=
    mul_nonneg (hs τ hτ).le (integral_nonneg fun x ↦
      mul_nonneg (sq_nonneg _) (backwardCaloricAt_pos (hs τ hτ) x₀ x).le)
  rw [div_le_div_iff₀ (by positivity) hH]; nlinarith

/-- Sharp integrated Lemma 1(ii) for a `C¹` trajectory on convex `Ω` with `x₀ ∈ Ω`. -/
theorem mul_weightedFrequency_sub_le_half_of_convex
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam a b : ℝ} (hlam : 0 < lam)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T) {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hval : ∀ τ ∈ Ioc 0 T, TauCeti.W1p0.valueL (uV τ) = u τ)
    (huV_cont : ContinuousOn uV (Icc a b)) (hf_cont : ContinuousOn f (Icc a b))
    (hderiv : ∀ τ ∈ Ioo a b, HasDerivAt uV (uV' τ) τ)
    (hpde : ∀ τ ∈ Ioo a b, ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' τ), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV τ : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪f τ, TauCeti.W1p0.valueL v⟫_ℝ)
    (hne : ∀ τ ∈ Icc a b, u τ ≠ 0) :
    (T - b + lam) * weightedFrequency Ω T lam x₀ u b -
        (T - a + lam) * weightedFrequency Ω T lam x₀ u a ≤
      ∫ τ in a..b, (T - τ + lam) *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (f τ x) ^ 2 * backwardCaloricAt n T lam x₀ x τ) /
          (2 * weightedEnergy Ω T lam x₀ u τ) :=
  mul_weightedFrequency_sub_le_half hΩ (hconv.starConvex hx₀) hlam ha hab hb hval huV_cont hf_cont
    hderiv hpde hne

/-- Integrated Lemma 1(ii) for a `C¹` trajectory on convex `Ω` with `x₀ ∈ Ω`. -/
theorem mul_weightedFrequency_sub_le_of_convex
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam a b : ℝ} (hlam : 0 < lam)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T) {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hval : ∀ τ ∈ Ioc 0 T, TauCeti.W1p0.valueL (uV τ) = u τ)
    (huV_cont : ContinuousOn uV (Icc a b)) (hf_cont : ContinuousOn f (Icc a b))
    (hderiv : ∀ τ ∈ Ioo a b, HasDerivAt uV (uV' τ) τ)
    (hpde : ∀ τ ∈ Ioo a b, ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' τ), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV τ : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪f τ, TauCeti.W1p0.valueL v⟫_ℝ)
    (hne : ∀ τ ∈ Icc a b, u τ ≠ 0) :
    (T - b + lam) * weightedFrequency Ω T lam x₀ u b -
        (T - a + lam) * weightedFrequency Ω T lam x₀ u a ≤
      ∫ τ in a..b, (T - τ + lam) *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (f τ x) ^ 2 * backwardCaloricAt n T lam x₀ x τ) /
          weightedEnergy Ω T lam x₀ u τ :=
  mul_weightedFrequency_sub_le hΩ (hconv.starConvex hx₀) hlam ha hab hb hval huV_cont hf_cont
    hderiv hpde hne

end Lemma1PartII

end Papers.arxiv_1707_07744

end
