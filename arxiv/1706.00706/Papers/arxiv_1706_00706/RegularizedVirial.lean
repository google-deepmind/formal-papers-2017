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
public import Papers.arxiv_1706_00706.LocalVirial
public import Papers.arxiv_1706_00706.RegularizedVirialKernel

import PaperLib.MeasureTheory.Integral.BilinearRiesz
import Papers.arxiv_1706_00706.LocalPowerIntegrability
import Papers.arxiv_1706_00706.NehariIdentity
import Papers.arxiv_1706_00706.PohozaevPowerIBP
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Regularized Virial Fubini Symmetrization and $\varepsilon \to 0^+$ Limit

This module evaluates the localized Choquard nonlinear virial pairing at fixed scale $\lambda > 0$
by replacing the Riesz kernel $I_\alpha$ with its smooth $\varepsilon$-regularization
`regRieszKernel`, applying power integration by parts
(`integral_mul_abs_rpow_mul_inner_gradient_eq`), Fubini symmetrization
(`virialSingleKernel_add_symm`), and passing $\varepsilon \to 0^+$ via dominated convergence
(`virial_cutoff_rhs_eq_limit_pair`).

## Main declarations

* `Papers.arxiv_1706_00706.virial_cutoff_rhs_eq_limit_pair`: exact evaluation of the localized
  nonlinear virial pairing at scale $\lambda > 0$ in terms of `virialLimitKernelPair`:
  $$
    \int_{\mathbb{R}^N} \mathcal{N}(u)(x) \varphi_\lambda(x) \langle x, \nabla u(x) \rangle\,dx =
      -\int_{\mathbb{R}^N \times \mathbb{R}^N}
        \mathrm{virialLimitKernelPair}\,N\,\alpha\,\lambda\,(x, y) |u(y)|^p |u(x)|^q\,dx\,dy.
  $$

## Source correspondence

* `main.tex` (`arXiv:1706.00706v1`), Lemma 4.1
  (lines 453–461): `virial_cutoff_rhs_eq_limit_pair`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1706_00706

open TauCeti ContinuousLinearMap Filter InnerProductSpace _root_.MeasureTheory Metric Module
open Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)

private lemma ae_ne_singleton {N : ℕ} (hN : 3 ≤ N) (x : ℝ^[N]) : ∀ᵐ y : ℝ^[N], y ≠ x := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial ℝ^[N] := inferInstance
  exact ae_iff.mpr (by simp)

private lemma regularized_virial_single_term {N : ℕ} {α r s : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hr : 0 < r) (hs : 0 < s)
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α r s u) (hu2 : IsChoquardLocH2 u)
    (hne : ¬ ((W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] 0))
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    Integrable (fun x : ℝ^[N] ↦
        s * (∫ y : ℝ^[N], regRieszKernel N α ε (x - y) * |W1p.value u y| ^ r) *
          (|W1p.value u x| ^ (s - 2) * W1p.value u x) *
          (choquardVirialCutoff lam x * ⟪x, W1p.gradient u x⟫_ℝ)) volume ∧
      Integrable (fun z : ℝ^[N] × ℝ^[N] ↦
        virialSingleKernel N α ε lam z.1 z.2 *
          |W1p.value u z.2| ^ r * |W1p.value u z.1| ^ s) (volume.prod volume) ∧
      (∫ x : ℝ^[N], s * (∫ y : ℝ^[N], regRieszKernel N α ε (x - y) * |W1p.value u y| ^ r) *
          (|W1p.value u x| ^ (s - 2) * W1p.value u x) *
          (choquardVirialCutoff lam x * ⟪x, W1p.gradient u x⟫_ℝ)) =
        -∫ z : ℝ^[N] × ℝ^[N],
          virialSingleKernel N α ε lam z.1 z.2 *
            |W1p.value u z.2| ^ r * |W1p.value u z.1| ^ s := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial ℝ^[N] := inferInstance
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  let R : ℝ := 2 / lam + 1
  have hR : 0 < R := by positivity
  let F : ℝ^[N] × ℝ^[N] → ℝ := fun z ↦
    regRieszKernel N α ε (z.1 - z.2) * |W1p.value u z.2| ^ r *
      (|W1p.value u z.1| ^ (s - 2) * W1p.value u z.1) *
      (choquardVirialCutoff lam z.1 * ⟪z.1, W1p.gradient u z.1⟫_ℝ)
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    ((((((contDiff_regRieszKernel N α hε.ne').continuous.comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul
      (((aesm_val u).norm.aemeasurable.pow_const r).aestronglyMeasurable.comp_snd)).mul
      ((((aesm_val u).norm.aemeasurable.pow_const (s - 2)).aestronglyMeasurable.mul
        (aesm_val u)).comp_fst)).mul
      (((contDiff_choquardVirialCutoff lam).continuous.aestronglyMeasurable.mul
        (aestronglyMeasurable_id.inner (aesm_grad u))).comp_fst))
  have hF_int : Integrable F (volume.prod volume) := by
    refine ((integrable_prod_riesz_ball_gradient_of_weakSol
      hN hα₀ hαN hr hs hu hu2 hne R).const_mul R).mono' hF_meas ?_
    filter_upwards [ae_fst_ne_snd_prod volume] with z hne_z
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (regRieszKernel_nonneg hα₀ hαN ε _),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hsupp : |choquardVirialCutoff lam z.1 * ⟪z.1, W1p.gradient u z.1⟫_ℝ| ≤
        R * (‖W1p.gradient u z.1‖ * (ball (0 : ℝ^[N]) R).indicator 1 z.1) := by
      by_cases hx : 2 / lam ≤ ‖z.1‖
      · rw [choquardVirialCutoff_eq_zero_of_le_norm hlam hx, zero_mul, abs_zero]
        exact mul_nonneg hR.le
          (mul_nonneg (norm_nonneg _) (indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      · push Not at hx
        have hxB : z.1 ∈ ball (0 : ℝ^[N]) R := by rw [mem_ball_zero_iff]; dsimp only [R]; linarith
        rw [indicator_of_mem hxB, Pi.one_apply, mul_one, abs_mul,
          abs_of_nonneg (choquardVirialCutoff_nonneg lam z.1)]
        calc _ ≤ 1 * (‖z.1‖ * ‖W1p.gradient u z.1‖) :=
              mul_le_mul (choquardVirialCutoff_le_one lam z.1) (abs_real_inner_le_norm _ _)
                (abs_nonneg _) zero_le_one
          _ ≤ R * ‖W1p.gradient u z.1‖ := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_right (hx.le.trans (by dsimp only [R]; linarith))
                (norm_nonneg _)
    calc regRieszKernel N α ε (z.1 - z.2) * |W1p.value u z.2| ^ r *
            (|W1p.value u z.1| ^ (s - 2) * |W1p.value u z.1|) *
            |choquardVirialCutoff lam z.1 * ⟪z.1, W1p.gradient u z.1⟫_ℝ|
        ≤ choquardRieszKernel N α (z.1 - z.2) * |W1p.value u z.2| ^ r *
            |W1p.value u z.1| ^ (s - 1) *
            (R * (‖W1p.gradient u z.1‖ * (ball (0 : ℝ^[N]) R).indicator 1 z.1)) :=
          mul_le_mul
            (mul_le_mul
              (mul_le_mul_of_nonneg_right
                (regRieszKernel_le_choquardRieszKernel hα₀ hαN ε (sub_ne_zero.mpr hne_z))
                (Real.rpow_nonneg (abs_nonneg _) _))
              (abs_rpow_sub_two_mul_abs_le _ s)
              (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
              (mul_nonneg (choquardRieszKernel_nonneg hα₀ hαN _)
                (Real.rpow_nonneg (abs_nonneg _) _)))
            hsupp (abs_nonneg _)
            (mul_nonneg (mul_nonneg (choquardRieszKernel_nonneg hα₀ hαN _)
              (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _))
      _ = R * (choquardRieszKernel N α (z.1 - z.2) * |W1p.value u z.2| ^ r *
            (|W1p.value u z.1| ^ (s - 1) * ‖W1p.gradient u z.1‖ *
              (ball (0 : ℝ^[N]) R).indicator 1 z.1)) := by ring
  have hint_lhs : Integrable (fun x : ℝ^[N] ↦
      s * (∫ y : ℝ^[N], regRieszKernel N α ε (x - y) * |W1p.value u y| ^ r) *
        (|W1p.value u x| ^ (s - 2) * W1p.value u x) *
        (choquardVirialCutoff lam x * ⟪x, W1p.gradient u x⟫_ℝ)) volume := by
    refine ((hF_int.const_mul s).integral_prod_left).congr (.of_forall fun x ↦ ?_)
    dsimp only [F]; simp only [integral_const_mul, integral_mul_const]; ring
  have hs0 : s ≠ 0 := by linarith
  have hlhs_fub :
      (∫ x : ℝ^[N], s * (∫ y : ℝ^[N], regRieszKernel N α ε (x - y) * |W1p.value u y| ^ r) *
        (|W1p.value u x| ^ (s - 2) * W1p.value u x) *
        (choquardVirialCutoff lam x * ⟪x, W1p.gradient u x⟫_ℝ)) =
      s * ∫ y : ℝ^[N], |W1p.value u y| ^ r *
        (∫ x : ℝ^[N], regRieszKernel N α ε (x - y) *
          (|W1p.value u x| ^ (s - 2) * W1p.value u x) *
          (choquardVirialCutoff lam x * ⟪x, W1p.gradient u x⟫_ℝ)) := by
    have heq1 :
        (∫ x : ℝ^[N], s * (∫ y : ℝ^[N], regRieszKernel N α ε (x - y) * |W1p.value u y| ^ r) *
          (|W1p.value u x| ^ (s - 2) * W1p.value u x) *
          (choquardVirialCutoff lam x * ⟪x, W1p.gradient u x⟫_ℝ)) =
        s * ∫ z : ℝ^[N] × ℝ^[N], F z ∂(volume.prod volume) := by
      rw [integral_prod _ hF_int, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [F]; simp only [integral_mul_const]; ring
    rw [heq1, integral_prod_symm _ hF_int]
    congr 1; refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [F]; rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  have hint_s_ball := integrableOn_abs_rpow_ball_of_weakSol hN hα₀ hαN (by positivity)
    (by positivity) (isChoquardWeakSol_comm.mp hu) R
  have hint_sm1_ball := integrableOn_abs_rpow_sub_one_mul_norm_gradient_ball_of_weakSol hN hα₀ hαN
    hs hr (isChoquardWeakSol_comm.mp hu) hu2 R
  have hinner_y : ∀ y : ℝ^[N],
      (∫ x : ℝ^[N], regRieszKernel N α ε (x - y) *
        (|W1p.value u x| ^ (s - 2) * W1p.value u x) *
        (choquardVirialCutoff lam x * ⟪x, W1p.gradient u x⟫_ℝ)) =
      -(1 / s) * ∫ x : ℝ^[N], virialSingleKernel N α ε lam x y * |W1p.value u x| ^ s := by
    intro y
    let η : Fin N → ℝ^[N] → ℝ := fun j x ↦
      regRieszKernel N α ε (x - y) * (choquardVirialCutoff lam x * ⟪x, b j⟫_ℝ)
    have hη_cd : ∀ j : Fin N, ContDiff ℝ (⊤ : ℕ∞) (η j) := fun j ↦
      ((contDiff_regRieszKernel N α hε.ne').comp (contDiff_id.sub contDiff_const)).mul
        ((contDiff_choquardVirialCutoff lam).mul (contDiff_id.inner ℝ contDiff_const))
    have hη_cs : ∀ j : Fin N, HasCompactSupport (η j) := fun j ↦
      ((hasCompactSupport_choquardVirialCutoff hlam.ne').mul_right).mul_left
    have hη_supp : ∀ j : Fin N, tsupport (η j) ⊆ ball (0 : ℝ^[N]) R := fun j ↦
      tsupport_mul_subset_right.trans
        (tsupport_mul_subset_left.trans ((tsupport_choquardVirialCutoff_subset hlam).trans
          (closedBall_subset_ball (by dsimp only [R]; linarith))))
    have hsum_lhs : (∫ x : ℝ^[N], regRieszKernel N α ε (x - y) *
        (|W1p.value u x| ^ (s - 2) * W1p.value u x) *
        (choquardVirialCutoff lam x * ⟪x, W1p.gradient u x⟫_ℝ)) =
        ∑ j : Fin N, ∫ x : ℝ^[N], η j x * (|W1p.value u x| ^ (s - 2) * W1p.value u x) *
          ⟪W1p.gradient u x, b j⟫_ℝ := by
      have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin N)),
          Integrable (fun x : ℝ^[N] ↦ η j x * (|W1p.value u x| ^ (s - 2) * W1p.value u x) *
            ⟪W1p.gradient u x, b j⟫_ℝ) volume := by
        intro j _
        have hη1 : ContDiff ℝ 1 (η j) := (hη_cd j).of_le (by simp)
        obtain ⟨K₀, _, hK₀, _⟩ := ContDiff.exists_abs_le_and_norm_gradient_le hη1 (hη_cs j)
        refine ((integrable_indicator_iff (hη_cs j).isClosed.measurableSet).mpr
          ((hint_sm1_ball.mono_set (hη_supp j)).const_mul K₀)).mono'
          ((((hη_cd j).continuous.aestronglyMeasurable.mul
            (((aesm_val u).norm.aemeasurable.pow_const (s - 2)).aestronglyMeasurable.mul
              (aesm_val u))).mul ((aesm_grad u).inner aestronglyMeasurable_const)))
          (.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ tsupport (η j)
        · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_mul (|W1p.value u x| ^ (s - 2)),
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          have hgbj : |⟪W1p.gradient u x, b j⟫_ℝ| ≤ ‖W1p.gradient u x‖ := by
            simpa [b.orthonormal.1 j] using abs_real_inner_le_norm (W1p.gradient u x) (b j)
          calc _ ≤ (K₀ * |W1p.value u x| ^ (s - 1)) * ‖W1p.gradient u x‖ :=
                mul_le_mul (mul_le_mul (hK₀ x) (abs_rpow_sub_two_mul_abs_le _ s)
                  (by positivity) (by positivity)) hgbj (abs_nonneg _) (by positivity)
            _ = _ := by ring
        · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx,
            zero_mul, zero_mul, norm_zero]
      rw [← integral_finsetSum Finset.univ hint_j]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      have hterm : ∀ j : Fin N, η j x * (|W1p.value u x| ^ (s - 2) * W1p.value u x) *
            ⟪W1p.gradient u x, b j⟫_ℝ =
          (regRieszKernel N α ε (x - y) * (|W1p.value u x| ^ (s - 2) * W1p.value u x) *
            choquardVirialCutoff lam x) * (⟪x, b j⟫_ℝ * ⟪b j, W1p.gradient u x⟫_ℝ) := fun j ↦ by
        dsimp only [η]; simp_rw [real_inner_comm (W1p.gradient u x) (b j)]; ring
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum, b.sum_inner_mul_inner]; ring
    rw [hsum_lhs, Finset.sum_congr rfl fun j _ ↦
      integral_mul_abs_rpow_mul_inner_gradient_eq hs u (hη_cd j) (hη_cs j)
        (hint_s_ball.mono_set (hη_supp j)) (hint_sm1_ball.mono_set (hη_supp j)) (b j),
      ← Finset.mul_sum]
    congr 1
    have hint_ld : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        Integrable (fun x : ℝ^[N] ↦ lineDeriv ℝ (η j) x (b j) * |W1p.value u x| ^ s) volume := by
      intro j _
      have hη1 : ContDiff ℝ 1 (η j) := (hη_cd j).of_le (by simp)
      obtain ⟨K_j, _, _, hK_j_grad⟩ := ContDiff.exists_abs_le_and_norm_gradient_le hη1 (hη_cs j)
      have hcont : Continuous (fun x ↦ lineDeriv ℝ (η j) x (b j)) := by
        rw [funext fun x ↦ lineDeriv_eq_inner_grad (hη_cd j) x (b j)]
        exact (ContDiff.continuous_gradient (hη_cd j) (by simp)).inner continuous_const
      refine ((integrable_indicator_iff (hη_cs j).isClosed.measurableSet).mpr
        ((hint_s_ball.mono_set (hη_supp j)).const_mul K_j)).mono'
        (hcont.aestronglyMeasurable.mul
          ((aesm_val u).norm.aemeasurable.pow_const s).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ tsupport (η j)
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), lineDeriv_eq_inner_grad (hη_cd j)]
        have hgbj : |⟪∇ (η j) x, b j⟫_ℝ| ≤ K_j := by
          simpa [b.orthonormal.1 j] using
            (abs_real_inner_le_norm (∇ (η j) x) (b j)).trans
              (mul_le_mul_of_nonneg_right (hK_j_grad x) (norm_nonneg (b j)))
        exact mul_le_mul_of_nonneg_right hgbj (Real.rpow_nonneg (abs_nonneg _) _)
      · rw [indicator_of_notMem hx, lineDeriv_of_notMem_tsupport hx, zero_mul, norm_zero]
    rw [← integral_finsetSum Finset.univ hint_ld]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [← Finset.sum_mul]
    exact congrArg (· * |W1p.value u x| ^ s)
      (sum_lineDeriv_regRiesz_cutoff_basis α hε.ne' x y)
  obtain ⟨C_cut, _, hC_cut⟩ := exists_norm_mul_gradient_choquardVirialCutoff_le N
  let G : ℝ^[N] × ℝ^[N] → ℝ := fun z ↦
    virialSingleKernel N α ε lam z.1 z.2 * |W1p.value u z.2| ^ r * |W1p.value u z.1| ^ s
  have hG_int : Integrable G (volume.prod volume) := by
    refine ((integrable_prod_of_isChoquardWeakSol hα₀ hαN (by positivity) (by positivity)
      hu).const_mul (((N : ℝ) - α) * R * ε⁻¹ + ((N : ℝ) + C_cut))).mono'
      ((((continuous_virialSingleKernel N α hε.ne').aestronglyMeasurable.mul
        (((aesm_val u).norm.aemeasurable.pow_const r).aestronglyMeasurable.comp_snd)).mul
        (((aesm_val u).norm.aemeasurable.pow_const s).aestronglyMeasurable.comp_fst))) ?_
    filter_upwards [ae_fst_ne_snd_prod volume] with z hne_z
    exact abs_kernel_mul_rpow_le
      (K := fun w : ℝ^[N] × ℝ^[N] ↦ virialSingleKernel N α ε lam w.1 w.2)
      (abs_virialSingleKernel_le hα₀ hαN hC_cut hlam hε hne_z)
  refine ⟨hint_lhs, hG_int, ?_⟩
  rw [hlhs_fub]; simp_rw [hinner_y]
  have hcancel : s * -(1 / s) = -1 := by field_simp [hs0]
  change _ = -∫ z : ℝ^[N] × ℝ^[N], G z ∂(volume.prod volume)
  rw [← integral_const_mul, integral_prod_symm _ hG_int, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only [G]
  simp_rw [mul_right_comm (virialSingleKernel N α ε lam _ y) (|W1p.value u y| ^ r)]
  simp only [integral_mul_const]
  linear_combination (|W1p.value u y| ^ r *
    ∫ x : ℝ^[N], virialSingleKernel N α ε lam x y * |W1p.value u x| ^ s) * hcancel

private lemma regularized_virial_symm_pair {N : ℕ} {α p q : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp : 0 < p) (hq : 0 < q)
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α p q u) (hu2 : IsChoquardLocH2 u)
    (hne : ¬ ((W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] 0))
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    ∫ x : ℝ^[N],
        (q * (∫ y : ℝ^[N], regRieszKernel N α ε (x - y) * |W1p.value u y| ^ p) *
            |W1p.value u x| ^ (q - 2) * W1p.value u x +
          p * (∫ y : ℝ^[N], regRieszKernel N α ε (x - y) * |W1p.value u y| ^ q) *
            |W1p.value u x| ^ (p - 2) * W1p.value u x) *
        (choquardVirialCutoff lam x * ⟪x, W1p.gradient u x⟫_ℝ) =
      -∫ z : ℝ^[N] × ℝ^[N],
        virialKernelPair N α ε lam z * |W1p.value u z.2| ^ p * |W1p.value u z.1| ^ q := by
  obtain ⟨hint1, hG1_int, h1⟩ := regularized_virial_single_term hN hα₀ hαN hp hq hu hu2 hne hlam hε
  obtain ⟨hint2, hG2_int_raw, h2⟩ := regularized_virial_single_term hN hα₀ hαN hq hp
    (isChoquardWeakSol_comm.mp hu) hu2 hne hlam hε
  have hG2_int : Integrable (fun z : ℝ^[N] × ℝ^[N] ↦
      virialSingleKernel N α ε lam z.2 z.1 * |W1p.value u z.2| ^ p * |W1p.value u z.1| ^ q)
      (volume.prod volume) := by
    refine hG2_int_raw.swap.congr (.of_forall fun z ↦ ?_)
    dsimp only [Function.comp_def, Prod.swap]; ring
  have h2_swap : (∫ x : ℝ^[N],
      p * (∫ y : ℝ^[N], regRieszKernel N α ε (x - y) * |W1p.value u y| ^ q) *
        (|W1p.value u x| ^ (p - 2) * W1p.value u x) *
        (choquardVirialCutoff lam x * ⟪x, W1p.gradient u x⟫_ℝ)) =
      -∫ z : ℝ^[N] × ℝ^[N],
        virialSingleKernel N α ε lam z.2 z.1 * |W1p.value u z.2| ^ p * |W1p.value u z.1| ^ q := by
    rw [h2]; symm; rw [Measure.volume_eq_prod]
    let f : ℝ^[N] × ℝ^[N] → ℝ := fun w ↦
      virialSingleKernel N α ε lam w.1 w.2 * |W1p.value u w.1| ^ p * |W1p.value u w.2| ^ q
    change -∫ z : ℝ^[N] × ℝ^[N], f z.swap ∂(volume.prod volume) = _
    rw [integral_prod_swap]
    congr 1; refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [f]; ring
  have hsplit_lhs :
      (∫ x : ℝ^[N],
        (q * (∫ y : ℝ^[N], regRieszKernel N α ε (x - y) * |W1p.value u y| ^ p) *
            |W1p.value u x| ^ (q - 2) * W1p.value u x +
          p * (∫ y : ℝ^[N], regRieszKernel N α ε (x - y) * |W1p.value u y| ^ q) *
            |W1p.value u x| ^ (p - 2) * W1p.value u x) *
        (choquardVirialCutoff lam x * ⟪x, W1p.gradient u x⟫_ℝ)) =
      (∫ x : ℝ^[N], q * (∫ y : ℝ^[N], regRieszKernel N α ε (x - y) * |W1p.value u y| ^ p) *
          (|W1p.value u x| ^ (q - 2) * W1p.value u x) *
          (choquardVirialCutoff lam x * ⟪x, W1p.gradient u x⟫_ℝ)) +
        (∫ x : ℝ^[N], p * (∫ y : ℝ^[N], regRieszKernel N α ε (x - y) * |W1p.value u y| ^ q) *
          (|W1p.value u x| ^ (p - 2) * W1p.value u x) *
          (choquardVirialCutoff lam x * ⟪x, W1p.gradient u x⟫_ℝ)) := by
    rw [← integral_add hint1 hint2]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  rw [hsplit_lhs, h1, h2_swap, ← neg_add]
  congr 1
  rw [Measure.volume_eq_prod, ← integral_add hG1_int hG2_int]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  calc virialSingleKernel N α ε lam z.1 z.2 * |W1p.value u z.2| ^ p * |W1p.value u z.1| ^ q +
        virialSingleKernel N α ε lam z.2 z.1 * |W1p.value u z.2| ^ p * |W1p.value u z.1| ^ q
      = (virialSingleKernel N α ε lam z.1 z.2 + virialSingleKernel N α ε lam z.2 z.1) *
          |W1p.value u z.2| ^ p * |W1p.value u z.1| ^ q := by ring
    _ = virialKernelPair N α ε lam z * |W1p.value u z.2| ^ p * |W1p.value u z.1| ^ q := by
        rw [virialSingleKernel_add_symm]

private lemma abs_integral_regRiesz_le {N : ℕ} {α r ε : ℝ} (hN : 3 ≤ N) (hα₀ : 0 < α)
    (hαN : α < (N : ℝ)) (hε : ε ≠ 0) (u : ChoquardH1 N) (x : ℝ^[N])
    (hsl : Integrable (fun y : ℝ^[N] ↦ choquardRieszKernel N α (x - y) * |W1p.value u y| ^ r)
      volume) :
    |∫ y : ℝ^[N], regRieszKernel N α ε (x - y) * |W1p.value u y| ^ r| ≤
      ∫ y : ℝ^[N], choquardRieszKernel N α (x - y) * |W1p.value u y| ^ r := by
  have hae : ∀ᵐ y : ℝ^[N], regRieszKernel N α ε (x - y) * |W1p.value u y| ^ r ≤
      choquardRieszKernel N α (x - y) * |W1p.value u y| ^ r := by
    filter_upwards [ae_ne_singleton hN x] with y hyx
    exact mul_le_mul_of_nonneg_right
      (regRieszKernel_le_choquardRieszKernel hα₀ hαN _ (sub_ne_zero.mpr (Ne.symm hyx)))
      (Real.rpow_nonneg (abs_nonneg _) _)
  rw [abs_of_nonneg (integral_nonneg fun y ↦
    mul_nonneg (regRieszKernel_nonneg hα₀ hαN _ _) (Real.rpow_nonneg (abs_nonneg _) _))]
  refine integral_mono_ae
    (hsl.mono' (((contDiff_regRieszKernel N α hε).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      ((aesm_val u).norm.aemeasurable.pow_const r).aestronglyMeasurable) ?_) hsl hae
  filter_upwards [hae] with y hy
  rwa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (regRieszKernel_nonneg hα₀ hαN _ _),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]

private lemma tendsto_integral_regRiesz {N : ℕ} {α r : ℝ} (hN : 3 ≤ N) (hα₀ : 0 < α)
    (hαN : α < (N : ℝ)) {εseq : ℕ → ℝ} (hε_pos : ∀ k, 0 < εseq k)
    (hε_lim : Tendsto εseq atTop (𝓝 0)) (u : ChoquardH1 N) (x : ℝ^[N])
    (hsl : Integrable (fun y : ℝ^[N] ↦ choquardRieszKernel N α (x - y) * |W1p.value u y| ^ r)
      volume) :
    Tendsto (fun k : ℕ ↦ ∫ y : ℝ^[N], regRieszKernel N α (εseq k) (x - y) * |W1p.value u y| ^ r)
      atTop (𝓝 (choquardRieszConv α (fun y ↦ |W1p.value u y| ^ r) x)) := by
  rw [choquardRieszConv_def]
  refine tendsto_integral_of_dominated_convergence
    (fun y ↦ choquardRieszKernel N α (x - y) * |W1p.value u y| ^ r)
    (fun k ↦ ((contDiff_regRieszKernel N α (hε_pos k).ne').continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      ((aesm_val u).norm.aemeasurable.pow_const r).aestronglyMeasurable) hsl (fun k ↦ ?_) ?_
  · filter_upwards [ae_ne_singleton hN x] with y hyx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (regRieszKernel_nonneg hα₀ hαN _ _),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right
      (regRieszKernel_le_choquardRieszKernel hα₀ hαN _ (sub_ne_zero.mpr (Ne.symm hyx)))
      (Real.rpow_nonneg (abs_nonneg _) _)
  · filter_upwards [ae_ne_singleton hN x] with y hyx
    have hker_lim : Tendsto (fun k : ℕ ↦ regRieszKernel N α (εseq k) (x - y))
        atTop (𝓝 (choquardRieszKernel N α (x - y))) := by
      simp_rw [regRieszKernel_def]
      conv_rhs => rw [choquardRieszKernel_def, show α - (N : ℝ) = 2 * ((α - (N : ℝ)) / 2) by ring]
      exact tendsto_const_nhds.mul
        (tendsto_rpow_sq_add_sq (sub_ne_zero.mpr (Ne.symm hyx)) hε_lim ((α - (N : ℝ)) / 2))
    exact hker_lim.mul tendsto_const_nhds

/-- Exact evaluation of the localized Choquard nonlinear virial pairing at scale $\lambda > 0$
in terms of `virialLimitKernelPair`:
$$
  \int_{\mathbb{R}^N} \mathcal{N}(u)(x) \varphi_\lambda(x) \langle x, \nabla u(x) \rangle\,dx =
    -\int_{\mathbb{R}^N \times \mathbb{R}^N}
      \mathrm{virialLimitKernelPair}\,N\,\alpha\,\lambda\,(x, y) |u(y)|^p |u(x)|^q\,dx\,dy.
$$ -/
theorem virial_cutoff_rhs_eq_limit_pair {N : ℕ} {α p q : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp : 0 < p) (hq : 0 < q)
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α p q u) (hu2 : IsChoquardLocH2 u)
    (hne : ¬ ((W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] 0))
    {lam : ℝ} (hlam : 0 < lam) :
    ∫ x : ℝ^[N], choquardNonlinearity α p q (W1p.value u) x *
        (choquardVirialCutoff lam x * ⟪x, W1p.gradient u x⟫_ℝ) =
      -∫ z : ℝ^[N] × ℝ^[N],
        virialLimitKernelPair N α lam z * |W1p.value u z.2| ^ p * |W1p.value u z.1| ^ q := by
  let R : ℝ := 2 / lam + 1
  have hR : 0 < R := by positivity
  let εseq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k : ℕ, 0 < εseq k := fun k ↦ by dsimp only [εseq]; positivity
  have hε_lim : Tendsto εseq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hae_slice_p := integrable_riesz_slice_on_ball_of_weakSol hN hα₀ hαN (by positivity)
    (by positivity) hu hne R
  have hae_slice_q := integrable_riesz_slice_on_ball_of_weakSol hN hα₀ hαN (by positivity)
    (by positivity) (isChoquardWeakSol_comm.mp hu) hne R
  let dom_lhs : ℝ^[N] → ℝ := fun x ↦
    R * (q * (∫ y : ℝ^[N], choquardRieszKernel N α (x - y) * |W1p.value u y| ^ p *
          (|W1p.value u x| ^ (q - 1) * ‖W1p.gradient u x‖ *
            (ball (0 : ℝ^[N]) R).indicator 1 x)) +
      p * (∫ y : ℝ^[N], choquardRieszKernel N α (x - y) * |W1p.value u y| ^ q *
          (|W1p.value u x| ^ (p - 1) * ‖W1p.gradient u x‖ *
            (ball (0 : ℝ^[N]) R).indicator 1 x)))
  have hdom_lhs_int : Integrable dom_lhs volume :=
    ((((integrable_prod_riesz_ball_gradient_of_weakSol hN hα₀ hαN hp hq hu hu2 hne
      R).integral_prod_left).const_mul q).add
      (((integrable_prod_riesz_ball_gradient_of_weakSol hN hα₀ hαN hq hp
        (isChoquardWeakSol_comm.mp hu) hu2 hne R).integral_prod_left).const_mul p)).const_mul R
  have hlim_lhs : Tendsto
      (fun k : ℕ ↦ ∫ x : ℝ^[N],
        (q * (∫ y : ℝ^[N], regRieszKernel N α (εseq k) (x - y) * |W1p.value u y| ^ p) *
            |W1p.value u x| ^ (q - 2) * W1p.value u x +
          p * (∫ y : ℝ^[N], regRieszKernel N α (εseq k) (x - y) * |W1p.value u y| ^ q) *
            |W1p.value u x| ^ (p - 2) * W1p.value u x) *
        (choquardVirialCutoff lam x * ⟪x, W1p.gradient u x⟫_ℝ))
      atTop
      (𝓝 (∫ x : ℝ^[N], choquardNonlinearity α p q (W1p.value u) x *
        (choquardVirialCutoff lam x * ⟪x, W1p.gradient u x⟫_ℝ))) := by
    refine tendsto_integral_of_dominated_convergence dom_lhs
      (fun k ↦ ((regularized_virial_single_term hN hα₀ hαN hp hq hu hu2 hne hlam
        (hε_pos k)).1.add (regularized_virial_single_term hN hα₀ hαN hq hp
        (isChoquardWeakSol_comm.mp hu) hu2 hne hlam (hε_pos k)).1).aestronglyMeasurable.congr
        (.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)) hdom_lhs_int (fun k ↦ ?_) ?_
    · filter_upwards [hae_slice_p, hae_slice_q] with x hsp hsq
      by_cases hx : 2 / lam ≤ ‖x‖
      · rw [choquardVirialCutoff_eq_zero_of_le_norm hlam hx, zero_mul, mul_zero, norm_zero]
        dsimp only [dom_lhs]
        have hnn : ∀ r s : ℝ, 0 ≤ ∫ y : ℝ^[N], choquardRieszKernel N α (x - y) *
            |W1p.value u y| ^ r * (|W1p.value u x| ^ s * ‖W1p.gradient u x‖ *
              (ball (0 : ℝ^[N]) R).indicator 1 x) := fun r s ↦ integral_nonneg fun y ↦
          mul_nonneg (mul_nonneg (choquardRieszKernel_nonneg hα₀ hαN _)
            (Real.rpow_nonneg (abs_nonneg _) _))
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (norm_nonneg _))
              (indicator_nonneg (fun _ _ ↦ zero_le_one) _))
        exact mul_nonneg hR.le (add_nonneg (mul_nonneg (by positivity) (hnn p (q - 1)))
          (mul_nonneg (by positivity) (hnn q (p - 1))))
      · push Not at hx
        have hxB : x ∈ ball (0 : ℝ^[N]) R := by rw [mem_ball_zero_iff]; dsimp only [R]; linarith
        have hcut_le : |choquardVirialCutoff lam x * ⟪x, W1p.gradient u x⟫_ℝ| ≤
            R * ‖W1p.gradient u x‖ := by
          rw [abs_mul, abs_of_nonneg (choquardVirialCutoff_nonneg lam x)]
          calc _ ≤ 1 * (‖x‖ * ‖W1p.gradient u x‖) :=
                mul_le_mul (choquardVirialCutoff_le_one lam x) (abs_real_inner_le_norm _ _)
                  (abs_nonneg _) zero_le_one
            _ ≤ R * ‖W1p.gradient u x‖ := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_right (hx.le.trans (by dsimp only [R]; linarith))
                  (norm_nonneg _)
        rw [Real.norm_eq_abs, abs_mul]
        calc _ ≤ (q * (∫ y, choquardRieszKernel N α (x - y) * |W1p.value u y| ^ p) *
                  |W1p.value u x| ^ (q - 1) +
                p * (∫ y, choquardRieszKernel N α (x - y) * |W1p.value u y| ^ q) *
                  |W1p.value u x| ^ (p - 1)) * (R * ‖W1p.gradient u x‖) := by
              refine mul_le_mul ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hcut_le
                (abs_nonneg _) (add_nonneg
                  (mul_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦
                    mul_nonneg (choquardRieszKernel_nonneg hα₀ hαN _)
                      (Real.rpow_nonneg (abs_nonneg _) _)))
                    (Real.rpow_nonneg (abs_nonneg _) _))
                  (mul_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦
                    mul_nonneg (choquardRieszKernel_nonneg hα₀ hαN _)
                      (Real.rpow_nonneg (abs_nonneg _) _)))
                    (Real.rpow_nonneg (abs_nonneg _) _)))
              · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < q),
                  abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc (_ * _)]
                exact mul_le_mul (mul_le_mul_of_nonneg_left
                  (abs_integral_regRiesz_le hN hα₀ hαN (hε_pos k).ne' u x (hsp hxB))
                  (by positivity)) (abs_rpow_sub_two_mul_abs_le _ q)
                  (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
                  (mul_nonneg (by positivity) (integral_nonneg fun _ ↦
                    mul_nonneg (choquardRieszKernel_nonneg hα₀ hαN _)
                      (Real.rpow_nonneg (abs_nonneg _) _)))
              · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < p),
                  abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc (_ * _)]
                exact mul_le_mul (mul_le_mul_of_nonneg_left
                  (abs_integral_regRiesz_le hN hα₀ hαN (hε_pos k).ne' u x (hsq hxB))
                  (by positivity)) (abs_rpow_sub_two_mul_abs_le _ p)
                  (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
                  (mul_nonneg (by positivity) (integral_nonneg fun _ ↦
                    mul_nonneg (choquardRieszKernel_nonneg hα₀ hαN _)
                      (Real.rpow_nonneg (abs_nonneg _) _)))
          _ = dom_lhs x := by
              dsimp only [dom_lhs]
              simp only [indicator_of_mem hxB, Pi.one_apply, mul_one, integral_mul_const]; ring
    · filter_upwards [hae_slice_p, hae_slice_q] with x hsp hsq
      by_cases hx : 2 / lam ≤ ‖x‖
      · simp [choquardVirialCutoff_eq_zero_of_le_norm hlam hx]
      · push Not at hx
        have hxB : x ∈ ball (0 : ℝ^[N]) R := by rw [mem_ball_zero_iff]; dsimp only [R]; linarith
        rw [choquardNonlinearity_def]
        exact (((((tendsto_const_nhds.mul
          (tendsto_integral_regRiesz hN hα₀ hαN hε_pos hε_lim u x (hsp hxB))).mul
          tendsto_const_nhds).mul tendsto_const_nhds).add
          (((tendsto_const_nhds.mul
          (tendsto_integral_regRiesz hN hα₀ hαN hε_pos hε_lim u x (hsq hxB))).mul
          tendsto_const_nhds).mul tendsto_const_nhds))).mul tendsto_const_nhds
  obtain ⟨C_vir, _, hC_vir, _⟩ := exists_virialKernelPair_bound N hα₀ hαN
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial ℝ^[N] := inferInstance
  have hlim_rhs : Tendsto
      (fun k : ℕ ↦ -∫ z : ℝ^[N] × ℝ^[N],
        virialKernelPair N α (εseq k) lam z * |W1p.value u z.2| ^ p * |W1p.value u z.1| ^ q)
      atTop
      (𝓝 (-∫ z : ℝ^[N] × ℝ^[N],
        virialLimitKernelPair N α lam z * |W1p.value u z.2| ^ p * |W1p.value u z.1| ^ q)) := by
    refine Tendsto.neg (tendsto_integral_of_dominated_convergence
      (fun z ↦ C_vir * (choquardRieszKernel N α (z.1 - z.2) *
        |W1p.value u z.2| ^ p * |W1p.value u z.1| ^ q))
      (fun k ↦ (((continuous_virialKernelPair N α (hε_pos k).ne').aestronglyMeasurable.mul
        (((aesm_val u).norm.aemeasurable.pow_const p).aestronglyMeasurable.comp_snd)).mul
        (((aesm_val u).norm.aemeasurable.pow_const q).aestronglyMeasurable.comp_fst)))
      ((integrable_prod_of_isChoquardWeakSol hα₀ hαN (by positivity) (by positivity)
        hu).const_mul C_vir) (fun k ↦ ?_) ?_)
    · filter_upwards [ae_fst_ne_snd_prod volume] with z hne_z
      exact abs_kernel_mul_rpow_le (hC_vir hlam (hε_pos k) z hne_z)
    · filter_upwards [ae_fst_ne_snd_prod volume] with z hne_z
      have hne_z' : z.1 - z.2 ≠ 0 := sub_ne_zero.mpr hne_z
      have hpow1 : Tendsto
          (fun k : ℕ ↦ (‖z.1 - z.2‖ ^ 2 + (εseq k) ^ 2) ^ ((α - (N : ℝ)) / 2 - 1))
          atTop (𝓝 (‖z.1 - z.2‖ ^ (α - (N : ℝ) - 2))) := by
        rw [show α - (N : ℝ) - 2 = 2 * ((α - (N : ℝ)) / 2 - 1) by ring]
        exact tendsto_rpow_sq_add_sq hne_z' hε_lim _
      have hker : Tendsto (fun k : ℕ ↦ regRieszKernel N α (εseq k) (z.1 - z.2))
          atTop (𝓝 (choquardRieszKernel N α (z.1 - z.2))) := by
        simp_rw [regRieszKernel_def]
        conv_rhs => rw [choquardRieszKernel_def, show α - (N : ℝ) = 2 * ((α - (N : ℝ)) / 2) by ring]
        exact tendsto_const_nhds.mul (tendsto_rpow_sq_add_sq hne_z' hε_lim ((α - (N : ℝ)) / 2))
      have heq_lim : virialLimitKernelPair N α lam z =
          (α - (N : ℝ)) * rieszNormConst N α * ‖z.1 - z.2‖ ^ (α - (N : ℝ) - 2) *
            (‖z.1 - z.2‖ ^ 2 * choquardVirialCutoff lam z.1 +
              ⟪z.1 - z.2, z.2⟫_ℝ *
                (choquardVirialCutoff lam z.1 - choquardVirialCutoff lam z.2)) +
          choquardRieszKernel N α (z.1 - z.2) *
            ((N : ℝ) * (choquardVirialCutoff lam z.1 + choquardVirialCutoff lam z.2) +
              ⟪z.1, ∇ (choquardVirialCutoff lam) z.1⟫_ℝ +
              ⟪z.2, ∇ (choquardVirialCutoff lam) z.2⟫_ℝ) := by
        rw [virialLimitKernelPair_def]; simp only [choquardRieszKernel_def]
        linear_combination ((α - (N : ℝ)) * rieszNormConst N α * choquardVirialCutoff lam z.1) *
          (rpow_sub_two_mul_sq (norm_pos_iff.mpr hne_z')).symm
      simp_rw [virialKernelPair_def]
      rw [heq_lim]
      exact (((((tendsto_const_nhds.mul hpow1).mul tendsto_const_nhds).add
        (hker.mul tendsto_const_nhds))).mul tendsto_const_nhds).mul tendsto_const_nhds
  exact tendsto_nhds_unique hlim_lhs
    (hlim_rhs.congr fun k ↦ (regularized_virial_symm_pair hN hα₀ hαN hp hq hu hu2 hne hlam
      (hε_pos k)).symm)

end Papers.arxiv_1706_00706
