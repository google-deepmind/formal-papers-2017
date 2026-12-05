module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Dehghan, Angelo B. Mingarelli,
   "Fractional Sturm-Liouville eigenvalue problems, II", arXiv:1712.09894 (v2),
   https://arxiv.org/abs/1712.09894, DOI: https://doi.org/10.3390/fractalfract6090487. Original
   paper copyright (c) 2017–2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1712_09894.FractionalSturmLiouville

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.List.TFAE
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Equivalent Volterra Equation (`Theorem 4.1`) and Fractional Dirichlet Problem (Section 6)

Formalizes `Theorem 4.1` (two-way equivalence between Equations (3.1) and (4.6), initial-value
limits Equations (4.8)–(4.9), and pointwise satisfaction of Equation (1.1)) and Section 6
(`A Dirichlet type problem`, Equations (6.1)–(6.3), `Remark 1`, `Remark 2`, and the exact spectral
characterization of eigenvalues) of Dehghan and Mingarelli, *Fractional Sturm-Liouville eigenvalue
problems, II* (`arXiv:1712.09894v2`).

## Main declarations

- `Papers.arxiv_1712_09894.isPrimaryVolterraSol_iff_isVolterraSLSol`,
  `Papers.arxiv_1712_09894.isVolterraSLSol_volterraSol`,
  `Papers.arxiv_1712_09894.leftRLIntegral_volterraSol_eq`,
  `Papers.arxiv_1712_09894.tendsto_leftRLIntegral_volterraSol_nhdsGT_zero`,
  `Papers.arxiv_1712_09894.leftRLDeriv_volterraSol_zero_eq`,
  `Papers.arxiv_1712_09894.tendsto_leftRLDeriv_volterraSol_zero_nhdsGT_zero`,
  `Papers.arxiv_1712_09894.absolutelyContinuousOnInterval_volterraSol_zero`,
  `Papers.arxiv_1712_09894.isFractionalSLAdmissible_volterraSol_zero`,
  `Papers.arxiv_1712_09894.isFractionalSLSol_volterraSol_zero`
- `Papers.arxiv_1712_09894.continuousOn_volterraSol_Icc_iff_tendsto_leftRLIntegral_zero`,
  `Papers.arxiv_1712_09894.exists_dirichlet_right_independence`,
  `Papers.arxiv_1712_09894.volterraKernel_eq_neg_div`,
  `Papers.arxiv_1712_09894.volterraRHS_eq_sub_integral`,
  `Papers.arxiv_1712_09894.volterraRHS_one_eq_classical`,
  `Papers.arxiv_1712_09894.tendsto_volterraKernel_nhdsLT_of_gt_half`,
  `Papers.arxiv_1712_09894.tendsto_volterraKernel_nhdsLT_half`,
  `Papers.arxiv_1712_09894.exists_norm_volterraKernel_le_div`,
  `Papers.arxiv_1712_09894.volterraSol_scale_zero`,
  `Papers.arxiv_1712_09894.isFractionalSLEigenvalue_iff_leftRLIntegral_one_eq_zero`

## Source correspondence

- `main.tex` (`arXiv:1712.09894v2`):
  - Theorem 4.1 (Equations (4.6)–(4.9) and Equation (1.1)):
    `isPrimaryVolterraSol_iff_isVolterraSLSol`, `isVolterraSLSol_volterraSol`,
    `leftRLIntegral_volterraSol_eq`, `tendsto_leftRLIntegral_volterraSol_nhdsGT_zero`,
    `leftRLDeriv_volterraSol_zero_eq`, `tendsto_leftRLDeriv_volterraSol_zero_nhdsGT_zero`,
    `absolutelyContinuousOnInterval_volterraSol_zero`,
    `isFractionalSLAdmissible_volterraSol_zero`, `isFractionalSLSol_volterraSol_zero`
  - Section 6 (Dirichlet continuity & boundary independence):
    `continuousOn_volterraSol_Icc_iff_tendsto_leftRLIntegral_zero`,
    `exists_dirichlet_right_independence`
  - Section 6 (Equations (6.1)–(6.3), `Remark 1`, `Remark 2`):
    `volterraKernel_eq_neg_div`, `volterraRHS_eq_sub_integral`, `volterraRHS_one_eq_classical`,
    `tendsto_volterraKernel_nhdsLT_of_gt_half`, `tendsto_volterraKernel_nhdsLT_half`,
    `exists_norm_volterraKernel_le_div`
  - Section 6 (exact spectral characterization):
    `isFractionalSLEigenvalue_iff_leftRLIntegral_one_eq_zero`
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_1712_09894

/-! ### Equivalence of the Primary and Mittag-Leffler Volterra Equations (`Theorem 4.1`) -/

/-- Local Mittag-Leffler uniform bound on $[0, 1]$. -/
private lemma exists_norm_ml_Icc {α : ℝ} (hα : 0 < α) (β lam : ℂ) :
    ∃ C > 0, ∀ u ∈ Icc (0 : ℝ) 1,
      ‖Complex.mittagLeffler ((2 * α : ℝ) : ℂ) β (-lam * ((u ^ (2 * α) : ℝ) : ℂ))‖ ≤ C := by
  have hcont : ContinuousOn (fun u : ℝ ↦
      Complex.mittagLeffler ((2 * α : ℝ) : ℂ) β (-lam * ((u ^ (2 * α) : ℝ) : ℂ))) (Icc 0 1) :=
    (Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
      (by simpa using hα) β).continuous.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by positivity))))
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  exact ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun u hu ↦ (hC₀ u hu).trans (le_max_left _ _)⟩

/-- `Theorem 4.1` (two-way equivalence between Equation (3.1) and Equation (4.6)): for
$1/2 < \alpha < 1$, $q \in L^\infty(0, 1)$, $\lambda, c_1, c_2 \in \mathbb{C}$, and
$y \in L^1(0, 1)$, $y$ satisfies the primary Volterra equation (Equation (3.1)) on $(0, 1]$
if and only if $y$ satisfies the Mittag-Leffler Volterra equation (Equation (4.6)) on $(0, 1]$. -/
theorem isPrimaryVolterraSol_iff_isVolterraSLSol {α Q : ℝ} {lam c₁ c₂ : ℂ} {q y : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (_hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q)
    (hy_int : IntegrableOn y (Ioo 0 1)) :
    IsPrimaryVolterraSol α lam c₁ c₂ q y ↔ IsVolterraSLSol α lam c₁ c₂ q y := by
  have hα0 : 0 < α := by linarith
  have h2α : 0 < 2 * α := by linarith
  have h2α1 : 0 < 2 * α - 1 := by linarith
  have hG2α : 0 < Real.Gamma (2 * α) := Real.Gamma_pos_of_pos h2α
  have hqy_int : IntegrableOn (fun s ↦ q s * y s) (Ioo 0 1) := by
    refine (hy_int.norm.const_mul Q).mono' (hq_meas.mul hy_int.1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hq_bdd s hs) (norm_nonneg _)
  let f₁ : ℝ → ℂ := fun t ↦ ((t ^ (α - 1) : ℝ) : ℂ) *
    Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (α : ℂ) (-lam * ((t ^ (2 * α) : ℝ) : ℂ))
  let f₂ : ℝ → ℂ := fun t ↦ ((t ^ α : ℝ) : ℂ) *
    Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ) (-lam * ((t ^ (2 * α) : ℝ) : ℂ))
  let v : ℝ → ℂ := volterraRHS α lam c₁ c₂ q y
  have hf₁_int : IntegrableOn f₁ (Ioo 0 1) := by
    obtain ⟨C, hC, hC_bd⟩ := exists_norm_ml_Icc hα0 (α : ℂ) lam
    have hr : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1)) (Ioo 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have hc : ContinuousOn f₁ (Ioo 0 1) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.rpow_const continuousOn_id fun s (hs : s ∈ Ioo 0 1) ↦ Or.inl hs.1.ne')).mul
        ((Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
          (by simpa using h2α) _).continuous.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
            (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr h2α.le))))
    refine (hr.const_mul C).mono' (hc.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    dsimp only [f₁]
    have hpow_nn : 0 ≤ s ^ (α - 1) := Real.rpow_nonneg hs.1.le _
    have hm := hC_bd s (Ioo_subset_Icc_self hs)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpow_nn]
    calc s ^ (α - 1) * _ ≤ s ^ (α - 1) * C := by gcongr
      _ = C * s ^ (α - 1) := mul_comm _ _
  have hf₂_int : IntegrableOn f₂ (Ioo 0 1) := by
    have hc : ContinuousOn f₂ (Icc 0 1) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le)).mul
        ((Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
          (by simpa using h2α) _).continuous.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
            (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr h2α.le))))
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hV_int : IntegrableOn (volterraConv α lam (fun s ↦ q s * y s)) (Ioo 0 1) :=
    (continuousOn_volterraConv hα_lo lam hqy_int).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hv_int : IntegrableOn v (Ioo 0 1) := by
    have heq : v = fun t ↦ c₁ * f₁ t + c₂ * f₂ t + volterraConv α lam (fun s ↦ q s * y s) t := by
      ext t; dsimp only [v]; rw [volterraRHS_def]
    rw [heq]
    exact ((hf₁_int.const_mul c₁).add (hf₂_int.const_mul c₂)).add hV_int
  have hrl_int : ∀ (g : ℝ → ℂ), IntegrableOn g (Ioo 0 1) → ∀ t ∈ Ioc (0 : ℝ) 1,
      RiemannLiouvilleIntegrable (2 * α) 0 g t := fun g hg t ht ↦ by
    have hsub : Ioo 0 t ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right ht.2
    rw [riemannLiouvilleIntegrable_iff]
    refine ((hg.mono_set hsub).norm.const_mul (Real.Gamma (2 * α))⁻¹).mono'
      ((((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun _ _ ↦ Or.inr h2α1.le).div_const _).aestronglyMeasurable measurableSet_Ioo).smul
        (hg.1.mono_measure (Measure.restrict_mono hsub le_rfl))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hpow : (t - s) ^ (2 * α - 1) ≤ 1 :=
      Real.rpow_le_one (sub_nonneg.mpr hs.2.le) (by linarith [ht.2, hs.1]) h2α1.le
    rw [norm_smul, Real.norm_of_nonneg (by
      have : 0 ≤ t - s := sub_nonneg.mpr hs.2.le; positivity), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (inv_nonneg.mpr hG2α.le) hpow) (norm_nonneg _)
  have hcmul : ∀ (c : ℂ) (g : ℝ → ℂ) (t : ℝ),
      riemannLiouvilleIntegral (2 * α) 0 (fun s ↦ c * g s) t =
        c * riemannLiouvilleIntegral (2 * α) 0 g t := fun c g t ↦ by
    rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      rw [Complex.real_smul, Complex.real_smul]; ring
  have hv_id : ∀ t ∈ Ioc (0 : ℝ) 1,
      v t + lam * leftRLIntegral (2 * α) 0 v t =
        picardY0 α c₁ c₂ t + leftRLIntegral (2 * α) 0 (fun s ↦ q s * y s) t := by
    intro t ht
    have hsplit : leftRLIntegral (2 * α) 0 v t =
        c₁ * riemannLiouvilleIntegral (2 * α) 0 f₁ t +
          c₂ * riemannLiouvilleIntegral (2 * α) 0 f₂ t +
          leftRLIntegral (2 * α) 0 (volterraConv α lam (fun s ↦ q s * y s)) t := by
      rw [leftRLIntegral_def, leftRLIntegral_def]
      have heq : v = ((fun s ↦ c₁ * f₁ s) + fun s ↦ c₂ * f₂ s) +
          volterraConv α lam (fun s ↦ q s * y s) := by
        ext s; simp [v, volterraRHS_def, f₁, f₂]
      rw [heq,
        riemannLiouvilleIntegral_add
          ((hrl_int _ (hf₁_int.const_mul c₁) t ht).add (hrl_int _ (hf₂_int.const_mul c₂) t ht))
          (hrl_int _ hV_int t ht),
        riemannLiouvilleIntegral_add
          (hrl_int _ (hf₁_int.const_mul c₁) t ht) (hrl_int _ (hf₂_int.const_mul c₂) t ht),
        hcmul, hcmul]
    have h1 : f₁ t + lam * riemannLiouvilleIntegral (2 * α) 0 f₁ t =
        ((t ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) := by
      have hrl := Complex.riemannLiouvilleIntegral_rpow_mul_mittagLeffler (ν := 2 * α) (α := 2 * α)
        (β := α) (-lam) h2α h2α hα0 ht.1
      have hsh := Complex.mul_mittagLeffler_add_left (α := ((2 * α : ℝ) : ℂ))
        (by simpa using h2α) (α : ℂ) (-lam * ((t ^ (2 * α) : ℝ) : ℂ))
      have hp : ((t ^ (α - 1) : ℝ) : ℂ) * ((t ^ (2 * α) : ℝ) : ℂ) =
          ((t ^ (α + 2 * α - 1) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add ht.1]; congr 2; ring
      have hG : Complex.Gamma (α : ℂ) = ((Real.Gamma α : ℝ) : ℂ) := Complex.Gamma_ofReal α
      rw [hrl, Complex.ofReal_div, ← hG, div_eq_mul_inv]
      dsimp only [f₁]
      rw [show ((2 * α : ℝ) : ℂ) + (α : ℂ) = ((α + 2 * α : ℝ) : ℂ) by push_cast; ring] at hsh
      linear_combination -((t ^ (α - 1) : ℝ) : ℂ) * hsh -
        lam * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 2 * α : ℝ) : ℂ)
          (-lam * ((t ^ (2 * α) : ℝ) : ℂ)) * hp
    have h2 : f₂ t + lam * riemannLiouvilleIntegral (2 * α) 0 f₂ t =
        ((t ^ α / Real.Gamma (α + 1) : ℝ) : ℂ) := by
      have hrl := Complex.riemannLiouvilleIntegral_rpow_mul_mittagLeffler (ν := 2 * α) (α := 2 * α)
        (β := α + 1) (-lam) h2α h2α (by linarith) ht.1
      have hsh := Complex.mul_mittagLeffler_add_left (α := ((2 * α : ℝ) : ℂ))
        (by simpa using h2α) ((α + 1 : ℝ) : ℂ) (-lam * ((t ^ (2 * α) : ℝ) : ℂ))
      have hp : ((t ^ α : ℝ) : ℂ) * ((t ^ (2 * α) : ℝ) : ℂ) =
          ((t ^ (α + 1 + 2 * α - 1) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add ht.1]; congr 2; ring
      have hG : Complex.Gamma ((α + 1 : ℝ) : ℂ) = ((Real.Gamma (α + 1) : ℝ) : ℂ) :=
        Complex.Gamma_ofReal (α + 1)
      have hf2_eq : riemannLiouvilleIntegral (2 * α) 0 f₂ t =
          (((t ^ (α + 1 + 2 * α - 1) : ℝ) : ℂ) *
            Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 + 2 * α : ℝ) : ℂ)
              (-lam * ((t ^ (2 * α) : ℝ) : ℂ))) := by
        simpa [f₂, show α + 1 - 1 = α by ring] using hrl
      rw [hf2_eq, Complex.ofReal_div, ← hG, div_eq_mul_inv]
      dsimp only [f₂]
      rw [show ((2 * α : ℝ) : ℂ) + ((α + 1 : ℝ) : ℂ) = ((α + 1 + 2 * α : ℝ) : ℂ) by
        push_cast; ring] at hsh
      linear_combination -((t ^ α : ℝ) : ℂ) * hsh -
        lam * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 + 2 * α : ℝ) : ℂ)
          (-lam * ((t ^ (2 * α) : ℝ) : ℂ)) * hp
    have h3 : volterraConv α lam (fun s ↦ q s * y s) t +
        lam * leftRLIntegral (2 * α) 0 (volterraConv α lam (fun s ↦ q s * y s)) t =
        leftRLIntegral (2 * α) 0 (fun s ↦ q s * y s) t := by
      have hconv := (leftRLIntegral_ml_conv (ν := 2 * α) (α := α) (β := 2 * α) h2α hα0 h2α
        (by linarith) ht.1 ht.2 lam hqy_int).2
      have hfun : volterraConv α lam (fun s ↦ q s * y s) = fun r : ℝ ↦ ∫ s in Ioo 0 r,
          (((r - s) ^ (2 * α - 1) : ℝ) : ℂ) *
            Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α : ℝ) : ℂ)
              (-lam * (((r - s) ^ (2 * α) : ℝ) : ℂ)) * (q s * y s) :=
        funext fun r ↦ by simp [volterraConv_def, volterraKernel_def]
      have hconv' : leftRLIntegral (2 * α) 0 (volterraConv α lam (fun s ↦ q s * y s)) t =
          ∫ s in Ioo 0 t, (((t - s) ^ (2 * α + 2 * α - 1) : ℝ) : ℂ) *
            Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α + 2 * α : ℝ) : ℂ)
              (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ)) * (q s * y s) := by
        rw [hfun]; exact hconv
      rw [hconv', volterraConv_def, leftRLIntegral_def, riemannLiouvilleIntegral_def,
        ← integral_const_mul]
      have hIntA : IntegrableOn (fun s ↦ volterraKernel α lam (t - s) * (q s * y s)) (Ioo 0 t) := by
        obtain ⟨C, hC, hC_bd⟩ := exists_norm_ml_Icc hα0 ((2 * α : ℝ) : ℂ) lam
        have hk_c : ContinuousOn (fun s ↦ volterraKernel α lam (t - s)) (Ioo 0 t) := by
          have hkf : (fun s ↦ volterraKernel α lam (t - s)) = fun s ↦
              (((t - s) ^ (2 * α - 1) : ℝ) : ℂ) *
                Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α : ℝ) : ℂ)
                  (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ)) :=
            funext fun s ↦ volterraKernel_def α lam (t - s)
          rw [hkf]
          exact (Complex.continuous_ofReal.comp_continuousOn
            ((continuousOn_const.sub continuousOn_id).rpow_const
              fun _ _ ↦ Or.inr h2α1.le)).mul
            ((Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
              (by simpa using h2α) _).continuous.comp_continuousOn
              (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
                ((continuousOn_const.sub continuousOn_id).rpow_const
                  fun _ _ ↦ Or.inr h2α.le))))
        refine ((hqy_int.mono_set (Ioo_subset_Ioo_right ht.2)).norm.const_mul C).mono'
          ((hk_c.aestronglyMeasurable measurableSet_Ioo).mul
            (hqy_int.1.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hpow_nn : 0 ≤ (t - s) ^ (2 * α - 1) := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
        rw [norm_mul, volterraKernel_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpow_nn]
        have hp : (t - s) ^ (2 * α - 1) ≤ 1 :=
          Real.rpow_le_one (sub_nonneg.mpr hs.2.le) (by linarith [ht.2, hs.1]) h2α1.le
        have hm := hC_bd (t - s) ⟨(sub_pos.mpr hs.2).le, by linarith [ht.2, hs.1]⟩
        calc (t - s) ^ (2 * α - 1) * _ * ‖q s * y s‖
            ≤ 1 * C * ‖q s * y s‖ := by gcongr
          _ = C * ‖q s * y s‖ := by ring
      have hIntB : IntegrableOn (fun s ↦ lam * ((((t - s) ^ (2 * α + 2 * α - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α + 2 * α : ℝ) : ℂ)
            (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ)) * (q s * y s))) (Ioo 0 t) := by
        obtain ⟨C, hC, hC_bd⟩ := exists_norm_ml_Icc hα0 ((2 * α + 2 * α : ℝ) : ℂ) lam
        have hk_c : ContinuousOn (fun s ↦ (((t - s) ^ (2 * α + 2 * α - 1) : ℝ) : ℂ) *
            Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α + 2 * α : ℝ) : ℂ)
              (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ))) (Ioo 0 t) :=
          (Complex.continuous_ofReal.comp_continuousOn
            ((continuousOn_const.sub continuousOn_id).rpow_const
              fun _ _ ↦ Or.inr (by linarith))).mul
            ((Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
              (by simpa using h2α) _).continuous.comp_continuousOn
              (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
                ((continuousOn_const.sub continuousOn_id).rpow_const
                  fun _ _ ↦ Or.inr h2α.le))))
        refine ((hqy_int.mono_set (Ioo_subset_Ioo_right ht.2)).norm.const_mul (‖lam‖ * C)).mono'
          (aestronglyMeasurable_const.mul ((hk_c.aestronglyMeasurable measurableSet_Ioo).mul
            (hqy_int.1.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)))) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hpow_nn : 0 ≤ (t - s) ^ (2 * α + 2 * α - 1) :=
          Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpow_nn]
        have hp : (t - s) ^ (2 * α + 2 * α - 1) ≤ 1 :=
          Real.rpow_le_one (sub_nonneg.mpr hs.2.le) (by linarith [ht.2, hs.1]) (by linarith)
        have hm := hC_bd (t - s) ⟨(sub_pos.mpr hs.2).le, by linarith [ht.2, hs.1]⟩
        calc ‖lam‖ * ((t - s) ^ (2 * α + 2 * α - 1) * _ * ‖q s * y s‖)
            ≤ ‖lam‖ * (1 * C * ‖q s * y s‖) := by gcongr
          _ = ‖lam‖ * C * ‖q s * y s‖ := by ring
      rw [← integral_add hIntA hIntB]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsh := Complex.mul_mittagLeffler_add_left (α := ((2 * α : ℝ) : ℂ))
        (by simpa using h2α) ((2 * α : ℝ) : ℂ) (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ))
      have hp : (((t - s) ^ (2 * α - 1) : ℝ) : ℂ) * (((t - s) ^ (2 * α) : ℝ) : ℂ) =
          (((t - s) ^ (2 * α + 2 * α - 1) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add (sub_pos.mpr hs.2)]; congr 2; ring
      have hG : Complex.Gamma ((2 * α : ℝ) : ℂ) = ((Real.Gamma (2 * α) : ℝ) : ℂ) :=
        Complex.Gamma_ofReal (2 * α)
      rw [show ((2 * α : ℝ) : ℂ) + ((2 * α : ℝ) : ℂ) = ((2 * α + 2 * α : ℝ) : ℂ) by
        push_cast; ring] at hsh
      rw [volterraKernel_def, Complex.real_smul, Complex.ofReal_div, ← hG, div_eq_mul_inv]
      linear_combination -(((t - s) ^ (2 * α - 1) : ℝ) : ℂ) * (q s * y s) * hsh -
        lam * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α + 2 * α : ℝ) : ℂ)
          (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ)) * (q s * y s) * hp
    rw [hsplit]
    have hv_def : v t = c₁ * f₁ t + c₂ * f₂ t + volterraConv α lam (fun s ↦ q s * y s) t :=
      volterraRHS_def α lam c₁ c₂ q y t
    rw [hv_def, picardY0_def]
    linear_combination c₁ * h1 + c₂ * h2 + h3
  constructor
  · intro hprim
    rw [isPrimaryVolterraSol_iff] at hprim
    rw [isVolterraSLSol_iff]
    have hdiff_prim : IsPrimaryVolterraSol α lam 0 0 0 (fun t ↦ y t - v t) := by
      rw [isPrimaryVolterraSol_iff]
      intro t ht
      have hp := hprim t ht
      rw [primaryVolterraRHS_def] at hp
      have hsplit_y : leftRLIntegral (2 * α) 0 (fun s ↦ (q s - lam) * y s) t =
          leftRLIntegral (2 * α) 0 (fun s ↦ q s * y s) t -
            lam * leftRLIntegral (2 * α) 0 y t := by
        rw [leftRLIntegral_def, leftRLIntegral_def, leftRLIntegral_def]
        have hcongr : riemannLiouvilleIntegral (2 * α) 0 (fun s ↦ (q s - lam) * y s) t =
            riemannLiouvilleIntegral (2 * α) 0 ((fun s ↦ q s * y s) - fun s ↦ lam * y s) t :=
          riemannLiouvilleIntegral_congr fun s _ ↦ by simp only [Pi.sub_apply]; ring
        rw [hcongr, riemannLiouvilleIntegral_sub (hrl_int _ hqy_int t ht)
          (hrl_int _ (hy_int.const_mul lam) t ht), hcmul]
      rw [hsplit_y] at hp
      have hvid := hv_id t ht
      rw [picardY0_def] at hvid
      rw [primaryVolterraRHS_def, zero_mul, zero_mul, add_zero, zero_add]
      have hsub_rl : leftRLIntegral (2 * α) 0 (fun s ↦ (0 - lam) * (y s - v s)) t =
          -lam * (leftRLIntegral (2 * α) 0 y t - leftRLIntegral (2 * α) 0 v t) := by
        rw [leftRLIntegral_def, leftRLIntegral_def, leftRLIntegral_def]
        have hcongr : riemannLiouvilleIntegral (2 * α) 0 (fun s ↦ (0 - lam) * (y s - v s)) t =
            riemannLiouvilleIntegral (2 * α) 0 (fun s ↦ (-lam) * (y s - v s)) t :=
          riemannLiouvilleIntegral_congr fun s _ ↦ by ring
        rw [hcongr, hcmul, show (fun s ↦ y s - v s) = y - v from rfl,
          riemannLiouvilleIntegral_sub (hrl_int _ hy_int t ht) (hrl_int _ hv_int t ht)]
      simp only [Pi.zero_apply]
      rw [hsub_rl]
      linear_combination hp - hvid
    have hzero_prim : IsPrimaryVolterraSol α lam 0 0 0 0 := by
      rw [isPrimaryVolterraSol_iff]
      intro t _
      simp [primaryVolterraRHS_def, leftRLIntegral_def, riemannLiouvilleIntegral_def]
    have heq := eqOn_of_isPrimaryVolterraSol (Q := 0) (q := 0) (lam := lam) (c₁ := 0) (c₂ := 0)
      hα_lo hα_hi le_rfl aestronglyMeasurable_const (fun _ _ ↦ by simp)
      (hy_int.sub hv_int) integrableOn_zero hdiff_prim hzero_prim
    intro t ht
    exact sub_eq_zero.mp (heq ht)
  · intro hvol
    rw [isVolterraSLSol_iff] at hvol
    rw [isPrimaryVolterraSol_iff]
    intro t ht
    have hvid := hv_id t ht
    have hcongr : leftRLIntegral (2 * α) 0 v t = leftRLIntegral (2 * α) 0 y t := by
      rw [leftRLIntegral_def, leftRLIntegral_def]
      exact riemannLiouvilleIntegral_congr fun s hs ↦ (hvol s ⟨hs.1, hs.2.le.trans ht.2⟩).symm
    have hvt : v t = y t := (hvol t ht).symm
    rw [hvt, hcongr, picardY0_def] at hvid
    have hsplit_y : leftRLIntegral (2 * α) 0 (fun s ↦ (q s - lam) * y s) t =
        leftRLIntegral (2 * α) 0 (fun s ↦ q s * y s) t -
          lam * leftRLIntegral (2 * α) 0 y t := by
      rw [leftRLIntegral_def, leftRLIntegral_def, leftRLIntegral_def]
      have hcongr' : riemannLiouvilleIntegral (2 * α) 0 (fun s ↦ (q s - lam) * y s) t =
          riemannLiouvilleIntegral (2 * α) 0 ((fun s ↦ q s * y s) - fun s ↦ lam * y s) t :=
        riemannLiouvilleIntegral_congr fun s _ ↦ by simp only [Pi.sub_apply]; ring
      rw [hcongr', riemannLiouvilleIntegral_sub (hrl_int _ hqy_int t ht)
        (hrl_int _ (hy_int.const_mul lam) t ht), hcmul]
    rw [primaryVolterraRHS_def, hsplit_y]
    linear_combination hvid

/-- `Theorem 4.1`: `volterraSol α lam c₁ c₂ q` satisfies the Mittag-Leffler Volterra integral
equation (Equation (4.6)) pointwise on $(0, 1]$. -/
theorem isVolterraSLSol_volterraSol {α Q : ℝ} {lam c₁ c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    IsVolterraSLSol α lam c₁ c₂ q (volterraSol α lam c₁ c₂ q) :=
  (isPrimaryVolterraSol_iff_isVolterraSLSol hα_lo hα_hi hQ hq_meas hq_bdd
    (integrableOn_volterraSol hα_lo hα_hi hQ hq_meas hq_bdd)).mp
    (isPrimaryVolterraSol_volterraSol hα_lo hα_hi hQ hq_meas hq_bdd)

/-! ### Initial-Value Limits and Classical ODE Verification (`Theorem 4.1`, Eqs. (4.8)–(4.9)) -/

private lemma integrableOn_mul_volterraSol {α Q : ℝ} {lam c₁ c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    IntegrableOn (fun s ↦ q s * volterraSol α lam c₁ c₂ q s) (Ioo 0 1) := by
  have hy_int := integrableOn_volterraSol (lam := lam) (c₁ := c₁) (c₂ := c₂)
    hα_lo hα_hi hQ hq_meas hq_bdd
  refine (hy_int.norm.const_mul Q).mono' (hq_meas.mul hy_int.1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hq_bdd s hs) (norm_nonneg _)

/-- `Theorem 4.1` (Equation (4.8), with corrected Mittag-Leffler index $E_{2\alpha, \alpha + 1}$):
for $1/2 < \alpha < 1$, $q \in L^\infty(0, 1)$, $c_1, c_2, \lambda \in \mathbb{C}$, and
$t \in (0, 1]$,
$$\mathcal{I}_{0^+}^{1 - \alpha} y(t) = c_1 E_{2\alpha, 1}(-\lambda t^{2\alpha}) +
  c_2 t E_{2\alpha, 2}(-\lambda t^{2\alpha}) +
  \int_0^t (t - s)^\alpha E_{2\alpha, \alpha + 1}(-\lambda (t - s)^{2\alpha}) q(s) y(s)\,ds.$$ -/
theorem leftRLIntegral_volterraSol_eq {α Q : ℝ} {lam c₁ c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    leftRLIntegral (1 - α) 0 (volterraSol α lam c₁ c₂ q) t =
      c₁ * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1 (-lam * ((t ^ (2 * α) : ℝ) : ℂ)) +
        c₂ * ((t : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2 (-lam * ((t ^ (2 * α) : ℝ) : ℂ))) +
        ∫ s in Ioo 0 t, (((t - s) ^ α : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
            (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ)) * (q s * volterraSol α lam c₁ c₂ q s) := by
  have hα0 : 0 < α := by linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα_hi
  have h2α : 0 < 2 * α := by linarith
  let y := volterraSol α lam c₁ c₂ q
  have hqy_int : IntegrableOn (fun s ↦ q s * y s) (Ioo 0 1) :=
    integrableOn_mul_volterraSol hα_lo hα_hi hQ hq_meas hq_bdd
  let f₁ : ℝ → ℂ := fun s ↦ ((s ^ (α - 1) : ℝ) : ℂ) *
    Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (α : ℂ) (-lam * ((s ^ (2 * α) : ℝ) : ℂ))
  let f₂ : ℝ → ℂ := fun s ↦ ((s ^ α : ℝ) : ℂ) *
    Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ) (-lam * ((s ^ (2 * α) : ℝ) : ℂ))
  have hvol := isVolterraSLSol_iff.mp
    (isVolterraSLSol_volterraSol (lam := lam) (c₁ := c₁) (c₂ := c₂) hα_lo hα_hi hQ hq_meas hq_bdd)
  have hcongr : leftRLIntegral (1 - α) 0 y t =
      riemannLiouvilleIntegral (1 - α) 0
        (((fun s ↦ c₁ * f₁ s) + fun s ↦ c₂ * f₂ s) +
          volterraConv α lam (fun s ↦ q s * y s)) t := by
    rw [leftRLIntegral_def]
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    have h := hvol s ⟨hs.1, hs.2.le.trans ht.2⟩
    simpa [y, volterraRHS_def, f₁, f₂] using h
  have hInt1 : RiemannLiouvilleIntegrable (1 - α) 0 (fun s ↦ c₁ * f₁ s) t := by
    obtain ⟨C, hC, hC_bd⟩ := exists_norm_ml_Icc hα0 (α : ℂ) lam
    have hbase := riemannLiouvilleIntegrable_sub_rpow h1α (by linarith : -1 < α - 1) 0 t
    rw [riemannLiouvilleIntegrable_iff] at hbase ⊢
    have hcont : ContinuousOn (fun s ↦ ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) •
        (c₁ * f₁ s)) (Ioo 0 t) :=
      (((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun s (hs : s ∈ Ioo 0 t) ↦ Or.inl (sub_pos.mpr hs.2).ne').div_const _).smul
        (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn
          (ContinuousOn.rpow_const continuousOn_id
            fun s (hs : s ∈ Ioo 0 t) ↦ Or.inl hs.1.ne')).mul
          ((Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
            (by simpa using h2α) _).continuous.comp_continuousOn
            (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
              (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr h2α.le)))))))
    refine (hbase.const_mul (‖c₁‖ * C)).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
    have h1 : 0 ≤ (t - s) ^ (1 - α - 1) / Real.Gamma (1 - α) :=
      div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hG.le
    have h2 : 0 ≤ s ^ (α - 1) := Real.rpow_nonneg hs.1.le _
    dsimp only [f₁]
    rw [norm_smul, Real.norm_of_nonneg h1, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg h2, smul_eq_mul, sub_zero]
    have hm := hC_bd s ⟨hs.1.le, hs.2.le.trans ht.2⟩
    calc (t - s) ^ (1 - α - 1) / Real.Gamma (1 - α) * (‖c₁‖ * (s ^ (α - 1) * _))
        ≤ (t - s) ^ (1 - α - 1) / Real.Gamma (1 - α) * (‖c₁‖ * (s ^ (α - 1) * C)) := by gcongr
      _ = ‖c₁‖ * C * ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α) * s ^ (α - 1)) := by ring
  have hInt2 : RiemannLiouvilleIntegrable (1 - α) 0 (fun s ↦ c₂ * f₂ s) t := by
    have hc : ContinuousOn (fun s ↦ c₂ * f₂ s) (Icc 0 t) :=
      continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le)).mul
        ((Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
          (by simpa using h2α) _).continuous.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
            (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr h2α.le)))))
    exact hc.riemannLiouvilleIntegrable h1α
  have hInt3 : RiemannLiouvilleIntegrable (1 - α) 0 (volterraConv α lam (fun s ↦ q s * y s)) t :=
    ((continuousOn_volterraConv hα_lo lam hqy_int).mono
      (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable h1α
  have hcmul : ∀ (c : ℂ) (g : ℝ → ℂ),
      riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ c * g s) t =
        c * riemannLiouvilleIntegral (1 - α) 0 g t := fun c g ↦ by
    rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      rw [Complex.real_smul, Complex.real_smul]; ring
  rw [hcongr, riemannLiouvilleIntegral_add (hInt1.add hInt2) hInt3,
    riemannLiouvilleIntegral_add hInt1 hInt2, hcmul, hcmul,
    ← leftRLIntegral_def, ← leftRLIntegral_def, ← leftRLIntegral_def,
    leftRLIntegral_fund1 hα0 hα_hi lam ht.1, leftRLIntegral_fund2 hα0 hα_hi lam ht.1,
    leftRLIntegral_volterraConv hα_lo hα_hi ht.1 ht.2 lam hqy_int]

/-- `Theorem 4.1` (initial-value limit at $t = 0^+$, Equation (4.8)): for all
$c_1, c_2, \lambda \in \mathbb{C}$ and $q \in L^\infty(0, 1)$,
$$\lim_{t \to 0^+} \mathcal{I}_{0^+}^{1 - \alpha} y(t) = c_1.$$ -/
theorem tendsto_leftRLIntegral_volterraSol_nhdsGT_zero {α Q : ℝ} {lam c₁ c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    Tendsto (leftRLIntegral (1 - α) 0 (volterraSol α lam c₁ c₂ q)) (𝓝[>] 0) (𝓝 c₁) := by
  have hα0 : 0 < α := by linarith
  have h2α : 0 < 2 * α := by linarith
  let y := volterraSol α lam c₁ c₂ q
  have hqy_int : IntegrableOn (fun s ↦ q s * y s) (Ioo 0 1) :=
    integrableOn_mul_volterraSol hα_lo hα_hi hQ hq_meas hq_bdd
  have h1 : Tendsto (fun t : ℝ ↦
      c₁ * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1 (-lam * ((t ^ (2 * α) : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 c₁) := by
    have hc : Continuous (fun t : ℝ ↦
        c₁ * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1 (-lam * ((t ^ (2 * α) : ℝ) : ℂ))) :=
      continuous_const.mul ((Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
        (by simpa using h2α) 1).continuous.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.rpow_const fun _ ↦ Or.inr h2α.le))))
    have h0 : c₁ * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1
        (-lam * (((0 : ℝ) ^ (2 * α) : ℝ) : ℂ)) = c₁ := by
      simp [Real.zero_rpow h2α.ne']
    simpa only [h0] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h2 : Tendsto (fun t : ℝ ↦
      c₂ * ((t : ℂ) * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2
        (-lam * ((t ^ (2 * α) : ℝ) : ℂ)))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦
        c₂ * ((t : ℂ) * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2
          (-lam * ((t ^ (2 * α) : ℝ) : ℂ)))) :=
      continuous_const.mul (Complex.continuous_ofReal.mul
        ((Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
          (by simpa using h2α) 2).continuous.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_id.rpow_const fun _ ↦ Or.inr h2α.le)))))
    have h0 : c₂ * (((0 : ℝ) : ℂ) * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2
        (-lam * (((0 : ℝ) ^ (2 * α) : ℝ) : ℂ))) = 0 := by simp
    simpa only [h0] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h3 : Tendsto (fun t : ℝ ↦ ∫ s in Ioo 0 t, (((t - s) ^ α : ℝ) : ℂ) *
      Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
        (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ)) * (q s * y s)) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨C, hC, hC_bd⟩ := exists_norm_ml_Icc hα0 ((α + 1 : ℝ) : ℂ) lam
    let I0 : ℝ := ∫ s in Ioo (0 : ℝ) 1, ‖q s * y s‖
    have hpow0 : Tendsto (fun t : ℝ ↦ C * I0 * t ^ α) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ C * I0 * t ^ α) :=
        continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le)
      simpa [Real.zero_rpow hα0.ne'] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine squeeze_zero_norm' ?_ hpow0
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hsub : Ioo 0 t ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right ht.2.le
    have hdom : IntegrableOn (fun s ↦ C * t ^ α * ‖q s * y s‖) (Ioo 0 t) :=
      (hqy_int.mono_set hsub).norm.const_mul (C * t ^ α)
    have hle : ‖∫ s in Ioo 0 t, (((t - s) ^ α : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
            (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ)) * (q s * y s)‖ ≤
        ∫ s in Ioo 0 t, C * t ^ α * ‖q s * y s‖ := by
      refine norm_integral_le_of_norm_le hdom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hpow_nn : 0 ≤ (t - s) ^ α := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpow_nn]
      have hts : (t - s) ^ α ≤ t ^ α :=
        Real.rpow_le_rpow (sub_nonneg.mpr hs.2.le) (by linarith [hs.1]) hα0.le
      have hml := hC_bd (t - s) ⟨(sub_pos.mpr hs.2).le, by linarith [ht.2, hs.1]⟩
      have htα_nn : 0 ≤ t ^ α := Real.rpow_nonneg ht.1.le _
      calc (t - s) ^ α * _ * ‖q s * y s‖
          ≤ t ^ α * C * ‖q s * y s‖ := by gcongr
        _ = C * t ^ α * ‖q s * y s‖ := by ring
    rw [integral_const_mul] at hle
    have hmono : (∫ s in Ioo 0 t, ‖q s * y s‖) ≤ I0 :=
      setIntegral_mono_set hqy_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (ae_of_all _ fun _ hs ↦ hsub hs)
    have htα : 0 ≤ t ^ α := Real.rpow_nonneg ht.1.le _
    calc _ ≤ C * t ^ α * ∫ s in Ioo 0 t, ‖q s * y s‖ := hle
      _ ≤ C * t ^ α * I0 := mul_le_mul_of_nonneg_left hmono (mul_nonneg hC.le htα)
      _ = C * I0 * t ^ α := by ring
  have hsum : Tendsto (fun t : ℝ ↦
      c₁ * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1 (-lam * ((t ^ (2 * α) : ℝ) : ℂ)) +
        c₂ * ((t : ℂ) * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2
          (-lam * ((t ^ (2 * α) : ℝ) : ℂ))) +
        ∫ s in Ioo 0 t, (((t - s) ^ α : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
            (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ)) * (q s * y s)) (𝓝[>] 0) (𝓝 c₁) := by
    simpa only [add_zero] using (h1.add h2).add h3
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact (leftRLIntegral_volterraSol_eq hα_lo hα_hi hQ hq_meas hq_bdd ⟨ht.1, ht.2.le⟩).symm

/-- `Theorem 4.1` (Equation (4.9) for $c_1 = 0$): for $1/2 < \alpha < 1$, $q \in L^\infty(0, 1)$,
$c_2, \lambda \in \mathbb{C}$, and $t \in (0, 1)$,
$$\mathcal{D}_{0^+}^\alpha y(t) = c_2 E_{2\alpha, 1}(-\lambda t^{2\alpha}) +
  \int_0^t (t - s)^{\alpha - 1} E_{2\alpha, \alpha}(-\lambda (t - s)^{2\alpha}) q(s) y(s)\,ds.$$ -/
theorem leftRLDeriv_volterraSol_zero_eq {α Q : ℝ} {lam c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    leftRLDeriv 1 α 0 (volterraSol α lam 0 c₂ q) t =
      c₂ * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1 (-lam * ((t ^ (2 * α) : ℝ) : ℂ)) +
        volterraConvStep1 α lam (fun s ↦ q s * volterraSol α lam 0 c₂ q s) t := by
  have h2α : 0 < 2 * α := by linarith
  let y := volterraSol α lam 0 c₂ q
  have hqy_int : IntegrableOn (fun s ↦ q s * y s) (Ioo 0 1) :=
    integrableOn_mul_volterraSol hα_lo hα_hi hQ hq_meas hq_bdd
  let M₀ : ℝ := ‖c₂‖ * Real.mittagLeffler (2 * α) (α + 1) (Q + ‖lam‖)
  have hM₀_nn : 0 ≤ M₀ := by
    dsimp [M₀]; refine mul_nonneg (norm_nonneg _) ?_
    rw [← (Real.hasSum_mittagLeffler h2α (α + 1) (Q + ‖lam‖)).tsum_eq]
    exact tsum_nonneg fun n ↦ div_nonneg (pow_nonneg (by positivity) n)
      (Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).le
  have hqy_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s * y s‖ ≤ Q * M₀ := fun s hs ↦ by
    rw [norm_mul]
    exact mul_le_mul (hq_bdd s hs)
      (norm_volterraSol_zero_le_apriori (c₂ := c₂) hα_lo hα_hi hQ hq_meas hq_bdd le_rfl
        (Ioo_subset_Icc_self hs)) (norm_nonneg _) hQ
  have hW_cont : ContinuousOn (volterraConvStep1 α lam (fun s ↦ q s * y s)) (Icc 0 1) :=
    continuousOn_volterraConvStep1 hα_lo hα_hi (mul_nonneg hQ hM₀_nn) lam hqy_int.1 hqy_bdd
  have hd1 : HasDerivAt (fun r : ℝ ↦
      c₂ * ((r : ℂ) * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2
        (-lam * ((r ^ (2 * α) : ℝ) : ℂ))))
      (c₂ * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1 (-lam * ((t ^ (2 * α) : ℝ) : ℂ))) t := by
    have hp := (Complex.hasDerivAt_rpow_mul_prabhakar h2α 2 1 (-lam) ht.1).const_mul c₂
    have heq : (fun r : ℝ ↦ c₂ * (((r ^ ((2 : ℝ) - 1) : ℝ) : ℂ) *
        Complex.prabhakar ((2 * α : ℝ) : ℂ) ((2 : ℝ) : ℂ) (1 : ℝ)
          (-lam * ((r ^ (2 * α) : ℝ) : ℂ)))) =
        fun r : ℝ ↦ c₂ * ((r : ℂ) * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2
          (-lam * ((r ^ (2 * α) : ℝ) : ℂ))) := by
      ext r; simp [Complex.prabhakar_one_gamma, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    rw [heq] at hp
    simpa [Complex.prabhakar_one_gamma, show (2 : ℝ) - 2 = 0 by norm_num,
      show (2 : ℂ) - 1 = 1 by norm_num] using hp
  have hd2 : HasDerivAt (fun r : ℝ ↦
        ∫ u in (0 : ℝ)..r, volterraConvStep1 α lam (fun s ↦ q s * y s) u)
      (volterraConvStep1 α lam (fun s ↦ q s * y s) t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((hW_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ⟨Ioo 0 1, Ioo_mem_nhds ht.1 ht.2,
        (hW_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      (hW_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hev : riemannLiouvilleIntegral (1 - α) 0 y =ᶠ[𝓝 t]
      fun r : ℝ ↦ c₂ * ((r : ℂ) * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2
        (-lam * ((r ^ (2 * α) : ℝ) : ℂ))) +
        ∫ u in (0 : ℝ)..r, volterraConvStep1 α lam (fun s ↦ q s * y s) u := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    have h := leftRLIntegral_volterraSol_eq (lam := lam) (c₁ := 0) (c₂ := c₂) hα_lo hα_hi hQ
      hq_meas hq_bdd ⟨hr.1, hr.2.le⟩
    rw [zero_mul, zero_add, leftRLIntegral_def,
      ← integral_volterraConvStep1_eq hα_lo hα_hi hr.1 hr.2.le lam hqy_int] at h
    exact h
  rw [leftRLDeriv_one_eq, riemannLiouvilleDeriv_def, hev.deriv_eq]
  exact (hd1.add hd2).deriv

/-- `Theorem 4.1` (initial-value limit at $t = 0^+$, Equation (4.9)): for $c_1 = 0$,
$$\lim_{t \to 0^+} \mathcal{D}_{0^+}^\alpha y(t) = c_2.$$ -/
theorem tendsto_leftRLDeriv_volterraSol_zero_nhdsGT_zero {α Q : ℝ} {lam c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    Tendsto (leftRLDeriv 1 α 0 (volterraSol α lam 0 c₂ q)) (𝓝[>] 0) (𝓝 c₂) := by
  have h2α : 0 < 2 * α := by linarith
  let y := volterraSol α lam 0 c₂ q
  have hqy_int : IntegrableOn (fun s ↦ q s * y s) (Ioo 0 1) :=
    integrableOn_mul_volterraSol hα_lo hα_hi hQ hq_meas hq_bdd
  let M₀ : ℝ := ‖c₂‖ * Real.mittagLeffler (2 * α) (α + 1) (Q + ‖lam‖)
  have hM₀_nn : 0 ≤ M₀ := by
    dsimp [M₀]; refine mul_nonneg (norm_nonneg _) ?_
    rw [← (Real.hasSum_mittagLeffler h2α (α + 1) (Q + ‖lam‖)).tsum_eq]
    exact tsum_nonneg fun n ↦ div_nonneg (pow_nonneg (by positivity) n)
      (Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).le
  have hqy_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s * y s‖ ≤ Q * M₀ := fun s hs ↦ by
    rw [norm_mul]
    exact mul_le_mul (hq_bdd s hs)
      (norm_volterraSol_zero_le_apriori (c₂ := c₂) hα_lo hα_hi hQ hq_meas hq_bdd le_rfl
        (Ioo_subset_Icc_self hs)) (norm_nonneg _) hQ
  have hW_cont : ContinuousOn (volterraConvStep1 α lam (fun s ↦ q s * y s)) (Icc 0 1) :=
    continuousOn_volterraConvStep1 hα_lo hα_hi (mul_nonneg hQ hM₀_nn) lam hqy_int.1 hqy_bdd
  have h1 : Tendsto (fun t : ℝ ↦
      c₂ * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1 (-lam * ((t ^ (2 * α) : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 c₂) := by
    have hc : Continuous (fun t : ℝ ↦
        c₂ * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1 (-lam * ((t ^ (2 * α) : ℝ) : ℂ))) :=
      continuous_const.mul ((Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
        (by simpa using h2α) 1).continuous.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.rpow_const fun _ ↦ Or.inr h2α.le))))
    have h0 : c₂ * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1
        (-lam * (((0 : ℝ) ^ (2 * α) : ℝ) : ℂ)) = c₂ := by simp [Real.zero_rpow h2α.ne']
    simpa only [h0] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h2 : Tendsto (volterraConvStep1 α lam (fun s ↦ q s * y s)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : volterraConvStep1 α lam (fun s ↦ q s * y s) 0 = 0 := by simp [volterraConvStep1_def]
    have hlim := (hW_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left
      (nhdsWithin_mono 0 (show Ioo (0 : ℝ) 1 ⊆ Icc 0 1 from Ioo_subset_Icc_self))
    rw [h0] at hlim
    exact hlim.mono_left (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT zero_lt_one))
  have hsum : Tendsto (fun t : ℝ ↦
      c₂ * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1 (-lam * ((t ^ (2 * α) : ℝ) : ℂ)) +
        volterraConvStep1 α lam (fun s ↦ q s * y s) t) (𝓝[>] 0) (𝓝 c₂) := by
    simpa only [add_zero] using h1.add h2
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact (leftRLDeriv_volterraSol_zero_eq hα_lo hα_hi hQ hq_meas hq_bdd ht).symm

/-- Absolute continuity on $[0, 1]$ of the continuous solution `volterraSol α lam 0 c₂ q`
for any $q \in L^\infty(0, 1)$. -/
theorem absolutelyContinuousOnInterval_volterraSol_zero {α Q : ℝ} {lam c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    AbsolutelyContinuousOnInterval (volterraSol α lam 0 c₂ q) 0 1 := by
  have hα0 : 0 < α := by linarith
  have h2α1 : 0 < 2 * α - 1 := by linarith
  let y := volterraSol α lam 0 c₂ q
  have hy_int : IntegrableOn y (Ioo 0 1) :=
    integrableOn_volterraSol hα_lo hα_hi hQ hq_meas hq_bdd
  have hqy_int : IntegrableOn (fun s ↦ (q s - lam) * y s) (Ioo 0 1) := by
    refine (hy_int.norm.const_mul (Q + ‖lam‖)).mono'
      ((hq_meas.sub aestronglyMeasurable_const).mul hy_int.1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hq_bdd s hs) le_rfl))
      (norm_nonneg _)
  have h1_ac : AbsolutelyContinuousOnInterval
      (fun t : ℝ ↦ c₂ * ((t ^ α / Real.Gamma (α + 1) : ℝ) : ℂ)) 0 1 := by
    have hcont : ContinuousOn (fun t : ℝ ↦ c₂ * ((t ^ α / Real.Gamma (α + 1) : ℝ) : ℂ))
        (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        ((ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le).div_const _))
    have hder : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt
        (fun s : ℝ ↦ c₂ * ((s ^ α / Real.Gamma (α + 1) : ℝ) : ℂ))
        (c₂ * ((t ^ (α - 1) / Real.Gamma α : ℝ) : ℂ)) t := fun t ht ↦ by
      have hd := (Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.1.ne')).div_const
        (Real.Gamma (α + 1))
      have hG : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one hα0.ne'
      have hd' : HasDerivAt (fun s : ℝ ↦ s ^ α / Real.Gamma (α + 1))
          (t ^ (α - 1) / Real.Gamma α) t := by
        refine hd.congr_deriv ?_
        rw [hG, mul_div_mul_left _ _ hα0.ne']
      exact (hd'.ofReal_comp).const_mul c₂
    have hii : IntervalIntegrable (fun t : ℝ ↦ c₂ * ((t ^ (α - 1) / Real.Gamma α : ℝ) : ℂ))
        volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      have hr : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1)) (Ioo 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      exact ((hr.div_const (Real.Gamma α)).ofReal).const_mul c₂
    exact hcont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
      (fun t ht ↦ hder t (by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using ht.1))
      hii
  have h2_int : IntervalIntegrable (riemannLiouvilleIntegral (2 * α - 1) 0
      (fun s ↦ (q s - lam) * y s)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have h2α : 0 < 2 * α := by linarith
    have hG2α1 : 0 < Real.Gamma (2 * α - 1) := Real.Gamma_pos_of_pos h2α1
    have hM0_nn : 0 ≤ ‖c₂‖ * Real.mittagLeffler (2 * α) (α + 1) (Q + ‖lam‖) := by
      refine mul_nonneg (norm_nonneg _) ?_
      rw [← (Real.hasSum_mittagLeffler h2α (α + 1) (Q + ‖lam‖)).tsum_eq]
      exact tsum_nonneg fun n ↦ div_nonneg (pow_nonneg (by positivity) n)
        (Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).le
    let B : ℝ := (Q + ‖lam‖) * (‖c₂‖ * Real.mittagLeffler (2 * α) (α + 1) (Q + ‖lam‖))
    have hB_nn : 0 ≤ B := mul_nonneg (by positivity) hM0_nn
    have hqy_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖(q s - lam) * y s‖ ≤ B := fun s hs ↦ by
      rw [norm_mul]
      exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hq_bdd s hs) le_rfl))
        (norm_volterraSol_zero_le_apriori (c₂ := c₂) hα_lo hα_hi hQ hq_meas hq_bdd le_rfl
          (Ioo_subset_Icc_self hs)) (norm_nonneg _) (by positivity)
    let μ : Measure ℝ := volume.restrict (Ioo 0 1)
    have hK_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        if p.2 < p.1 then ((p.1 - p.2) ^ (2 * α - 1 - 1) / Real.Gamma (2 * α - 1)) •
          ((q p.2 - lam) * y p.2) else 0) (μ.prod μ) :=
      ((((measurable_fst.sub measurable_snd).pow_const (2 * α - 1 - 1)).div_const
        (Real.Gamma (2 * α - 1))).aestronglyMeasurable.smul hqy_int.1.comp_snd).indicator
        (isOpen_lt continuous_snd continuous_fst).measurableSet
        |>.congr (Eventually.of_forall fun p ↦ by by_cases h0 : p.2 < p.1 <;> simp [h0])
    have hmeas : AEStronglyMeasurable (riemannLiouvilleIntegral (2 * α - 1) 0
        (fun s ↦ (q s - lam) * y s)) μ := by
      refine hK_meas.integral_prod_right'.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [riemannLiouvilleIntegral_def, ← integral_indicator measurableSet_Ioo,
        ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Ioo 0 t
      · simp [hs, show s ∈ Ioo 0 1 from ⟨hs.1, hs.2.trans ht.2⟩, hs.2]
      · by_cases hs1 : s ∈ Ioo 0 1
        · have hnot : ¬ s < t := fun hst ↦ hs ⟨hs1.1, hst⟩
          simp [hs, hs1, hnot]
        · simp [hs, hs1]
    refine (integrableOn_const (C := B / Real.Gamma (2 * α))
      (hs := measure_Ioo_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [riemannLiouvilleIntegral_def]
    have hdom : IntegrableOn (fun s : ℝ ↦ ((t - s) ^ (2 * α - 1 - 1) / Real.Gamma (2 * α - 1)) * B)
        (Ioo 0 t) := ((Real.integrableOn_sub_rpow_Ioo h2α1 t).div_const _).mul_const B
    refine (norm_integral_le_of_norm_le hdom ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hpow_nn : 0 ≤ (t - s) ^ (2 * α - 1 - 1) := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpow_nn hG2α1.le)]
      exact mul_le_mul_of_nonneg_left (hqy_bdd s ⟨hs.1, hs.2.trans ht.2⟩)
        (div_nonneg hpow_nn hG2α1.le)
    · rw [integral_mul_const, integral_div, Real.integral_sub_rpow_Ioo h2α1 ht.1.le]
      have hGrel : Real.Gamma (2 * α) = (2 * α - 1) * Real.Gamma (2 * α - 1) := by
        simpa [show (2 * α - 1) + 1 = 2 * α by ring] using Real.Gamma_add_one h2α1.ne'
      have hpow : t ^ (2 * α - 1) ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le h2α1.le
      have heq : t ^ (2 * α - 1) / (2 * α - 1) / Real.Gamma (2 * α - 1) * B =
          t ^ (2 * α - 1) * (B / Real.Gamma (2 * α)) := by
        rw [hGrel]; field_simp [h2α1.ne', hG2α1.ne']
      rw [heq]
      exact mul_le_of_le_one_left (div_nonneg hB_nn (Real.Gamma_pos_of_pos h2α).le) hpow
  have h2_ac : AbsolutelyContinuousOnInterval
      (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, riemannLiouvilleIntegral (2 * α - 1) 0
        (fun s ↦ (q s - lam) * y s) u) 0 1 :=
    h2_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  refine (h1_ac.add h2_ac).congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [y, volterraSol_zero_c1_zero hα0, Real.zero_rpow hα0.ne']
  · have hp := isPrimaryVolterraSol_iff.mp
      (isPrimaryVolterraSol_volterraSol (lam := lam) (c₁ := 0) (c₂ := c₂)
        hα_lo hα_hi hQ hq_meas hq_bdd) t ⟨ht0, ht.2⟩
    rw [primaryVolterraRHS_def, zero_mul, zero_add] at hp
    have hsemi : leftRLIntegral (2 * α) 0 (fun s ↦ (q s - lam) * y s) t =
        ∫ u in (0 : ℝ)..t, riemannLiouvilleIntegral (2 * α - 1) 0
          (fun s ↦ (q s - lam) * y s) u := by
      rw [leftRLIntegral_def, show (2 * α : ℝ) = 1 + (2 * α - 1) by ring,
        ← riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn one_pos h2α1
          (by linarith) ht0.le (hqy_int.mono_set (Ioo_subset_Ioo_right ht.2)),
        riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht0.le]
      simp only [show 1 + (2 * α - 1) - 1 = 2 * α - 1 by ring]
    simpa [y, Pi.add_apply, hsemi] using hp.symm

/-- Helper extracting `AEStronglyMeasurable` and a uniform $L^\infty$ bound from an
absolutely continuous potential $q \in AC[0, 1]$. -/
private lemma exists_bdd_of_ac {q : ℝ → ℂ} (hq_ac : AbsolutelyContinuousOnInterval q 0 1) :
    AEStronglyMeasurable q (volume.restrict (Ioo 0 1)) ∧
      ∃ Q ≥ 0, ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q := by
  have hqc : ContinuousOn q (Icc 0 1) := by simpa [uIcc_of_le zero_le_one] using hq_ac.continuousOn
  obtain ⟨Q₀, hQ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hqc
  exact ⟨(hqc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo,
    max Q₀ 0, le_max_right _ _, fun s hs ↦ (hQ₀ s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _)⟩

/-- `Theorem 4.1` (classical admissibility): for $1/2 < \alpha < 1$ and $q \in AC[0, 1]$,
the continuous Volterra solution `volterraSol α lam 0 c₂ q` belongs to the classical
fractional Sturm-Liouville domain `IsFractionalSLAdmissible α`. -/
theorem isFractionalSLAdmissible_volterraSol_zero {α : ℝ} {lam c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hq_ac : AbsolutelyContinuousOnInterval q 0 1) :
    IsFractionalSLAdmissible α (volterraSol α lam 0 c₂ q) := by
  have hα0 : 0 < α := by linarith
  have h2α : 0 < 2 * α := by linarith
  obtain ⟨hq_meas, Q, hQ, hq_bdd⟩ := exists_bdd_of_ac hq_ac
  let y := volterraSol α lam 0 c₂ q
  have hy_cont : ContinuousOn y (Icc 0 1) :=
    (continuousOn_volterraSol_Icc_iff hα_lo hα_hi hQ hq_meas hq_bdd).mpr rfl
  have hy_ac : AbsolutelyContinuousOnInterval y 0 1 :=
    absolutelyContinuousOnInterval_volterraSol_zero hα_lo hα_hi hQ hq_meas hq_bdd
  have hqy_ac : AbsolutelyContinuousOnInterval (fun s ↦ q s * y s) 0 1 := by
    have hmul : ContDiff ℝ 1 (fun p : ℂ × ℂ ↦ p.1 * p.2) := contDiff_mul
    exact (AbsolutelyContinuousOnInterval.prodMk hq_ac hy_ac).comp_of_contDiffAt
      (φ := fun p : ℂ × ℂ ↦ p.1 * p.2) (fun _ _ ↦ hmul.contDiffAt)
  have hqy_0 : q 0 * y 0 = 0 := by simp [y, volterraSol_zero_c1_zero hα0]
  have hqy_cont : ContinuousOn (fun s ↦ q s * y s) (Icc 0 1) := by
    simpa [uIcc_of_le zero_le_one] using hqy_ac.continuousOn
  have hqy_int : IntegrableOn (fun s ↦ q s * y s) (Ioo 0 1) :=
    hqy_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hI1_ac : AbsolutelyContinuousOnInterval (leftRLIntegral (1 - α) 0 y) 0 1 := by
    have hA_ac : AbsolutelyContinuousOnInterval
        (fun r : ℝ ↦ c₂ * ((r : ℂ) * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2
          (-lam * ((r ^ (2 * α) : ℝ) : ℂ)))) 0 1 := by
      have hc : ContinuousOn (fun r : ℝ ↦ c₂ * ((r : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2 (-lam * ((r ^ (2 * α) : ℝ) : ℂ))))
          (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
          ((Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
            (by simpa using h2α) 2).continuous.comp_continuousOn
            (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
              (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr h2α.le)))))
      have hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt
          (fun u : ℝ ↦ c₂ * ((u : ℂ) * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2
            (-lam * ((u ^ (2 * α) : ℝ) : ℂ))))
          (c₂ * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1
            (-lam * ((r ^ (2 * α) : ℝ) : ℂ))) r := fun r hr ↦ by
        have hp := (Complex.hasDerivAt_rpow_mul_prabhakar h2α 2 1 (-lam) hr.1).const_mul c₂
        have heq : (fun u : ℝ ↦ c₂ * (((u ^ ((2 : ℝ) - 1) : ℝ) : ℂ) *
            Complex.prabhakar ((2 * α : ℝ) : ℂ) ((2 : ℝ) : ℂ) (1 : ℝ)
              (-lam * ((u ^ (2 * α) : ℝ) : ℂ)))) =
            fun u : ℝ ↦ c₂ * ((u : ℂ) * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2
              (-lam * ((u ^ (2 * α) : ℝ) : ℂ))) := by
          ext u; simp [Complex.prabhakar_one_gamma, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
        rw [heq] at hp
        simpa [Complex.prabhakar_one_gamma, show (2 : ℝ) - 2 = 0 by norm_num,
          show (2 : ℂ) - 1 = 1 by norm_num] using hp
      have hii : IntervalIntegrable (fun r : ℝ ↦ c₂ * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1
          (-lam * ((r ^ (2 * α) : ℝ) : ℂ))) volume 0 1 :=
        (continuousOn_const.mul ((Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
          (by simpa using h2α) 1).continuous.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
            (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr h2α.le)))))
          |>.intervalIntegrable_of_Icc zero_le_one
      exact hc.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
        (fun r hr ↦ hd r (by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hr.1))
        hii
    have hB_ac : AbsolutelyContinuousOnInterval
        (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, volterraConvStep1 α lam (fun s ↦ q s * y s) u) 0 1 :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
        (integrableOn_volterraConvStep1 hα_lo lam hqy_int))
        |>.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    refine (hA_ac.add hB_ac).congr fun r hr ↦ ?_
    rw [uIcc_of_le zero_le_one] at hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · simp [leftRLIntegral_def]
    · have h := leftRLIntegral_volterraSol_eq (lam := lam) (c₁ := 0) (c₂ := c₂) hα_lo hα_hi hQ
        hq_meas hq_bdd ⟨hr0, hr.2⟩
      rw [zero_mul, zero_add,
        ← integral_volterraConvStep1_eq hα_lo hα_hi hr0 hr.2 lam hqy_int] at h
      exact h.symm
  let g₂ : ℝ → ℂ := fun r ↦
    c₂ * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1 (-lam * ((r ^ (2 * α) : ℝ) : ℂ)) +
      volterraConvStep1 α lam (fun s ↦ q s * y s) r
  have hg₂_ac : AbsolutelyContinuousOnInterval g₂ 0 1 := by
    have hA_ac : AbsolutelyContinuousOnInterval (fun r : ℝ ↦
        c₂ * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1 (-lam * ((r ^ (2 * α) : ℝ) : ℂ))) 0 1 := by
      have hc : ContinuousOn (fun r : ℝ ↦
          c₂ * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1 (-lam * ((r ^ (2 * α) : ℝ) : ℂ)))
          (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact continuousOn_const.mul ((Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
          (by simpa using h2α) 1).continuous.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
            (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr h2α.le))))
      have hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt
          (fun u : ℝ ↦ c₂ * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1
            (-lam * ((u ^ (2 * α) : ℝ) : ℂ)))
          (c₂ * (-lam * volterraKernel α lam r)) r := fun r hr ↦ by
        have hp := (Complex.hasDerivAt_mittagLefflerOne_mul_rpow h2α (-lam) hr.1).const_mul c₂
        have heq : (fun u : ℝ ↦ c₂ * Complex.mittagLefflerOne ((2 * α : ℝ) : ℂ)
            (-lam * ((u ^ (2 * α) : ℝ) : ℂ))) =
            fun u : ℝ ↦ c₂ * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1
              (-lam * ((u ^ (2 * α) : ℝ) : ℂ)) := by
          ext u; rw [Complex.mittagLefflerOne_def]
        rw [heq] at hp
        exact hp.congr_deriv (by rw [volterraKernel_def]; ring)
      have hii : IntervalIntegrable (fun r : ℝ ↦ c₂ * (-lam * volterraKernel α lam r))
          volume 0 1 := by
        have hkf : volterraKernel α lam = fun r ↦
            ((r ^ (2 * α - 1) : ℝ) : ℂ) *
              Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α : ℝ) : ℂ)
                (-lam * ((r ^ (2 * α) : ℝ) : ℂ)) :=
          funext (volterraKernel_def α lam)
        rw [hkf]
        exact (continuousOn_const.mul (continuousOn_const.mul
          ((Complex.continuous_ofReal.comp_continuousOn
            (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by linarith))).mul
            ((Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
              (by simpa using h2α) _).continuous.comp_continuousOn
              (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
                (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr h2α.le)))))))
          |>.intervalIntegrable_of_Icc zero_le_one
      exact hc.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
        (fun r hr ↦ hd r (by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hr.1))
        hii
    exact hA_ac.add (caputoDeriv_volterraConvStep1_of_ac hα_lo hα_hi lam hqy_ac hqy_0).1
  rw [isFractionalSLAdmissible_iff]
  exact ⟨hy_cont, hI1_ac, g₂, hg₂_ac,
    fun t ht ↦ leftRLDeriv_volterraSol_zero_eq hα_lo hα_hi hQ hq_meas hq_bdd ht⟩

/-- `Theorem 4.1` (pointwise differential equation verification): for $1/2 < \alpha < 1$,
$q \in AC[0, 1]$, and any $c_2, \lambda \in \mathbb{C}$, `volterraSol α lam 0 c₂ q` satisfies the
fractional Sturm-Liouville equation (Equation (1.1)) pointwise at every $t \in (0, 1)$. -/
theorem isFractionalSLSol_volterraSol_zero {α : ℝ} {lam c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hq_ac : AbsolutelyContinuousOnInterval q 0 1) :
    IsFractionalSLSol α lam q (volterraSol α lam 0 c₂ q) := by
  have hα0 : 0 < α := by linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα_hi
  have h2α : 0 < 2 * α := by linarith
  obtain ⟨hq_meas, Q, hQ, hq_bdd⟩ := exists_bdd_of_ac hq_ac
  let y := volterraSol α lam 0 c₂ q
  have hy_ac : AbsolutelyContinuousOnInterval y 0 1 :=
    absolutelyContinuousOnInterval_volterraSol_zero hα_lo hα_hi hQ hq_meas hq_bdd
  have hqy_ac : AbsolutelyContinuousOnInterval (fun s ↦ q s * y s) 0 1 := by
    have hmul : ContDiff ℝ 1 (fun p : ℂ × ℂ ↦ p.1 * p.2) := contDiff_mul
    exact (AbsolutelyContinuousOnInterval.prodMk hq_ac hy_ac).comp_of_contDiffAt
      (φ := fun p : ℂ × ℂ ↦ p.1 * p.2) (fun _ _ ↦ hmul.contDiffAt)
  have hqy_0 : q 0 * y 0 = 0 := by simp [y, volterraSol_zero_c1_zero hα0]
  have hW_cap := caputoDeriv_volterraConvStep1_of_ac hα_lo hα_hi lam hqy_ac hqy_0
  let f₂ : ℝ → ℂ := fun s ↦ ((s ^ α : ℝ) : ℂ) *
    Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ) (-lam * ((s ^ (2 * α) : ℝ) : ℂ))
  let A : ℝ → ℂ := fun r ↦
    c₂ * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1 (-lam * ((r ^ (2 * α) : ℝ) : ℂ))
  let W : ℝ → ℂ := volterraConvStep1 α lam (fun s ↦ q s * y s)
  have hA_diff : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt A (c₂ * (-lam * volterraKernel α lam s)) s := fun s hs ↦ by
    have hp := (Complex.hasDerivAt_mittagLefflerOne_mul_rpow h2α (-lam) hs.1).const_mul c₂
    have heq : (fun u : ℝ ↦ c₂ * Complex.mittagLefflerOne ((2 * α : ℝ) : ℂ)
        (-lam * ((u ^ (2 * α) : ℝ) : ℂ))) = A := by
      ext u; simp [A, Complex.mittagLefflerOne_def]
    rw [heq] at hp
    exact hp.congr_deriv (by rw [volterraKernel_def]; ring)
  have hA_cap : ∀ t ∈ Ioo (0 : ℝ) 1, caputoDeriv α 0 A t = -lam * (c₂ * f₂ t) := fun t ht ↦ by
    have hf2 := isFractionalSLSol_fund2 hα0 hα_hi lam ht.1
    rw [fractionalSLOp_def, Pi.zero_apply, zero_mul, add_zero] at hf2
    have hcongr : caputoDeriv α 0 A t = c₂ * caputoDeriv α 0 (riemannLiouvilleDeriv α 0 f₂) t := by
      rw [caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def,
        riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hev : riemannLiouvilleDeriv α 0 f₂ =ᶠ[𝓝 s]
          fun u : ℝ ↦ Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1
            (-lam * ((u ^ (2 * α) : ℝ) : ℂ)) := by
        filter_upwards [Ioi_mem_nhds hs.1] with u hu
        have h := leftRLDeriv_fund2 hα0 hα_hi lam (mem_Ioi.mp hu)
        rwa [leftRLDeriv_one_eq] at h
      have hd_f2 : HasDerivAt (riemannLiouvilleDeriv α 0 f₂) (-lam * volterraKernel α lam s) s := by
        have hp := Complex.hasDerivAt_mittagLefflerOne_mul_rpow h2α (-lam) hs.1
        have hp' : HasDerivAt (fun u : ℝ ↦ Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1
            (-lam * ((u ^ (2 * α) : ℝ) : ℂ))) (-lam * volterraKernel α lam s) s := by
          simpa [Complex.mittagLefflerOne_def, volterraKernel_def, mul_assoc] using hp
        exact hp'.congr_of_eventuallyEq hev
      rw [(hA_diff s ⟨hs.1, hs.2.trans ht.2⟩).deriv, hd_f2.deriv,
        Complex.real_smul, Complex.real_smul]
      ring
    rw [hcongr]
    linear_combination -c₂ * hf2
  rw [isFractionalSLSol_iff]
  intro t ht
  have hD_ae : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)),
      deriv (riemannLiouvilleDeriv α 0 y) s = deriv A s + deriv W s := by
    have hW_diff := hW_cap.1.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hW_diff] with s hs hmem
    have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1, hmem.2.trans ht.2⟩
    have hev : riemannLiouvilleDeriv α 0 y =ᶠ[𝓝 s] fun u ↦ A u + W u := by
      filter_upwards [Ioo_mem_nhds hs1.1 hs1.2] with u hu
      have h := leftRLDeriv_volterraSol_zero_eq (lam := lam) (c₂ := c₂) hα_lo hα_hi hQ
        hq_meas hq_bdd hu
      rwa [leftRLDeriv_one_eq] at h
    rw [hev.deriv_eq]
    have hWd := (hs (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hs1)).hasDerivAt
    exact ((hA_diff s hs1).differentiableAt.hasDerivAt.add hWd).deriv
  have hIntA : RiemannLiouvilleIntegrable (1 - α) 0 (deriv A) t := by
    have hkf : volterraKernel α lam = fun s ↦
        ((s ^ (2 * α - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α : ℝ) : ℂ)
            (-lam * ((s ^ (2 * α) : ℝ) : ℂ)) :=
      funext (volterraKernel_def α lam)
    have hc : ContinuousOn (fun s ↦ c₂ * (-lam * volterraKernel α lam s)) (Icc 0 t) := by
      rw [hkf]
      exact continuousOn_const.mul (continuousOn_const.mul
        ((Complex.continuous_ofReal.comp_continuousOn
          (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by linarith))).mul
          ((Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
            (by simpa using h2α) _).continuous.comp_continuousOn
            (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
              (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr h2α.le))))))
    have h1 := hc.riemannLiouvilleIntegrable h1α
    rw [riemannLiouvilleIntegrable_iff] at h1 ⊢
    exact h1.congr_fun (fun s hs ↦ by rw [(hA_diff s ⟨hs.1, hs.2.trans ht.2⟩).deriv])
      measurableSet_Ioo
  have hIntW : RiemannLiouvilleIntegrable (1 - α) 0 (deriv W) t := (hW_cap.2 t ht).1
  have hcap_split : caputoDeriv α 0 (riemannLiouvilleDeriv α 0 y) t =
      caputoDeriv α 0 A t + caputoDeriv α 0 W t := by
    rw [caputoDeriv_def, caputoDeriv_def, caputoDeriv_def,
      ← riemannLiouvilleIntegral_add hIntA hIntW, riemannLiouvilleIntegral_def,
      riemannLiouvilleIntegral_def]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [ae_restrict_iff' measurableSet_Ioo |>.mp hD_ae] with s hs hmem
    rw [hs hmem, Pi.add_apply]
  have hvol := isVolterraSLSol_iff.mp
    (isVolterraSLSol_volterraSol (lam := lam) (c₁ := 0) (c₂ := c₂)
      hα_lo hα_hi hQ hq_meas hq_bdd) t ⟨ht.1, ht.2.le⟩
  rw [volterraRHS_def, zero_mul, zero_add] at hvol
  rw [fractionalSLOp_def, hcap_split, hA_cap t ht, (hW_cap.2 t ht).2]
  have hvol' : y t = c₂ * f₂ t + volterraConv α lam (fun s ↦ q s * y s) t := hvol
  linear_combination -lam * hvol'

/-! ### Section 6: Dirichlet Boundary Behavior, Kernel Rewrites, and Spectral Equivalence -/

/-- Section 6 continuity equivalence at $t = 0$: for $1/2 < \alpha < 1$, $q \in L^\infty(0, 1)$,
and any $c_1, c_2, \lambda \in \mathbb{C}$, the following are equivalent:
1. `volterraSol α lam c₁ c₂ q` is continuous on $[0, 1]$;
2. $c_1 = 0$;
3. $\lim_{t \to 0^+} \mathcal{I}_{0^+}^{1 - \alpha} y(t) = 0$. -/
theorem continuousOn_volterraSol_Icc_iff_tendsto_leftRLIntegral_zero
    {α Q : ℝ} {lam c₁ c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    List.TFAE [
      ContinuousOn (volterraSol α lam c₁ c₂ q) (Icc 0 1),
      c₁ = 0,
      Tendsto (leftRLIntegral (1 - α) 0 (volterraSol α lam c₁ c₂ q)) (𝓝[>] 0) (𝓝 0)
    ] := by
  tfae_have 1 ↔ 2 := continuousOn_volterraSol_Icc_iff hα_lo hα_hi hQ hq_meas hq_bdd
  tfae_have 2 ↔ 3 := by
    have hlim := tendsto_leftRLIntegral_volterraSol_nhdsGT_zero (lam := lam) (c₁ := c₁) (c₂ := c₂)
      hα_lo hα_hi hQ hq_meas hq_bdd
    constructor
    · rintro rfl; exact hlim
    · intro h0; exact tendsto_nhds_unique hlim h0
  tfae_finish

/-- Section 6 right-endpoint independence: for $0 < \alpha < 1$, the classical condition
$y(1) = 0$ and the fractional Dirichlet condition $\mathcal{I}_{0^+}^{1 - \alpha} y(1) = 0$ are
logically independent on $C[0, 1]$. -/
theorem exists_dirichlet_right_independence {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∃ y : ℝ → ℂ, ContinuousOn y (Icc 0 1) ∧ y 1 = 0 ∧ leftRLIntegral (1 - α) 0 y 1 ≠ 0) ∧
    (∃ y : ℝ → ℂ, ContinuousOn y (Icc 0 1) ∧ leftRLIntegral (1 - α) 0 y 1 = 0 ∧ y 1 ≠ 0) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h2α : 0 < 2 - α := by linarith
  have h3α : 0 < 3 - α := by linarith
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos h2α
  have hG3 : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos h3α
  have hGrel : Real.Gamma (3 - α) = (2 - α) * Real.Gamma (2 - α) := by
    rw [show 3 - α = (2 - α) + 1 by ring, Real.Gamma_add_one h2α.ne']
  have hrl_id : leftRLIntegral (1 - α) 0 (fun s : ℝ ↦ (s : ℂ)) 1 =
      (((Real.Gamma (3 - α))⁻¹ : ℝ) : ℂ) := by
    have h := leftRLIntegral_rpow h1α (β := 1) (by norm_num) zero_lt_one
    have hG2_one : Real.Gamma (1 + 1 : ℝ) = 1 := by
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    rw [Real.one_rpow, mul_one, hG2_one, one_div,
      show 1 - α + 1 + 1 = 3 - α by ring] at h
    rw [leftRLIntegral_def, riemannLiouvilleIntegral_def] at h ⊢
    have hof : (∫ t in Ioo (0 : ℝ) 1,
        ((((1 - t) ^ (1 - α - 1) / Real.Gamma (1 - α)) • t ^ (1 : ℝ) : ℝ) : ℂ)) =
        (((Real.Gamma (3 - α))⁻¹ : ℝ) : ℂ) :=
      (integral_ofReal (f := fun t : ℝ ↦
        ((1 - t) ^ (1 - α - 1) / Real.Gamma (1 - α)) • t ^ (1 : ℝ))
        (μ := volume.restrict (Ioo 0 1))).trans (congrArg Complex.ofReal h)
    refine (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_).trans hof
    simp [Real.rpow_one, Complex.real_smul]
  have hrl_const : ∀ c : ℂ, leftRLIntegral (1 - α) 0 (fun _ : ℝ ↦ c) 1 =
      (((Real.Gamma (2 - α))⁻¹ : ℝ) : ℂ) * c := fun c ↦ by
    rw [leftRLIntegral_def, riemannLiouvilleIntegral_const h1α zero_le_one c, sub_zero,
      Real.one_rpow, one_div, show 1 - α + 1 = 2 - α by ring, Complex.real_smul]
  have hrl_sub : ∀ c : ℂ, leftRLIntegral (1 - α) 0 (fun s : ℝ ↦ (s : ℂ) - c) 1 =
      (((Real.Gamma (3 - α))⁻¹ : ℝ) : ℂ) - (((Real.Gamma (2 - α))⁻¹ : ℝ) : ℂ) * c := fun c ↦ by
    rw [leftRLIntegral_def,
      show (fun s : ℝ ↦ (s : ℂ) - c) = (fun s : ℝ ↦ (s : ℂ)) - fun _ : ℝ ↦ c from rfl,
      riemannLiouvilleIntegral_sub
        (Complex.continuous_ofReal.continuousOn.riemannLiouvilleIntegrable h1α)
        (continuousOn_const.riemannLiouvilleIntegrable h1α),
      ← leftRLIntegral_def, ← leftRLIntegral_def, hrl_id, hrl_const]
  constructor
  · refine ⟨fun s : ℝ ↦ (s : ℂ) - 1,
      Complex.continuous_ofReal.continuousOn.sub continuousOn_const, by simp, ?_⟩
    rw [hrl_sub 1, mul_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero, sub_ne_zero]
    intro heq
    have hEq := inv_injective heq
    rw [hGrel] at hEq
    have : 2 - α = 1 := mul_right_cancel₀ hG2.ne' (by linarith)
    linarith
  · refine ⟨fun s : ℝ ↦ (s : ℂ) - (((2 - α)⁻¹ : ℝ) : ℂ),
      Complex.continuous_ofReal.continuousOn.sub continuousOn_const, ?_, ?_⟩
    · rw [hrl_sub, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_eq_zero,
        hGrel, mul_inv, mul_comm, sub_self]
    · simp only [Complex.ofReal_one, sub_ne_zero]
      intro heq
      have h1 : (1 : ℝ) = (2 - α)⁻¹ := Complex.ofReal_injective heq
      have h2 : 2 - α = 1 := by
        have := congrArg (· * (2 - α)) h1
        simpa [inv_mul_cancel₀ h2α.ne'] using this
      linarith

/-- Equation (6.1) (Section 6 kernel rewrite): for $\alpha > 0$, $\lambda \neq 0$, and $u > 0$,
$$K_\alpha(u; \lambda) = -\frac{E_{2\alpha, 0}(-\lambda u^{2\alpha})}{\lambda u}.$$ -/
theorem volterraKernel_eq_neg_div {α u : ℝ} (hα : 0 < α) {lam : ℂ} (hlam : lam ≠ 0) (hu : 0 < u) :
    volterraKernel α lam u =
      -Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 0 (-lam * ((u ^ (2 * α) : ℝ) : ℂ)) /
        (lam * (u : ℂ)) := by
  have hu2α : ((u ^ (2 * α) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hu _).ne'
  have hz : -lam * ((u ^ (2 * α) : ℝ) : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hlam) hu2α
  have hsh := mittagLeffler_self_eq_inv_mul (δ := ((2 * α : ℝ) : ℂ)) (by simp; linarith) hz
  have hpow : ((u ^ (2 * α - 1) : ℝ) : ℂ) * (u : ℂ) = ((u ^ (2 * α) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add_one hu.ne', show 2 * α - 1 + 1 = 2 * α by ring]
  rw [volterraKernel_def, hsh, eq_div_iff (mul_ne_zero hlam (Complex.ofReal_ne_zero.mpr hu.ne'))]
  have hcancel : (lam * (u : ℂ)) * (-lam * ((u ^ (2 * α) : ℝ) : ℂ))⁻¹ *
      ((u ^ (2 * α - 1) : ℝ) : ℂ) = -1 := by
    field_simp [hlam, Complex.ofReal_ne_zero.mpr hu.ne', hu2α]
    linear_combination -hpow
  linear_combination
    Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 0 (-lam * ((u ^ (2 * α) : ℝ) : ℂ)) * hcancel

/-- Equation (6.2) (Section 6 Volterra equation in $E_{2\alpha, 0}$ form): for $\alpha > 0$,
$\lambda \neq 0$, and $t > 0$,
$$\mathrm{volterraRHS}\,\alpha\,\lambda\,0\,c_2\,q\,y\,t =
  c_2 t^\alpha E_{2\alpha, \alpha + 1}(-\lambda t^{2\alpha}) -
  \frac{1}{\lambda} \int_0^t \frac{E_{2\alpha, 0}(-\lambda (t - s)^{2\alpha})}{t - s}
    q(s) y(s)\,ds.$$ -/
theorem volterraRHS_eq_sub_integral {α t : ℝ} (hα : 0 < α) {lam c₂ : ℂ} (hlam : lam ≠ 0)
    (q y : ℝ → ℂ) :
    volterraRHS α lam 0 c₂ q y t =
      c₂ * (((t ^ α : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
          (-lam * ((t ^ (2 * α) : ℝ) : ℂ))) -
      lam⁻¹ * ∫ s in Ioo 0 t,
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 0 (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ)) /
          ((t - s : ℝ) : ℂ) * (q s * y s) := by
  rw [volterraRHS_def, zero_mul, zero_add, volterraConv_def, sub_eq_add_neg,
    ← neg_mul, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [volterraKernel_eq_neg_div hα hlam (sub_pos.mpr hs.2)]
  have hts : ((t - s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hs.2).ne'
  field_simp [hlam, hts]

/-- `Remark 1` (Equation (6.3), classical Sturm-Liouville specialization at $\alpha = 1$):
for $\mu \in \mathbb{C} \setminus \{0\}$ and $t > 0$,
$$\mathrm{volterraRHS}\,1\,\mu^2\,0\,1\,q\,y\,t =
  \frac{\sin(\mu t)}{\mu} + \int_0^t \frac{\sin(\mu (t - s))}{\mu} q(s) y(s)\,ds.$$ -/
theorem volterraRHS_one_eq_classical {μ : ℂ} (hμ : μ ≠ 0) (q y : ℝ → ℂ) {t : ℝ} (ht : 0 < t) :
    volterraRHS 1 (μ ^ 2) 0 1 q y t =
      Complex.sin (μ * (t : ℂ)) / μ +
        ∫ s in Ioo 0 t, Complex.sin (μ * ((t - s : ℝ) : ℂ)) / μ * (q s * y s) := by
  have hterm : ∀ u : ℝ, 0 < u →
      ((u : ℂ) * Complex.mittagLeffler 2 2 (-(μ ^ 2) * ((u ^ (2 : ℝ) : ℝ) : ℂ))) =
        Complex.sin (μ * (u : ℂ)) / μ := fun u hu ↦ by
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have hsq : -(μ ^ 2) * ((u ^ (2 : ℝ) : ℝ) : ℂ) = -(μ * (u : ℂ)) ^ 2 := by
      rw [Real.rpow_two, Complex.ofReal_pow]; ring
    rw [hsq, mittagLeffler_two_two_neg_sq_eq (mul_ne_zero hμ huC)]
    field_simp [hμ, huC]
  rw [volterraRHS_def, zero_mul, zero_add, one_mul, volterraConv_def]
  have h1 : ((t ^ (1 : ℝ) : ℝ) : ℂ) *
      Complex.mittagLeffler ((2 * (1 : ℝ) : ℝ) : ℂ) (((1 : ℝ) + 1 : ℝ) : ℂ)
        (-(μ ^ 2) * ((t ^ (2 * (1 : ℝ)) : ℝ) : ℂ)) = Complex.sin (μ * (t : ℂ)) / μ := by
    rw [Real.rpow_one, show (2 * (1 : ℝ) : ℝ) = 2 by norm_num,
      show ((1 : ℝ) + 1 : ℝ) = 2 by norm_num]
    exact hterm t ht
  rw [h1]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [volterraKernel_def]
  have h2 : (((t - s) ^ (2 * (1 : ℝ) - 1) : ℝ) : ℂ) *
      Complex.mittagLeffler ((2 * (1 : ℝ) : ℝ) : ℂ) ((2 * (1 : ℝ) : ℝ) : ℂ)
        (-(μ ^ 2) * (((t - s) ^ (2 * (1 : ℝ)) : ℝ) : ℂ)) =
      Complex.sin (μ * ((t - s : ℝ) : ℂ)) / μ := by
    rw [show 2 * (1 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      show (2 * (1 : ℝ) : ℝ) = 2 by norm_num]
    exact hterm (t - s) (sub_pos.mpr hs.2)
  rw [h2]

/-- `Remark 2` (vanishing diagonal limit for $\alpha > 1/2$): as $s \to t^-$,
$K_\alpha(t - s; \lambda) \to 0$. -/
theorem tendsto_volterraKernel_nhdsLT_of_gt_half {α : ℝ} (hα_lo : 1 / 2 < α) (lam : ℂ) (t : ℝ) :
    Tendsto (fun s : ℝ ↦ volterraKernel α lam (t - s)) (𝓝[<] t) (𝓝 0) := by
  have h2α : 0 < 2 * α := by linarith
  have h2α1 : 0 < 2 * α - 1 := by linarith
  have hc : Continuous (fun s : ℝ ↦ volterraKernel α lam (t - s)) := by
    have hfun : (fun s : ℝ ↦ volterraKernel α lam (t - s)) = fun s ↦
        (((t - s) ^ (2 * α - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α : ℝ) : ℂ)
            (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ)) :=
      funext fun s ↦ volterraKernel_def α lam (t - s)
    rw [hfun]
    exact (Complex.continuous_ofReal.comp
      ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr h2α1.le)).mul
      ((Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
        (by simpa using h2α) _).continuous.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp
          ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr h2α.le))))
  have h0 : volterraKernel α lam (t - t) = 0 := by
    simp [volterraKernel_def, Real.zero_rpow h2α1.ne']
  simpa only [h0] using (hc.continuousAt (x := t)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio t))

/-- `Remark 2` (boundary limit at $\alpha = 1/2$): as $s \to t^-$,
$K_{1/2}(t - s; \lambda) \to 1$. -/
theorem tendsto_volterraKernel_nhdsLT_half (lam : ℂ) (t : ℝ) :
    Tendsto (fun s : ℝ ↦ volterraKernel (1 / 2) lam (t - s)) (𝓝[<] t) (𝓝 1) := by
  have hc : Continuous (fun s : ℝ ↦ Complex.exp (-lam * ((t - s : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))
  have hlim : Tendsto (fun s : ℝ ↦ Complex.exp (-lam * ((t - s : ℝ) : ℂ))) (𝓝[<] t) (𝓝 1) := by
    simpa using (hc.continuousAt (x := t)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  simp [volterraKernel_def, Real.rpow_one, Complex.mittagLeffler_one_one]

/-- `Remark 2` (sectorial kernel decay bound): for $1/2 < \alpha < 1$ and
$\alpha\pi < \mu < \pi$, there exists $C > 0$ such that for all $\lambda \in \mathbb{C}$ with
$\mu \le |\arg(-\lambda)|$ and all $u > 0$,
$$\|K_\alpha(u; \lambda)\| \le \frac{C u^{2\alpha - 1}}{1 + \|\lambda\| u^{2\alpha}}.$$ -/
theorem exists_norm_volterraKernel_le_div {α μ : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hμ₁ : α * Real.pi < μ) (hμ₂ : μ < Real.pi) :
    ∃ C > 0, ∀ lam : ℂ, μ ≤ |Complex.arg (-lam)| → ∀ u : ℝ, 0 < u →
      ‖volterraKernel α lam u‖ ≤ C * u ^ (2 * α - 1) / (1 + ‖lam‖ * u ^ (2 * α)) := by
  have h2α : 0 < 2 * α := by linarith
  have hμ₁' : Real.pi * (2 * α) / 2 < μ := by linarith
  have hμ₂' : μ < min Real.pi (Real.pi * (2 * α)) :=
    lt_min hμ₂ (lt_of_lt_of_le hμ₂ (by nlinarith [Real.pi_pos]))
  obtain ⟨C, hC, hbd⟩ := Complex.exists_norm_mittagLeffler_le_div_one_add_norm
    h2α ((2 * α : ℝ) : ℂ) hμ₁' hμ₂'
  refine ⟨C, hC, fun lam harg u hu ↦ ?_⟩
  have hu2α : 0 < u ^ (2 * α) := Real.rpow_pos_of_pos hu _
  have harg' : μ ≤ |Complex.arg (-lam * ((u ^ (2 * α) : ℝ) : ℂ))| := by
    rw [mul_comm, Complex.arg_real_mul (-lam) hu2α]
    exact harg
  have hnorm_z : ‖-lam * ((u ^ (2 * α) : ℝ) : ℂ)‖ = ‖lam‖ * u ^ (2 * α) := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hu2α.le]
  have hml := hbd (-lam * ((u ^ (2 * α) : ℝ) : ℂ)) harg'
  rw [hnorm_z] at hml
  have hpow_nn : 0 ≤ u ^ (2 * α - 1) := Real.rpow_nonneg hu.le _
  rw [volterraKernel_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpow_nn]
  calc u ^ (2 * α - 1) * _ ≤ u ^ (2 * α - 1) * (C / (1 + ‖lam‖ * u ^ (2 * α))) := by gcongr
    _ = C * u ^ (2 * α - 1) / (1 + ‖lam‖ * u ^ (2 * α)) := by ring

/-- Homogeneity of the continuous Volterra solution with respect to $c_2$:
for all $t \in [0, 1]$, `volterraSol α lam 0 c₂ q t = c₂ * volterraSol α lam 0 1 q t`. -/
theorem volterraSol_scale_zero {α Q : ℝ} {lam c₂ : ℂ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    volterraSol α lam 0 c₂ q t = c₂ * volterraSol α lam 0 1 q t := by
  have hα0 : 0 < α := by linarith
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [volterraSol_zero_c1_zero hα0]
  · have hprim1 := isPrimaryVolterraSol_iff.mp
      (isPrimaryVolterraSol_volterraSol (lam := lam) (c₁ := 0) (c₂ := 1)
        hα_lo hα_hi hQ hq_meas hq_bdd)
    have hprim_sc : IsPrimaryVolterraSol α lam 0 c₂ q (fun s ↦ c₂ * volterraSol α lam 0 1 q s) := by
      rw [isPrimaryVolterraSol_iff]
      intro s hs
      have h1 := hprim1 s hs
      rw [primaryVolterraRHS_def, zero_mul, zero_add, one_mul] at h1
      rw [h1, primaryVolterraRHS_def, zero_mul, zero_add, mul_add]
      congr 1
      rw [leftRLIntegral_def, leftRLIntegral_def, riemannLiouvilleIntegral_def,
        riemannLiouvilleIntegral_def, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
        rw [Complex.real_smul, Complex.real_smul]; ring
    have heq := eqOn_of_isPrimaryVolterraSol hα_lo hα_hi hQ hq_meas hq_bdd
      (integrableOn_volterraSol hα_lo hα_hi hQ hq_meas hq_bdd)
      ((integrableOn_volterraSol hα_lo hα_hi hQ hq_meas hq_bdd).const_mul c₂)
      (isPrimaryVolterraSol_volterraSol hα_lo hα_hi hQ hq_meas hq_bdd) hprim_sc
    exact heq ⟨ht0, ht.2⟩

/-- Exact spectral characterization of fractional Sturm-Liouville eigenvalues (Section 6):
for $1/2 < \alpha < 1$, $q \in AC[0, 1]$, and $\lambda \in \mathbb{C}$, $\lambda$ is an eigenvalue
of the fractional Dirichlet boundary value problem (Equations (1.1)–(1.2)) if and only if the
normalized continuous solution `volterraSol α lam 0 1 q` vanishes under
$\mathcal{I}_{0^+}^{1 - \alpha}$ at $t = 1$. -/
theorem isFractionalSLEigenvalue_iff_leftRLIntegral_one_eq_zero {α : ℝ} {q : ℝ → ℂ} {lam : ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hq_ac : AbsolutelyContinuousOnInterval q 0 1) :
    IsFractionalSLEigenvalue α q lam ↔
      leftRLIntegral (1 - α) 0 (volterraSol α lam 0 1 q) 1 = 0 := by
  have hα0 : 0 < α := by linarith
  obtain ⟨hq_meas, Q, hQ, hq_bdd⟩ := exists_bdd_of_ac hq_ac
  rw [isFractionalSLEigenvalue_iff]
  constructor
  · rintro ⟨y, hadm, ⟨t₀, ht₀, hyt₀⟩, hsol, hbc⟩
    rw [isFractionalSLAdmissible_iff] at hadm
    rw [isFractionalSLSol_iff] at hsol
    rw [satisfiesDirichletBC_iff] at hbc
    rcases hadm with ⟨hy_cont, hg₁_ac, g₂, hg₂_ac, hg₂_eq⟩
    have hy_int : IntegrableOn y (Ioo 0 1) :=
      hy_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hg₁_0 : leftRLIntegral (1 - α) 0 y 0 = 0 := by
      have hc : ContinuousOn (leftRLIntegral (1 - α) 0 y) (Icc 0 1) := by
        simpa [uIcc_of_le zero_le_one] using hg₁_ac.continuousOn
      have hlim := (hc 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left
        (nhdsWithin_mono 0 (show Ioo (0 : ℝ) 1 ⊆ Icc 0 1 from Ioo_subset_Icc_self))
      have hlim' := hlim.mono_left (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT zero_lt_one))
      exact tendsto_nhds_unique hlim' hbc.1
    have hode : ∀ t ∈ Ioo (0 : ℝ) 1, leftCaputoDeriv 1 α 0 g₂ t = (q t - lam) * y t := by
      intro t ht
      have hcap_eq : leftCaputoDeriv 1 α 0 g₂ t =
          caputoDeriv α 0 (riemannLiouvilleDeriv α 0 y) t := by
        rw [leftCaputoDeriv_one_eq, caputoDeriv_def, caputoDeriv_def]
        refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
        have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
        have hev : g₂ =ᶠ[𝓝 s] riemannLiouvilleDeriv α 0 y := by
          filter_upwards [Ioo_mem_nhds hs1.1 hs1.2] with u hu
          have h := hg₂_eq hu
          rw [leftRLDeriv_one_eq] at h
          exact h.symm
        exact hev.deriv_eq
      have hs := hsol t ht
      rw [fractionalSLOp_def] at hs
      rw [hcap_eq]
      linear_combination -hs
    have hae := isPrimaryVolterraSol_of_fractionalSL_ae (c₁ := 0) (c₂ := g₂ 0)
      hα_lo hα_hi hq_meas hq_bdd hy_int hg₁_ac (fun _ _ ↦ rfl) hg₁_0 hg₂_ac hg₂_eq rfl hode
    have hqy_int : IntegrableOn (fun s ↦ (q s - lam) * y s) (Ioo 0 1) := by
      refine (hy_int.norm.const_mul (Q + ‖lam‖)).mono'
        ((hq_meas.sub aestronglyMeasurable_const).mul hy_int.1) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hq_bdd s hs) le_rfl))
        (norm_nonneg _)
    have hrhs_cont : ContinuousOn (primaryVolterraRHS α lam 0 (g₂ 0) q y) (Icc 0 1) := by
      have heq : primaryVolterraRHS α lam 0 (g₂ 0) q y = fun s ↦
          g₂ 0 * ((s ^ α / Real.Gamma (α + 1) : ℝ) : ℂ) +
            leftRLIntegral (2 * α) 0 (fun u ↦ (q u - lam) * y u) s := by
        ext s; simp [primaryVolterraRHS_def]
      rw [heq]
      exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        ((ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le).div_const _))).add
        (continuousOn_leftRLIntegral_two_alpha_of_integrableOn hα_lo hqy_int)
    have hprim_Ioo : EqOn y (primaryVolterraRHS α lam 0 (g₂ 0) q y) (Ioo 0 1) := by
      intro t ht
      by_contra hne
      let diff : ℝ → ℂ := fun s ↦ y s - primaryVolterraRHS α lam 0 (g₂ 0) q y s
      have hdiff_cont : ContinuousOn diff (Ioo 0 1) :=
        (hy_cont.sub hrhs_cont).mono Ioo_subset_Icc_self
      have hopen : IsOpen (Ioo (0 : ℝ) 1 ∩ {s : ℝ | diff s ≠ 0}) := by
        rw [isOpen_iff_mem_nhds]
        intro s ⟨hs_ioo, hs_ne⟩
        exact Filter.inter_mem (isOpen_Ioo.mem_nhds hs_ioo)
          ((hdiff_cont.continuousAt (isOpen_Ioo.mem_nhds hs_ioo)).eventually
            (isOpen_ne.mem_nhds hs_ne))
      have hpos : 0 < volume (Ioo (0 : ℝ) 1 ∩ {s : ℝ | diff s ≠ 0}) :=
        hopen.measure_pos volume ⟨t, ht, sub_ne_zero.mpr hne⟩
      have hzero : volume (Ioo (0 : ℝ) 1 ∩ {s : ℝ | diff s ≠ 0}) = 0 := by
        rw [ae_restrict_iff' measurableSet_Ioo] at hae
        refine measure_mono_null (fun s ⟨hs1, hs2⟩ ↦ ?_) hae
        exact fun h ↦ hs2 (sub_eq_zero.mpr (h hs1))
      exact hpos.ne' hzero
    have hprim : IsPrimaryVolterraSol α lam 0 (g₂ 0) q y := by
      rw [isPrimaryVolterraSol_iff]
      intro t ht
      rcases lt_or_eq_of_le ht.2 with ht1 | rfl
      · exact hprim_Ioo ⟨ht.1, ht1⟩
      · have h1 := (hy_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left
          (nhdsWithin_mono 1 (show Ioo (0 : ℝ) 1 ⊆ Icc 0 1 from Ioo_subset_Icc_self))
        have h2 := (hrhs_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left
          (nhdsWithin_mono 1 (show Ioo (0 : ℝ) 1 ⊆ Icc 0 1 from Ioo_subset_Icc_self))
        have hne_bot : (𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot :=
          (nhdsWithin_Ioo_eq_nhdsLT (a := (0 : ℝ)) (b := (1 : ℝ)) zero_lt_one).symm ▸ inferInstance
        exact tendsto_nhds_unique (h1.congr' (eventually_nhdsWithin_of_forall hprim_Ioo)) h2
    have heq_y := eqOn_of_isPrimaryVolterraSol hα_lo hα_hi hQ hq_meas hq_bdd
      hy_int (integrableOn_volterraSol hα_lo hα_hi hQ hq_meas hq_bdd)
      hprim (isPrimaryVolterraSol_volterraSol hα_lo hα_hi hQ hq_meas hq_bdd)
    have hc₂_ne : g₂ 0 ≠ 0 := by
      intro hc₂
      have h0 := heq_y ⟨ht₀.1, ht₀.2.le⟩
      rw [volterraSol_scale_zero hα_lo hα_hi hQ hq_meas hq_bdd (Ioo_subset_Icc_self ht₀),
        hc₂, zero_mul] at h0
      exact hyt₀ h0
    have hI1_eq : leftRLIntegral (1 - α) 0 y 1 =
        g₂ 0 * leftRLIntegral (1 - α) 0 (volterraSol α lam 0 1 q) 1 := by
      rw [leftRLIntegral_def, leftRLIntegral_def, riemannLiouvilleIntegral_def,
        riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [heq_y ⟨hs.1, hs.2.le⟩,
        volterraSol_scale_zero hα_lo hα_hi hQ hq_meas hq_bdd (Ioo_subset_Icc_self hs),
        Complex.real_smul, Complex.real_smul]
      ring
    rw [hI1_eq] at hbc
    exact (mul_eq_zero.mp hbc.2).resolve_left hc₂_ne
  · intro hzero
    refine ⟨volterraSol α lam 0 1 q,
      isFractionalSLAdmissible_volterraSol_zero hα_lo hα_hi hq_ac, ?_,
      isFractionalSLSol_volterraSol_zero hα_lo hα_hi hq_ac, ?_⟩
    · by_contra hall
      push Not at hall
      have hI0 : ∀ t ∈ Ioo (0 : ℝ) 1, leftRLIntegral (1 - α) 0 (volterraSol α lam 0 1 q) t = 0 := by
        intro t ht
        rw [leftRLIntegral_def, riemannLiouvilleIntegral_def]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        rw [hall s ⟨hs.1, hs.2.trans ht.2⟩, smul_zero]
      have hD0 : ∀ t ∈ Ioo (0 : ℝ) 1, leftRLDeriv 1 α 0 (volterraSol α lam 0 1 q) t = 0 := by
        intro t ht
        rw [leftRLDeriv_one_eq, riemannLiouvilleDeriv_def]
        have hev : riemannLiouvilleIntegral (1 - α) 0 (volterraSol α lam 0 1 q) =ᶠ[𝓝 t]
            fun _ : ℝ ↦ (0 : ℂ) := by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
          rw [← leftRLIntegral_def]; exact hI0 r hr
        rw [hev.deriv_eq, deriv_const]
      have hlim0 : Tendsto (leftRLDeriv 1 α 0 (volterraSol α lam 0 1 q)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using (hD0 t ht).symm)
      have hlim1 := tendsto_leftRLDeriv_volterraSol_zero_nhdsGT_zero (lam := lam) (c₂ := 1)
        hα_lo hα_hi hQ hq_meas hq_bdd
      exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)
    · rw [satisfiesDirichletBC_iff]
      exact ⟨tendsto_leftRLIntegral_volterraSol_nhdsGT_zero hα_lo hα_hi hQ hq_meas hq_bdd, hzero⟩

end Papers.arxiv_1712_09894
