/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guantie Deng, Haichou Li, Tao Qian, "Hardy
   Space Decompositions of $L^p(\mathbb{R}^n)$ for $0<p<1$ with Rational Approximation",
   arXiv:1711.04918v1, https://arxiv.org/abs/1711.04918. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1711_04918.Defs
public import Papers.arxiv_1711_04918.SmoothAndRationalDensity

import PaperLib.Analysis.TubeHardy.CayleyMeasure
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Octant Rational Gluing with Simple Real Poles (Section 4)

Formalizes Section 4 rational gluing and phase-angle averaging from
Guan-Tie Deng, Hai-Chou Li, and Tao Qian, *"Hardy Space Decompositions of $L^p(\mathbb{R}^n)$
for $0<p<1$ with Rational Approximation"* (`arXiv:1711.04918v1`), proving
`exists_realPoleRationalSpec_gluing` inside `namespace Papers.arxiv_1711_04918`.
-/

public section

open Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_1711_04918

section AngleAveraging

private lemma enorm_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ s, f i‖ₑ = ∏ i ∈ s, ‖f i‖ₑ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.prod_insert ha, eNorm_mul, ih]

private lemma ennreal_finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    {r : ℝ} (hr : 0 ≤ r) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.one_rpow]
  | insert _ _ ha ih => simp [Finset.prod_insert ha, ENNReal.mul_rpow_of_nonneg _ _ hr, ih]

private lemma lintegral_finset_sum_aemeas {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma enorm_sum_rpow_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) : ‖∑ i ∈ s, f i‖ₑ ^ p ≤ ∑ i ∈ s, ‖f i‖ₑ ^ p := by
  have hreal : ‖∑ i ∈ s, f i‖ ^ p ≤ ∑ i ∈ s, ‖f i‖ ^ p := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [Real.zero_rpow hp0.ne']
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Real.rpow_le_rpow (_root_.norm_nonneg _) (norm_add_le _ _) hp0.le).trans
        ((Real.rpow_add_le_add_rpow (_root_.norm_nonneg _) (_root_.norm_nonneg _) hp0.le hp1).trans
          (add_le_add le_rfl ih))
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp0.le]
  refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p]
  simp only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp0.le]

private lemma ae_coord_notMem_of_countable {n : ℕ} (k : Fin n) {S : Set ℝ}
    (hS : S.Countable) : ∀ᵐ x : Fin n → ℝ ∂volume, x k ∉ S := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos k).ne'
  let ek := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) ↦ ℝ) k
  have hek_mp : MeasurePreserving ek volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n' + 1) ↦ ℝ) k
  have hsub : {x : Fin (n' + 1) → ℝ | x k ∈ S} ⊆ ek ⁻¹' (S ×ˢ Set.univ) := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx; simp [ek, hx]
  refine compl_mem_ae_iff.mpr (measure_mono_null hsub ?_)
  rw [hek_mp.measure_preimage ((hS.measurableSet.prod MeasurableSet.univ).nullMeasurableSet),
    Measure.prod_prod, hS.measure_zero volume, zero_mul]

private noncomputable def glueWeight (m : ℕ) (b : Bool) (φ_k : ℝ) (ξ : ℂ) : ℂ :=
  if b then
    (Complex.cayleyUHP ξ ^ m)⁻¹ /
      ((Complex.cayleyUHP ξ ^ m)⁻¹ - (Complex.exp (Complex.I * (φ_k : ℂ)))⁻¹)
  else
    Complex.cayleyUHP ξ ^ m / (Complex.cayleyUHP ξ ^ m - Complex.exp (Complex.I * (φ_k : ℂ)))

private lemma add_I_ne_zero (t : ℝ) : Complex.I + (t : ℂ) ≠ 0 :=
  fun h ↦ by have := congrArg Complex.im h; simp at this

private lemma sub_I_ne_zero (t : ℝ) : Complex.I - (t : ℂ) ≠ 0 :=
  fun h ↦ by have := congrArg Complex.im h; simp at this

private lemma glueWeight_true_add_false (m : ℕ) (φ_k : ℝ) {ξ : ℂ}
    (hw : Complex.cayleyUHP ξ ^ m ≠ 0)
    (hne : Complex.cayleyUHP ξ ^ m ≠ Complex.exp (Complex.I * (φ_k : ℂ))) :
    glueWeight m true φ_k ξ + glueWeight m false φ_k ξ = 1 := by
  simp only [glueWeight, ↓reduceIte, Bool.false_eq_true]
  set w := Complex.cayleyUHP ξ ^ m; set e := Complex.exp (Complex.I * (φ_k : ℂ))
  have he : e ≠ 0 := Complex.exp_ne_zero _; have hsub : w - e ≠ 0 := sub_ne_zero.mpr hne
  have hinv : w⁻¹ - e⁻¹ ≠ 0 := fun h0 ↦ hne (inv_injective (sub_eq_zero.mp h0))
  have h1 : w⁻¹ / (w⁻¹ - e⁻¹) = -e / (w - e) := by
    rw [div_eq_div_iff hinv hsub]; field_simp [hw, he]; ring
  have h2 : w / (w - e) = 1 + e / (w - e) := by field_simp [hsub]; ring
  rw [h1, h2]; ring

private lemma norm_exp_I_mul_ofReal (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma norm_glueWeight_ofReal (m : ℕ) (b : Bool) (φ_k x_k : ℝ) :
    ‖glueWeight m b φ_k (x_k : ℂ)‖ =
      ‖1 - Complex.exp (Complex.I * ((φ_k - (m : ℝ) * (2 * Real.arctan x_k) : ℝ) : ℂ))‖⁻¹ := by
  let α : ℝ := 2 * Real.arctan x_k
  have hcay : Complex.cayleyUHP (x_k : ℂ) ^ m = Complex.exp (Complex.I * ((m : ℝ) * α : ℂ)) := by
    rw [Complex.cayleyUHP_ofReal_eq_circleChar, PolydiscHardyCore.circleChar_coe_real,
      ← Complex.exp_nat_mul]
    congr 1; dsimp [α]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  set w := Complex.exp (Complex.I * ((m : ℝ) * α : ℂ))
  set e := Complex.exp (Complex.I * (φ_k : ℂ))
  have hw_norm : ‖w‖ = 1 := by
    simpa [w, Complex.ofReal_mul] using norm_exp_I_mul_ofReal ((m : ℝ) * α)
  have he_norm : ‖e‖ = 1 := norm_exp_I_mul_ofReal φ_k
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _; have he_ne : e ≠ 0 := Complex.exp_ne_zero _
  have hexp_diff : Complex.exp (Complex.I * ((φ_k - (m : ℝ) * α : ℝ) : ℂ)) = e * w⁻¹ := by
    rw [show Complex.I * ((φ_k - (m : ℝ) * α : ℝ) : ℂ) =
      Complex.I * (φ_k : ℂ) - Complex.I * ((m : ℝ) * α : ℂ) by push_cast; ring,
      Complex.exp_sub, div_eq_mul_inv]
  have h_alg2 : w - e = w * (1 - Complex.exp (Complex.I * ((φ_k - (m : ℝ) * α : ℝ) : ℂ))) := by
    have h1 : w * (e * w⁻¹) = e := by rw [mul_comm e, ← mul_assoc, mul_inv_cancel₀ hw_ne, one_mul]
    rw [hexp_diff]; linear_combination h1
  cases b
  · simp only [glueWeight, Bool.false_eq_true, ↓reduceIte, hcay, norm_div, hw_norm, one_div]
    congr 1; rw [h_alg2, norm_mul, hw_norm, one_mul]
  · simp only [glueWeight, ↓reduceIte, hcay, norm_div, norm_inv, hw_norm, inv_one, one_div]
    congr 1
    have h_alg : w⁻¹ - e⁻¹ = -(w⁻¹ * e⁻¹) * (w - e) := by field_simp [hw_ne, he_ne]; ring
    rw [h_alg, h_alg2, norm_mul, norm_mul, norm_neg, norm_mul, norm_inv, norm_inv,
      hw_norm, he_norm]; ring

private lemma lintegral_Ioo_inv_one_sub_exp_rpow_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (c : ℝ) :
    (∫⁻ t : ℝ in Ioo (-Real.pi) Real.pi,
      ‖1 - Complex.exp (Complex.I * ((t - c : ℝ) : ℂ))‖ₑ ^ (-p)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 - p) * Real.pi / (1 - p)) := by
  let g : ℝ → ℝ := fun u ↦ ‖1 - Complex.exp (Complex.I * (u : ℂ))‖ ^ (-p)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun u ↦ by
    dsimp [g]; congr 2
    rw [show Complex.I * ((u + 2 * Real.pi : ℝ) : ℂ) =
      (u : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, mul_comm]
  have hnorm_u : ∀ u : ℝ, ‖1 - Complex.exp (Complex.I * (u : ℂ))‖ = 2 * |Real.sin (u / 2)| :=
    fun u ↦ by
      have hsq : ‖1 - Complex.exp (Complex.I * (u : ℂ))‖ ^ 2 = (2 * |Real.sin (u / 2)|) ^ 2 := by
        rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.sq_norm, Complex.normSq_apply]
        simp only [sub_re, sub_im, one_re, one_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, zero_add, add_zero]
        have h1 : (1 - Real.cos u) ^ 2 + Real.sin u ^ 2 = 2 - 2 * Real.cos u := by
          nlinarith [Real.cos_sq_add_sin_sq u]
        have hcos : Real.cos u = Real.cos (u / 2) ^ 2 - Real.sin (u / 2) ^ 2 := by
          simpa [two_mul] using Real.cos_two_mul' (u / 2)
        have hcs := Real.cos_sq_add_sin_sq (u / 2); rw [mul_pow, sq_abs]; nlinarith
      nlinarith [_root_.norm_nonneg (1 - Complex.exp (Complex.I * (u : ℂ))),
        abs_nonneg (Real.sin (u / 2))]
  have hbound_pos : ∀ u : ℝ, 0 < u → u ≤ Real.pi →
      g u ≤ (2 / Real.pi) ^ (-p) * u ^ (-p) := fun u hu0 huπ ↦ by
    dsimp [g]
    rw [hnorm_u u, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)),
      ← Real.mul_rpow (by positivity) hu0.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [Real.mul_le_sin (by linarith : 0 ≤ u / 2) (by linarith : u / 2 ≤ Real.pi / 2)])
      (by linarith)
  have hint_rpow : IntervalIntegrable (fun u : ℝ ↦ (2 / Real.pi) ^ (-p) * u ^ (-p))
      volume 0 Real.pi :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -p)).const_mul _
  have hg_even : ∀ u : ℝ, g (-u) = g u := fun u ↦ by
    dsimp [g]; rw [hnorm_u (-u), hnorm_u u, neg_div, Real.sin_neg, abs_neg]
  have hint_g_pos : IntervalIntegrable g volume 0 Real.pi := by
    refine hint_rpow.mono_fun' ?_ ?_
    · have hcont : ContinuousOn g (Ioc 0 Real.pi) :=
        ((continuous_const.sub (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).norm.continuousOn).rpow_const
          fun u hu ↦ Or.inl <| by
            have hu1 := hu.1; have hu2 := hu.2; have hpi := Real.pi_pos
            dsimp; rw [hnorm_u u, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith)
              (by linarith))]
            exact ne_of_gt (mul_pos zero_lt_two (lt_of_lt_of_le (by positivity)
              (Real.mul_le_sin (by linarith : 0 ≤ u / 2) (by linarith : u / 2 ≤ Real.pi / 2))))
      rw [uIoc_of_le Real.pi_pos.le]; exact hcont.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      rw [uIoc_of_le Real.pi_pos.le] at hu
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) _)]
      exact hbound_pos u hu.1 hu.2
  have hint_g_neg : IntervalIntegrable g volume (-Real.pi) 0 := by
    have h := (hint_g_pos.comp_sub_left 0).symm; simp only [zero_sub, neg_zero] at h
    exact h.congr fun u _ ↦ hg_even u
  have hg_per_shift : Function.Periodic (fun t : ℝ ↦ g (t - c)) (2 * Real.pi) := fun t ↦ by
    dsimp only; rw [show t + 2 * Real.pi - c = (t - c) + 2 * Real.pi by ring, hg_per]
  have hint_g_shift : IntervalIntegrable (fun t : ℝ ↦ g (t - c)) volume (-Real.pi) Real.pi := by
    have h2 : IntervalIntegrable (fun t : ℝ ↦ g (t - c)) volume (-Real.pi + c)
        ((-Real.pi + c) + 2 * Real.pi) := by
      have h1 := (hint_g_neg.trans hint_g_pos).comp_sub_right c
      rwa [show Real.pi + c = (-Real.pi + c) + 2 * Real.pi by ring] at h1
    exact hg_per_shift.intervalIntegrable (mul_ne_zero two_ne_zero Real.pi_ne_zero) h2 _ _
  have h_ii : ∫ t in (-Real.pi)..Real.pi, g (t - c) ≤ (2 : ℝ) ^ (1 - p) * Real.pi / (1 - p) := by
    rw [intervalIntegral.integral_comp_sub_right g c]
    have h1 := hg_per.intervalIntegral_add_eq (-Real.pi - c) (-Real.pi)
    rw [show -Real.pi - c + 2 * Real.pi = Real.pi - c by ring,
      show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
    rw [h1, ← intervalIntegral.integral_add_adjacent_intervals hint_g_neg hint_g_pos,
      show ∫ u in (-Real.pi)..0, g u = ∫ u in (0 : ℝ)..Real.pi, g u by
        simpa [hg_even] using intervalIntegral.integral_comp_neg g (a := -Real.pi) (b := 0),
      ← two_mul]
    have hpos_le : ∫ u in (0 : ℝ)..Real.pi, g u ≤
        (2 / Real.pi) ^ (-p) * (Real.pi ^ (1 - p) / (1 - p)) := by
      refine (intervalIntegral.integral_mono_ae_restrict Real.pi_pos.le hint_g_pos hint_rpow
        ?_).trans_eq ?_
      · change ∀ᵐ u ∂volume.restrict (Icc 0 Real.pi), g u ≤ (2 / Real.pi) ^ (-p) * u ^ (-p)
        rw [ae_restrict_iff' measurableSet_Icc]
        refine Eventually.of_forall fun u hu ↦ ?_
        rcases eq_or_lt_of_le hu.1 with rfl | hu0
        · dsimp [g]; simp [Real.zero_rpow (by linarith : -p ≠ 0)]
        · exact hbound_pos u hu0 hu.2
      · rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < -p)),
          Real.zero_rpow (by linarith : -p + 1 ≠ 0), sub_zero]; ring_nf
    refine (mul_le_mul_of_nonneg_left hpos_le zero_le_two).trans_eq ?_
    rw [Real.div_rpow zero_le_two Real.pi_pos.le, Real.rpow_sub zero_lt_two, Real.rpow_one,
      Real.rpow_sub Real.pi_pos, Real.rpow_one, Real.rpow_neg zero_le_two,
      Real.rpow_neg Real.pi_pos.le]
    field_simp [(Real.rpow_pos_of_pos zero_lt_two p).ne',
      (Real.rpow_pos_of_pos Real.pi_pos p).ne', show 1 - p ≠ 0 by linarith, Real.pi_ne_zero]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo] at h_ii
  have hint_ioo : IntegrableOn (fun t : ℝ ↦ g (t - c)) (Ioo (-Real.pi) Real.pi) volume := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by linarith [Real.pi_pos])).mp hint_g_shift
  refine (le_of_eq ?_).trans (ENNReal.ofReal_le_ofReal h_ii)
  rw [ofReal_integral_eq_lintegral_ofReal hint_ioo
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)]
  refine lintegral_congr_ae ?_
  have hnull : volume (Set.range fun k : ℤ ↦ c + (k : ℝ) * (2 * Real.pi)) = 0 :=
    (Set.countable_range _).measure_zero volume
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with t ht
  have hpos_norm : 0 < ‖1 - Complex.exp (Complex.I * ((t - c : ℝ) : ℂ))‖ := by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ ht ?_)
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp heq.symm
    have him := congrArg Complex.im hk; simp [Complex.re_ofNat, Complex.im_ofNat] at him
    exact ⟨k, by linarith⟩
  dsimp [g]; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos_norm]

private lemma lintegral_glueWeight_angle_le {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) (σ : Fin n → Bool) (x : Fin n → ℝ) (u : ℂ) :
    (∫⁻ φ : Fin n → ℝ, ‖(∏ k : Fin n, glueWeight m (σ k) (φ k) (x k : ℂ)) * u‖ₑ ^ p
      ∂(Measure.pi fun _ : Fin n ↦ volume.restrict (Ioo (-Real.pi) Real.pi))) ≤
      ENNReal.ofReal ((((2 : ℝ) ^ (1 - p) * Real.pi) / (1 - p)) ^ n) * ‖u‖ₑ ^ p := by
  let μ1 : Measure ℝ := volume.restrict (Ioo (-Real.pi) Real.pi)
  have hfin1 : IsFiniteMeasure μ1 := ⟨by simp [μ1, Real.volume_Ioo]⟩
  have hrew : ∀ φ : Fin n → ℝ,
      ‖(∏ k : Fin n, glueWeight m (σ k) (φ k) (x k : ℂ)) * u‖ₑ ^ p ≤
        (∏ k : Fin n, ‖1 - Complex.exp (Complex.I *
          ((φ k - (m : ℝ) * (2 * Real.arctan (x k)) : ℝ) : ℂ))‖ₑ ^ (-p)) * ‖u‖ₑ ^ p :=
    fun φ ↦ by
      rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, enorm_finset_prod,
        ennreal_finset_prod_rpow _ _ hp0.le]
      refine mul_le_mul' (Finset.prod_le_prod fun k _ ↦ ?_) le_rfl
      by_cases h0 : ‖1 - Complex.exp (Complex.I *
          ((φ k - (m : ℝ) * (2 * Real.arctan (x k)) : ℝ) : ℂ))‖ = 0
      · rw [← ofReal_norm, norm_glueWeight_ofReal, h0, inv_zero, ENNReal.ofReal_zero,
          ENNReal.zero_rpow_of_pos hp0]; exact bot_le
      · have hpos := lt_of_le_of_ne (_root_.norm_nonneg _) (Ne.symm h0)
        rw [← ofReal_norm, norm_glueWeight_ofReal, ENNReal.ofReal_inv_of_pos hpos,
          ENNReal.inv_rpow, ← ENNReal.rpow_neg, ofReal_norm]
  calc (∫⁻ φ : Fin n → ℝ, ‖(∏ k : Fin n, glueWeight m (σ k) (φ k) (x k : ℂ)) * u‖ₑ ^ p
        ∂(Measure.pi fun _ : Fin n ↦ μ1))
      ≤ (∫⁻ φ : Fin n → ℝ, ∏ k : Fin n, ‖1 - Complex.exp (Complex.I *
          ((φ k - (m : ℝ) * (2 * Real.arctan (x k)) : ℝ) : ℂ))‖ₑ ^ (-p)
          ∂Measure.pi fun _ : Fin n ↦ μ1) * ‖u‖ₑ ^ p :=
        (lintegral_mono hrew).trans_eq
          (lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top))
    _ = (∏ k : Fin n, ∫⁻ t : ℝ, ‖1 - Complex.exp (Complex.I *
          ((t - (m : ℝ) * (2 * Real.arctan (x k)) : ℝ) : ℂ))‖ₑ ^ (-p) ∂μ1) * ‖u‖ₑ ^ p := by
        congr 1
        exact TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin n ↦ μ1)
          (f := fun k t ↦ ‖1 - Complex.exp (Complex.I *
            ((t - (m : ℝ) * (2 * Real.arctan (x k)) : ℝ) : ℂ))‖ₑ ^ (-p)) fun k ↦
          ((continuous_const.sub (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).comp
            (continuous_id.sub continuous_const)).eNorm.measurable.pow_const (-p)
    _ ≤ ENNReal.ofReal ((((2 : ℝ) ^ (1 - p) * Real.pi) / (1 - p)) ^ n) * ‖u‖ₑ ^ p := by
        refine (mul_le_mul' (Finset.prod_le_prod fun k _ ↦
          lintegral_Ioo_inv_one_sub_exp_rpow_le hp0 hp1 _) le_rfl).trans_eq ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow
          (div_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) Real.pi_pos.le)
            (sub_pos.mpr hp1).le)]

private lemma continuous_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Continuous (fun z : Fin n → ℂ ↦ MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add _ _ hp hq => simp only [map_add]; exact continuous_add.comp (hp.prodMk hq)
  | mul_X _ j hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact continuous_mul.comp (hp.prodMk (continuous_apply j))

private lemma measurable_shiftedRational {n N : ℕ} {α : Fin n → ℂ}
    {R : (Fin n → ℂ) → ℂ} (hR : R ∈ shiftedRationalClass n α N) : Measurable R := by
  obtain ⟨P, hP⟩ := hR
  rw [show R = fun z : Fin n → ℂ ↦ (∏ j : Fin n, ((z j + α j) ^ (N + 1))⁻¹) *
      MvPolynomial.eval (fun j ↦ (z j + α j)⁻¹) P from funext fun z ↦ by
    rw [hP z]; simp_rw [zpow_neg, ← Int.natCast_succ, zpow_natCast]]
  exact (Finset.measurable_prod Finset.univ fun j _ ↦
    (((measurable_pi_apply j).add measurable_const).pow_const (N + 1)).inv).mul
    ((continuous_mvPolynomial_eval P).measurable.comp
      (measurable_pi_iff.mpr fun j ↦ ((measurable_pi_apply j).add measurable_const).inv))

private lemma exists_good_angle_gluing_le {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {m : ℕ} {R_σ : (Fin n → Bool) → (Fin n → ℂ) → ℂ}
    (hR_meas : ∀ σ : Fin n → Bool, Measurable (R_σ σ))
    (hint_diff : ∀ σ : Fin n → Bool,
      Integrable (fun x : Fin n → ℝ ↦
        ‖R_σ σ (fun j ↦ (x j : ℂ)) - R_σ (fun _ ↦ true) (fun j ↦ (x j : ℂ))‖ ^ p) volume) :
    ∃ φ : Fin n → ℝ,
      (∀ k : Fin n, Complex.exp (Complex.I * (φ k : ℂ)) ≠ (-1 : ℂ) ^ m) ∧
      (∫⁻ x : Fin n → ℝ, ‖∑ σ : Fin n → Bool,
        (∏ k : Fin n, glueWeight m (σ k) (φ k) (x k : ℂ)) *
          (R_σ σ (fun j ↦ (x j : ℂ)) -
            R_σ (fun _ ↦ true) (fun j ↦ (x j : ℂ)))‖ₑ ^ p) ≤
        ENNReal.ofReal ((((2 : ℝ) ^ (1 - p) * Real.pi) / (1 - p)) ^ n *
          ∑ σ : Fin n → Bool, ∫ x : Fin n → ℝ,
            ‖R_σ σ (fun j ↦ (x j : ℂ)) - R_σ (fun _ ↦ true) (fun j ↦ (x j : ℂ))‖ ^ p) := by
  let σ₁ : Fin n → Bool := fun _ ↦ true
  let diffR : (Fin n → Bool) → (Fin n → ℝ) → ℂ := fun σ x ↦
    R_σ σ (fun j ↦ (x j : ℂ)) - R_σ σ₁ (fun j ↦ (x j : ℂ))
  let I : Set ℝ := Ioo (-Real.pi) Real.pi
  let box : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ I
  let S_bad : Set ℝ := {t : ℝ | Complex.exp (Complex.I * (t : ℂ)) = (-1 : ℂ) ^ m}
  have hS_cnt : S_bad.Countable :=
    (Set.countable_range fun k : ℤ ↦ (m : ℝ) * Real.pi + (k : ℝ) * (2 * Real.pi)).mono fun t ht ↦ by
      have hm1 : (-1 : ℂ) ^ m = Complex.exp (Complex.I * (((m : ℝ) * Real.pi : ℝ) : ℂ)) := by
        rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]; push_cast; congr 1; ring
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (ht.trans hm1)
      have him := congrArg Complex.im hk
      rw [show (k : ℂ) * (2 * Real.pi * Complex.I) =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring] at him
      simp [Complex.add_im, Complex.mul_im] at him; exact ⟨k, by linarith⟩
  let bad_φ : Set (Fin n → ℝ) := ⋃ k : Fin n, {φ : Fin n → ℝ | φ k ∈ S_bad}
  have hbad_null : volume bad_φ = 0 := measure_iUnion_null fun k ↦ by
    simpa only [Set.mem_ofPred_eq, not_not] using ae_iff.mp (ae_coord_notMem_of_countable k hS_cnt)
  let good_box : Set (Fin n → ℝ) := box \ bad_φ
  let μ1 : Measure ℝ := volume.restrict I
  let μbox : Measure (Fin n → ℝ) := volume.restrict box
  let μgood : Measure (Fin n → ℝ) := volume.restrict good_box
  have hμ1_univ : μ1 Set.univ = ENNReal.ofReal (2 * Real.pi) := by
    simp only [μ1, Measure.restrict_apply_univ, I, Real.volume_Ioo]; congr 1; ring
  have hfin1 : IsFiniteMeasure μ1 := ⟨by rw [hμ1_univ]; exact ENNReal.ofReal_lt_top⟩
  have hμbox_pi : μbox = Measure.pi fun _ : Fin n ↦ μ1 := by
    change (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).restrict
      (Set.pi Set.univ fun _ : Fin n ↦ I) = Measure.pi fun _ : Fin n ↦ volume.restrict I
    rw [Measure.restrict_pi_pi]
  have hμgood_univ : μgood Set.univ = ENNReal.ofReal ((2 * Real.pi) ^ n) := by
    rw [Measure.restrict_apply_univ, measure_sdiff_null hbad_null,
      show volume box = μbox Set.univ by simp [μbox], hμbox_pi, Measure.pi_univ,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, hμ1_univ,
      ← ENNReal.ofReal_pow (by positivity)]
  have hmeas_glue : ∀ σ : Fin n → Bool, Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
      (∏ k : Fin n, glueWeight m (σ k) (q.1 k) (q.2 k : ℂ)) * diffR σ q.2) := fun σ ↦ by
    refine (Finset.measurable_prod Finset.univ fun k _ ↦ ?_).mul ?_
    · unfold glueWeight
      have hcay_m : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
          Complex.cayleyUHP (q.2 k : ℂ) ^ m) :=
        (((measurable_const.sub measurable_id).div (measurable_const.add measurable_id)).comp
          (Complex.measurable_ofReal.comp
            ((measurable_pi_apply k).comp measurable_snd))).pow_const m
      have hexp_m : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
          Complex.exp (Complex.I * (q.1 k : ℂ))) :=
        Complex.measurable_exp.comp (measurable_const.mul
          (Complex.measurable_ofReal.comp ((measurable_pi_apply k).comp measurable_fst)))
      cases σ k <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hcay_m.div (hcay_m.sub hexp_m)
      · exact hcay_m.inv.div (hcay_m.inv.sub hexp_m.inv)
    · have hreal2 : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
          fun j : Fin n ↦ (q.2 j : ℂ)) :=
        measurable_pi_iff.mpr fun j ↦
          Complex.measurable_ofReal.comp ((measurable_pi_apply j).comp measurable_snd)
      exact ((hR_meas σ).comp hreal2).sub ((hR_meas σ₁).comp hreal2)
  let G : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞ := fun q ↦
    ‖∑ σ : Fin n → Bool, (∏ k : Fin n, glueWeight m (σ k) (q.1 k) (q.2 k : ℂ)) *
      diffR σ q.2‖ₑ ^ p
  have hG_meas : Measurable G :=
    (Finset.measurable_sum Finset.univ fun σ _ ↦ hmeas_glue σ).eNorm.pow_const p
  let C1 : ℝ := (((2 : ℝ) ^ (1 - p) * Real.pi) / (1 - p)) ^ n
  have hC1_nn : 0 ≤ C1 := pow_nonneg
    (div_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) Real.pi_pos.le)
      (sub_pos.mpr hp1).le) n
  let B : ℝ := C1 * ∑ σ : Fin n → Bool, ∫ x : Fin n → ℝ, ‖diffR σ x‖ ^ p
  have hB_nn : 0 ≤ B := mul_nonneg hC1_nn (Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)
  have hton : (∫⁻ φ : Fin n → ℝ, ∫⁻ x : Fin n → ℝ, G (φ, x) ∂volume ∂μgood) ≤
      ENNReal.ofReal B := by
    calc (∫⁻ φ : Fin n → ℝ, ∫⁻ x : Fin n → ℝ, G (φ, x) ∂volume ∂μgood)
        ≤ ∫⁻ φ : Fin n → ℝ, ∫⁻ x : Fin n → ℝ, G (φ, x) ∂volume ∂μbox :=
          lintegral_mono' (Measure.restrict_mono Set.sdiff_subset le_rfl) le_rfl
      _ = ∫⁻ x : Fin n → ℝ, ∫⁻ φ : Fin n → ℝ, G (φ, x) ∂μbox ∂volume :=
          lintegral_lintegral_swap hG_meas.aemeasurable
      _ ≤ ∫⁻ x : Fin n → ℝ, ∑ σ : Fin n → Bool, ENNReal.ofReal C1 * ‖diffR σ x‖ₑ ^ p ∂volume := by
          refine lintegral_mono fun x ↦ ?_
          calc ∫⁻ φ : Fin n → ℝ, G (φ, x) ∂μbox
              ≤ ∫⁻ φ : Fin n → ℝ, ∑ σ : Fin n → Bool,
                  ‖(∏ k : Fin n, glueWeight m (σ k) (φ k) (x k : ℂ)) * diffR σ x‖ₑ ^ p ∂μbox :=
                lintegral_mono fun φ ↦ enorm_sum_rpow_le Finset.univ _ hp0 hp1.le
            _ = ∑ σ : Fin n → Bool, ∫⁻ φ : Fin n → ℝ,
                  ‖(∏ k : Fin n, glueWeight m (σ k) (φ k) (x k : ℂ)) * diffR σ x‖ₑ ^ p ∂μbox :=
                lintegral_finset_sum_aemeas Finset.univ fun σ _ ↦
                  (((hmeas_glue σ).comp (measurable_id.prodMk measurable_const)).eNorm.pow_const
                    p).aemeasurable
            _ ≤ ∑ σ : Fin n → Bool, ENNReal.ofReal C1 * ‖diffR σ x‖ₑ ^ p :=
                Finset.sum_le_sum fun σ _ ↦ by
                  rw [hμbox_pi]; exact lintegral_glueWeight_angle_le hp0 hp1 m σ x _
      _ = ∑ σ : Fin n → Bool, ENNReal.ofReal C1 * ∫⁻ x : Fin n → ℝ, ‖diffR σ x‖ₑ ^ p ∂volume := by
          rw [lintegral_finset_sum_aemeas Finset.univ fun σ _ ↦ ?_]
          · exact Finset.sum_congr rfl fun σ _ ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          · have hreal : Measurable (fun x : Fin n → ℝ ↦ fun j : Fin n ↦ (x j : ℂ)) :=
              measurable_pi_iff.mpr fun j ↦ Complex.measurable_ofReal.comp (measurable_pi_apply j)
            exact ((((hR_meas σ).comp hreal).sub ((hR_meas σ₁).comp hreal)).eNorm.pow_const
              p |>.const_mul _).aemeasurable
      _ = ENNReal.ofReal B := by
          have hint_eq : ∀ σ : Fin n → Bool,
              (∫⁻ x : Fin n → ℝ, ‖diffR σ x‖ₑ ^ p) = ENNReal.ofReal (∫ x, ‖diffR σ x‖ ^ p) :=
            fun σ ↦ by
              rw [ofReal_integral_eq_lintegral_ofReal (hint_diff σ)
                (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)]
              exact lintegral_congr fun x ↦ by
                rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp0.le]
          dsimp only [B]
          simp_rw [hint_eq, ← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
            integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p,
            ← ENNReal.ofReal_mul hC1_nn]
  have hex_φ : ∃ φ ∈ good_box, (∫⁻ x : Fin n → ℝ, G (φ, x)) ≤ ENNReal.ofReal B := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hgood0 : good_box = Set.univ :=
        Set.eq_univ_of_forall fun φ ↦ ⟨fun k _ ↦ k.elim0, by simp [bad_φ]⟩
      have hv0 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
        change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
        rw [Measure.pi_univ]; simp
      rw [lintegral_unique] at hton
      simp only [μgood, hgood0, Measure.restrict_univ, hv0, mul_one] at hton
      exact ⟨default, by simp [hgood0], hton⟩
    · by_contra hall; push Not at hall
      by_cases hB0 : B = 0
      · rw [hB0, ENNReal.ofReal_zero] at hton hall
        have hae0 : (fun φ : Fin n → ℝ ↦ ∫⁻ x : Fin n → ℝ, G (φ, x)) =ᵐ[μgood] 0 :=
          (lintegral_eq_zero_iff' hG_meas.lintegral_prod_right'.aemeasurable).mp
            (le_antisymm hton bot_le)
        have hgood_meas : MeasurableSet good_box :=
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).diff
            (MeasurableSet.iUnion fun k ↦ hS_cnt.measurableSet.preimage (measurable_pi_apply k))
        have hsub : good_box ⊆
            {φ : Fin n → ℝ | ¬ (φ ∈ good_box → ∫⁻ x : Fin n → ℝ, G (φ, x) = 0)} :=
          fun φ hφ himp ↦ (hall φ hφ).ne' (himp hφ)
        have hnull : volume good_box = 0 :=
          measure_mono_null hsub (ae_iff.mp ((ae_restrict_iff' hgood_meas).mp hae0))
        exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          (hμgood_univ.symm.trans (by simp [μgood, hnull]))
      · have hG_int_meas : Measurable (fun φ : Fin n → ℝ ↦ ∫⁻ x : Fin n → ℝ, G (φ, x)) :=
          hG_meas.lintegral_prod_right'
        have hS_meas : MeasurableSet
            {φ : Fin n → ℝ | ENNReal.ofReal B ≤ ∫⁻ x : Fin n → ℝ, G (φ, x)} :=
          measurableSet_le measurable_const hG_int_meas
        have hbox_meas : μgood Set.univ ≤
            μgood {φ : Fin n → ℝ | ENNReal.ofReal B ≤ ∫⁻ x : Fin n → ℝ, G (φ, x)} := by
          dsimp [μgood]; rw [Measure.restrict_apply_univ, Measure.restrict_apply hS_meas]
          exact measure_mono fun φ hφ ↦ ⟨(hall φ hφ).le, hφ⟩
        have hle1 : ENNReal.ofReal B * μgood Set.univ ≤ ENNReal.ofReal B :=
          (mul_le_mul_of_nonneg_left hbox_meas (by simp)).trans
            ((mul_meas_ge_le_lintegral₀ hG_int_meas.aemeasurable (ENNReal.ofReal B)).trans hton)
        rw [hμgood_univ, ← ENNReal.ofReal_mul hB_nn, ENNReal.ofReal_le_ofReal_iff hB_nn] at hle1
        have hgt1 : 1 < (2 * Real.pi) ^ n := one_lt_pow₀ (by linarith [Real.two_le_pi]) hn.ne'
        nlinarith [lt_of_le_of_ne hB_nn (Ne.symm hB0)]
  obtain ⟨φ, hφ_good, hφ_le⟩ := hex_φ
  refine ⟨φ, fun k hk ↦ hφ_good.2 (Set.mem_iUnion.mpr ⟨k, hk⟩), hφ_le⟩

end AngleAveraging

section GluingPolynomialAndPoles

private noncomputable def glueDenomPoly (m : ℕ) (φ_k : ℝ) : ℂ[X] :=
  (Polynomial.C Complex.I - Polynomial.X) ^ m -
    Polynomial.C (Complex.exp (Complex.I * (φ_k : ℂ))) *
      (Polynomial.C Complex.I + Polynomial.X) ^ m

private lemma glueDenomPoly_eval (m : ℕ) (φ_k z : ℝ) :
    (glueDenomPoly m φ_k).eval (z : ℂ) =
      (Complex.I - (z : ℂ)) ^ m -
        Complex.exp (Complex.I * (φ_k : ℂ)) * (Complex.I + (z : ℂ)) ^ m := by
  simp [glueDenomPoly]

private lemma glueDenomPoly_natDegree_and_leadingCoeff {m : ℕ} (φ_k : ℝ)
    (hne : Complex.exp (Complex.I * (φ_k : ℂ)) ≠ (-1 : ℂ) ^ m) :
    (glueDenomPoly m φ_k).natDegree = m ∧ glueDenomPoly m φ_k ≠ 0 ∧
      (glueDenomPoly m φ_k).leadingCoeff = (-1 : ℂ) ^ m - Complex.exp (Complex.I * (φ_k : ℂ)) := by
  let e := Complex.exp (Complex.I * (φ_k : ℂ))
  let p1 : ℂ[X] := (Polynomial.X - Polynomial.C Complex.I) ^ m
  let p2 : ℂ[X] := (Polynomial.X + Polynomial.C Complex.I) ^ m
  have hp1_mon : p1.Monic := (Polynomial.monic_X_sub_C Complex.I).pow m
  have hp2_mon : p2.Monic := by
    simpa [p2, sub_neg_eq_add] using (Polynomial.monic_X_sub_C (-Complex.I)).pow m
  have hp1_deg : p1.natDegree = m := by
    rw [show p1 = (Polynomial.X - Polynomial.C Complex.I) ^ m from rfl,
      (Polynomial.monic_X_sub_C Complex.I).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hp2_deg : p2.natDegree = m := by
    rw [show p2 = (Polynomial.X - Polynomial.C (-Complex.I)) ^ m by simp [p2, sub_neg_eq_add],
      (Polynomial.monic_X_sub_C (-Complex.I)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hD_eq : glueDenomPoly m φ_k = Polynomial.C ((-1 : ℂ) ^ m) * p1 - Polynomial.C e * p2 := by
    have hsub : Polynomial.C Complex.I - Polynomial.X =
        -(Polynomial.X - Polynomial.C Complex.I) := by ring
    dsimp [glueDenomPoly, p1, p2, e]
    rw [hsub, neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← Polynomial.C_neg,
      ← Polynomial.C_pow, add_comm (Polynomial.C Complex.I)]
  have hp1_c : p1.coeff m = 1 := by simpa [hp1_deg] using hp1_mon.coeff_natDegree
  have hp2_c : p2.coeff m = 1 := by simpa [hp2_deg] using hp2_mon.coeff_natDegree
  have hcoeff_m : (glueDenomPoly m φ_k).coeff m = (-1 : ℂ) ^ m - e := by
    rw [hD_eq, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      hp1_c, hp2_c, mul_one, mul_one]
  have hcoeff_ne : (glueDenomPoly m φ_k).coeff m ≠ 0 := hcoeff_m ▸ sub_ne_zero.mpr hne.symm
  have hdeg_le : (glueDenomPoly m φ_k).natDegree ≤ m :=
    hD_eq ▸ (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans hp1_deg.le)
        ((Polynomial.natDegree_C_mul_le _ _).trans hp2_deg.le))
  have hdeg_eq : (glueDenomPoly m φ_k).natDegree = m :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
  exact ⟨hdeg_eq, fun h0 ↦ by simp [h0] at hcoeff_ne,
    by rw [Polynomial.leadingCoeff, hdeg_eq, hcoeff_m]⟩

private lemma glueDenomPoly_root_real_and_simple {m : ℕ} (hm : 1 ≤ m) (φ_k : ℝ) {a : ℂ}
    (ha : (glueDenomPoly m φ_k).eval a = 0) :
    a.im = 0 ∧ (glueDenomPoly m φ_k).derivative.eval a ≠ 0 := by
  set e := Complex.exp (Complex.I * (φ_k : ℂ))
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have heq : (Complex.I - a) ^ m = e * (Complex.I + a) ^ m := by
    simp only [glueDenomPoly, eval_sub, eval_pow, eval_mul, eval_C, eval_add, eval_X] at ha
    exact sub_eq_zero.mp ha
  have hIadd : Complex.I + a ≠ 0 := fun h0 ↦ by
    have ha_eq : a = -Complex.I := eq_neg_of_add_eq_zero_right h0
    rw [h0, zero_pow (by omega : m ≠ 0), mul_zero, show Complex.I - a = 2 * Complex.I by
      rw [ha_eq]; ring] at heq
    exact pow_ne_zero m (mul_ne_zero two_ne_zero Complex.I_ne_zero) heq
  have him : a.im = 0 := by
    have hdiv : ((Complex.I - a) / (Complex.I + a)) ^ m = e := by
      rw [div_pow, div_eq_iff (pow_ne_zero m hIadd)]; exact heq
    have hnorm1 : ‖(Complex.I - a) / (Complex.I + a)‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (_root_.norm_nonneg _) (by omega : m ≠ 0)).mp
        (by rw [← norm_pow, hdiv, norm_exp_I_mul_ofReal φ_k])
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hIadd)] at hnorm1
    have hsq : ‖Complex.I - a‖ ^ 2 = ‖Complex.I + a‖ ^ 2 := by rw [hnorm1]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hsq
    simp only [sub_re, sub_im, add_re, add_im, Complex.I_re, Complex.I_im, zero_sub, zero_add]
      at hsq
    linarith
  refine ⟨him, fun hderiv ↦ ?_⟩
  have hder_eval : (glueDenomPoly m φ_k).derivative.eval a =
      -(m : ℂ) * (Complex.I - a) ^ (m - 1) - e * ((m : ℂ) * (Complex.I + a) ^ (m - 1)) := by
    dsimp [glueDenomPoly]
    simp only [derivative_sub, derivative_C_mul, derivative_pow, derivative_add,
      derivative_C, derivative_X, zero_sub, zero_add, eval_sub, eval_mul, eval_neg,
      eval_one, eval_pow, eval_C, eval_add, eval_X]; ring
  rw [hder_eval] at hderiv
  have hrel : (Complex.I - a) ^ (m - 1) = -e * (Complex.I + a) ^ (m - 1) := by
    have h0 : (m : ℂ) * ((Complex.I - a) ^ (m - 1) + e * (Complex.I + a) ^ (m - 1)) = 0 := by
      linear_combination -hderiv
    linear_combination (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  have hm_pow1 : ∀ w : ℂ, w ^ m = w * w ^ (m - 1) := fun w ↦ by
    conv_lhs => rw [show m = 1 + (m - 1) by omega, pow_add, pow_one]
  have hcomb : (Complex.I - a) * (-e * (Complex.I + a) ^ (m - 1)) =
      e * (Complex.I + a) * (Complex.I + a) ^ (m - 1) := by
    rw [← hrel, ← hm_pow1 (Complex.I - a), heq, hm_pow1 (Complex.I + a)]; ring
  have hlin : (Complex.I - a) * (-1 : ℂ) = Complex.I + a :=
    sub_eq_zero.mp ((mul_eq_zero.mp (show (e * (Complex.I + a) ^ (m - 1)) *
      ((Complex.I - a) * (-1 : ℂ) - (Complex.I + a)) = 0 by linear_combination hcomb)).resolve_left
      (mul_ne_zero he (pow_ne_zero _ hIadd)))
  exact (mul_ne_zero two_ne_zero Complex.I_ne_zero) (by linear_combination -hlin)

private lemma exists_poles_of_glueDenomPoly {m : ℕ} (hm : 1 ≤ m) (φ_k : ℝ)
    (hne : Complex.exp (Complex.I * (φ_k : ℂ)) ≠ (-1 : ℂ) ^ m) :
    ∃ poles_k : Fin m → ℝ, Function.Injective poles_k ∧
      ∀ z : ℂ, (glueDenomPoly m φ_k).eval z =
        (glueDenomPoly m φ_k).leadingCoeff * ∏ j : Fin m, (z - (poles_k j : ℂ)) := by
  let D := glueDenomPoly m φ_k
  obtain ⟨hdeg, hD_ne, _⟩ := glueDenomPoly_natDegree_and_leadingCoeff φ_k hne
  have hsplits : D.Splits := IsAlgClosed.splits D
  have hcard : D.roots.card = m := by rw [← hsplits.natDegree_eq_card_roots, hdeg]
  have hnodup : D.roots.Nodup := by
    refine Multiset.nodup_iff_count_le_one.mpr fun a ↦ ?_
    rw [Polynomial.count_roots]
    by_cases ha : D.IsRoot a
    · have hnot : ¬ (1 < D.rootMultiplicity a) := by
        rw [Polynomial.one_lt_rootMultiplicity_iff_isRoot hD_ne]
        exact fun ⟨_, hder⟩ ↦ (glueDenomPoly_root_real_and_simple hm φ_k ha).2 hder
      omega
    · rw [Polynomial.rootMultiplicity_eq_zero ha]; exact Nat.zero_le 1
  let e : Fin m ≃ D.roots.toFinset :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hnodup, hcard])).symm
  let poles_k : Fin m → ℝ := fun j ↦ (e j : ℂ).re
  have hcoe_pole : ∀ j : Fin m, (poles_k j : ℂ) = (e j : ℂ) := fun j ↦ by
    have him := (glueDenomPoly_root_real_and_simple hm φ_k
      ((Polynomial.mem_roots hD_ne).mp (Multiset.mem_toFinset.mp (e j).2))).1
    exact Complex.ext rfl (by simp [him])
  refine ⟨poles_k, fun j₁ j₂ hij ↦ e.injective (Subtype.ext (by
    rw [← hcoe_pole j₁, ← hcoe_pole j₂, hij])), fun z ↦ ?_⟩
  rw [hsplits.eval_eq_prod_roots z]; congr 1
  calc (D.roots.map (z - ·)).prod
      = (D.roots.toFinset.val.map (z - ·)).prod := by rw [Multiset.toFinset_val, hnodup.dedup]
    _ = ∏ a ∈ D.roots.toFinset, (z - a) := (Finset.prod_eq_multiset_prod D.roots.toFinset _).symm
    _ = ∏ a : D.roots.toFinset, (z - (a : ℂ)) := (Finset.prod_coe_sort D.roots.toFinset _).symm
    _ = ∏ j : Fin m, (z - (e j : ℂ)) := (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm
    _ = ∏ j : Fin m, (z - (poles_k j : ℂ)) :=
        Finset.prod_congr rfl fun j _ ↦ by rw [hcoe_pole j]

private lemma inv_zpow_mul_inv_pow (w : ℂ) (N a : ℕ) :
    w ^ (-(N + 1 : ℤ)) * (w⁻¹) ^ a = (w ^ (N + 1 + a))⁻¹ := by
  rw [zpow_neg, show (N + 1 : ℤ) = ((N + 1 : ℕ) : ℤ) by rfl, zpow_natCast, inv_pow,
    ← mul_inv, ← pow_add]

private lemma glueWeight_mul_shifted_inv_pow {m N a : ℕ} (ha : N + 1 + a ≤ m)
    (b : Bool) (φ_k x_k : ℝ) (hD_ne : (glueDenomPoly m φ_k).eval (x_k : ℂ) ≠ 0) :
    glueWeight m b φ_k (x_k : ℂ) *
        (((x_k : ℂ) + (Complex.octantSign b : ℂ) * Complex.I) ^ (-(N + 1 : ℤ)) *
          (((x_k : ℂ) + (Complex.octantSign b : ℂ) * Complex.I)⁻¹) ^ a) =
      (if b then
          (-Complex.exp (Complex.I * (φ_k : ℂ))) * (Complex.I + (x_k : ℂ)) ^ (m - (N + 1 + a))
        else
          (-1 : ℂ) ^ (N + 1 + a) * (Complex.I - (x_k : ℂ)) ^ (m - (N + 1 + a))) /
        (glueDenomPoly m φ_k).eval (x_k : ℂ) := by
  set ξ : ℂ := (x_k : ℂ); set e : ℂ := Complex.exp (Complex.I * (φ_k : ℂ))
  have hIadd := add_I_ne_zero x_k; have hIsub := sub_I_ne_zero x_k
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have hD_val : (glueDenomPoly m φ_k).eval ξ = (Complex.I - ξ) ^ m - e * (Complex.I + ξ) ^ m :=
    glueDenomPoly_eval m φ_k x_k
  rw [hD_val] at hD_ne ⊢
  cases b
  · simp only [glueWeight, Bool.false_eq_true, ↓reduceIte, Complex.octantSign_false,
      Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, Complex.cayleyUHP_def]
    have hpow_m : (Complex.I - ξ) ^ m =
        (Complex.I - ξ) ^ (m - (N + 1 + a)) * (Complex.I - ξ) ^ (N + 1 + a) := by
      rw [← pow_add, Nat.sub_add_cancel ha]
    have hden_w : (Complex.I - ξ) ^ m / (Complex.I + ξ) ^ m - e ≠ 0 := fun h0 ↦ hD_ne <| by
      have h1 := congr_arg (· * (Complex.I + ξ) ^ m) h0
      rwa [sub_mul, div_mul_cancel₀ _ (pow_ne_zero m hIadd), zero_mul] at h1
    have h_gw : ((Complex.I - ξ) / (Complex.I + ξ)) ^ m /
        (((Complex.I - ξ) / (Complex.I + ξ)) ^ m - e) =
        (Complex.I - ξ) ^ m / ((Complex.I - ξ) ^ m - e * (Complex.I + ξ) ^ m) := by
      have hp := pow_ne_zero m hIadd
      rw [div_pow, div_eq_div_iff hden_w hD_ne]
      apply mul_right_cancel₀ hp
      calc
        ((Complex.I - ξ) ^ m / (Complex.I + ξ) ^ m) *
              ((Complex.I - ξ) ^ m - e * (Complex.I + ξ) ^ m) * (Complex.I + ξ) ^ m
            = ((Complex.I - ξ) ^ m / (Complex.I + ξ) ^ m * (Complex.I + ξ) ^ m) *
                ((Complex.I - ξ) ^ m - e * (Complex.I + ξ) ^ m) := by ring
        _ = (Complex.I - ξ) ^ m * ((Complex.I - ξ) ^ m - e * (Complex.I + ξ) ^ m) := by
              rw [div_mul_cancel₀ _ hp]
        _ = (Complex.I - ξ) ^ m *
              ((Complex.I - ξ) ^ m / (Complex.I + ξ) ^ m * (Complex.I + ξ) ^ m -
                e * (Complex.I + ξ) ^ m) := by rw [div_mul_cancel₀ _ hp]
        _ = (Complex.I - ξ) ^ m * ((Complex.I - ξ) ^ m / (Complex.I + ξ) ^ m - e) *
              (Complex.I + ξ) ^ m := by ring
    have hneg1_inv : ((-1 : ℂ) ^ (N + 1 + a))⁻¹ = (-1 : ℂ) ^ (N + 1 + a) :=
      inv_eq_of_mul_eq_one_left (by rw [← mul_pow, neg_one_mul, neg_neg, one_pow])
    have h_sh : (-(Complex.I - ξ)) ^ (-(N + 1 : ℤ)) * ((-(Complex.I - ξ))⁻¹) ^ a =
        (-1 : ℂ) ^ (N + 1 + a) * ((Complex.I - ξ) ^ (N + 1 + a))⁻¹ := by
      rw [inv_zpow_mul_inv_pow, neg_eq_neg_one_mul (Complex.I - ξ), mul_pow, mul_inv, hneg1_inv]
    rw [h_gw, show ξ + -Complex.I = -(Complex.I - ξ) by ring, h_sh]
    conv_lhs => lhs; lhs; rw [hpow_m]
    rw [← div_eq_mul_inv ((-1 : ℂ) ^ (N + 1 + a)) _, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hD_ne (pow_ne_zero (N + 1 + a) hIsub)) hD_ne]
    ring
  · simp only [glueWeight, ↓reduceIte, Complex.octantSign_true, Complex.ofReal_one, one_mul,
      Complex.cayleyUHP_def]
    have hpow_m : (Complex.I + ξ) ^ m =
        (Complex.I + ξ) ^ (m - (N + 1 + a)) * (Complex.I + ξ) ^ (N + 1 + a) := by
      rw [← pow_add, Nat.sub_add_cancel ha]
    have hden_w : (Complex.I + ξ) ^ m / (Complex.I - ξ) ^ m - e⁻¹ ≠ 0 := fun h0 ↦ hD_ne <| by
      have h1 := congr_arg (· * (Complex.I - ξ) ^ m) h0
      rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero m hIsub), zero_mul] at h1
      have h2 := congr_arg (e * ·) h1
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ he, one_mul, mul_zero] at h2
      linear_combination -h2
    have h_gw : (((Complex.I - ξ) / (Complex.I + ξ)) ^ m)⁻¹ /
        ((((Complex.I - ξ) / (Complex.I + ξ)) ^ m)⁻¹ - e⁻¹) =
        (-e * (Complex.I + ξ) ^ m) / ((Complex.I - ξ) ^ m - e * (Complex.I + ξ) ^ m) := by
      have hp := pow_ne_zero m hIsub
      rw [div_pow, inv_div, div_eq_div_iff hden_w hD_ne]
      apply mul_right_cancel₀ (mul_ne_zero hp he)
      calc
        ((Complex.I + ξ) ^ m / (Complex.I - ξ) ^ m) *
              ((Complex.I - ξ) ^ m - e * (Complex.I + ξ) ^ m) * ((Complex.I - ξ) ^ m * e)
            = (((Complex.I + ξ) ^ m / (Complex.I - ξ) ^ m) * (Complex.I - ξ) ^ m) *
                e * ((Complex.I - ξ) ^ m - e * (Complex.I + ξ) ^ m) := by ring
        _ = (Complex.I + ξ) ^ m * e * ((Complex.I - ξ) ^ m - e * (Complex.I + ξ) ^ m) := by
              rw [div_mul_cancel₀ _ hp]
        _ = (-e * (Complex.I + ξ) ^ m) *
              (((Complex.I + ξ) ^ m / (Complex.I - ξ) ^ m) * (Complex.I - ξ) ^ m * e -
                (e⁻¹ * e) * (Complex.I - ξ) ^ m) := by
              rw [div_mul_cancel₀ _ hp, inv_mul_cancel₀ he]; ring
        _ = (-e * (Complex.I + ξ) ^ m) * ((Complex.I + ξ) ^ m / (Complex.I - ξ) ^ m - e⁻¹) *
              ((Complex.I - ξ) ^ m * e) := by ring
    rw [h_gw, add_comm ξ Complex.I, inv_zpow_mul_inv_pow]
    conv_lhs => lhs; lhs; rhs; rw [hpow_m]
    rw [← one_div ((Complex.I + ξ) ^ (N + 1 + a)), div_mul_div_comm, mul_one,
      div_eq_div_iff (mul_ne_zero hD_ne (pow_ne_zero (N + 1 + a) hIadd)) hD_ne]
    ring

private lemma degreeOf_C_add_or_sub_X {n : ℕ} (sg : Bool) (k k₀ : Fin n) :
    ((if sg then MvPolynomial.C Complex.I + MvPolynomial.X k
      else MvPolynomial.C Complex.I - MvPolynomial.X k) :
      MvPolynomial (Fin n) ℂ).degreeOf k₀ ≤ if k = k₀ then 1 else 0 := by
  have hX : (MvPolynomial.X k : MvPolynomial (Fin n) ℂ).degreeOf k₀ ≤ if k = k₀ then 1 else 0 := by
    by_cases h : k = k₀
    · simp [h]
    · simp [h, MvPolynomial.degreeOf_X_of_ne (Ne.symm h)]
  have hnegX : (-MvPolynomial.X k : MvPolynomial (Fin n) ℂ).degreeOf k₀ ≤
      if k = k₀ then 1 else 0 := by
    rw [neg_eq_neg_one_mul, ← MvPolynomial.C_1, ← map_neg]
    exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans hX
  cases sg <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [sub_eq_add_neg]; exact (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le (by simp) hnegX)
  · exact (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le (by simp) hX)

private lemma exists_realPoleRationalSpec_of_good_angle {n N : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hNp : 1 < ((N + 1 : ℕ) : ℝ) * p)
    (R_σ : (Fin n → Bool) → (Fin n → ℂ) → ℂ) (P_σ : (Fin n → Bool) → MvPolynomial (Fin n) ℂ)
    (hP_σ : ∀ (σ : Fin n → Bool) (z : Fin n → ℂ),
      R_σ σ z = (∏ j : Fin n, (z j + (Complex.octantSign (σ j) : ℂ) * Complex.I) ^ (-(N + 1 : ℤ))) *
        MvPolynomial.eval (fun j ↦ (z j + (Complex.octantSign (σ j) : ℂ) * Complex.I)⁻¹) (P_σ σ))
    {m : ℕ} (hm_ge : ∀ (σ : Fin n → Bool) (j : Fin n), N + 1 + (P_σ σ).degreeOf j ≤ m)
    (hm1 : 1 ≤ m)
    (φ : Fin n → ℝ) (hφ : ∀ k : Fin n, Complex.exp (Complex.I * (φ k : ℂ)) ≠ (-1 : ℂ) ^ m) :
    ∃ spec : RealPoleRationalSpec n p,
      ∀ᵐ x : Fin n → ℝ ∂volume,
        (∀ k : Fin n, (glueDenomPoly m (φ k)).eval (x k : ℂ) ≠ 0) ∧
        spec.evalReal x = ∑ σ : Fin n → Bool,
          (∏ k : Fin n, glueWeight m (σ k) (φ k) (x k : ℂ)) * R_σ σ (fun j ↦ (x j : ℂ)) := by
  have hD_info : ∀ k : Fin n,
      (glueDenomPoly m (φ k)).leadingCoeff ≠ 0 ∧
      ∃ poles_k : Fin m → ℝ, Function.Injective poles_k ∧
        ∀ z : ℂ, (glueDenomPoly m (φ k)).eval z =
          (glueDenomPoly m (φ k)).leadingCoeff * ∏ j : Fin m, (z - (poles_k j : ℂ)) := fun k ↦
    ⟨Polynomial.leadingCoeff_ne_zero.mpr
        (glueDenomPoly_natDegree_and_leadingCoeff (φ k) (hφ k)).2.1,
      exists_poles_of_glueDenomPoly hm1 (φ k) (hφ k)⟩
  let poles : Fin n → Fin m → ℝ := fun k ↦ (hD_info k).2.choose
  have hD_fac : ∀ (k : Fin n) (z : ℂ), (glueDenomPoly m (φ k)).eval z =
      (glueDenomPoly m (φ k)).leadingCoeff * ∏ j : Fin m, (z - (poles k j : ℂ)) :=
    fun k ↦ (hD_info k).2.choose_spec.2
  let L_prod : ℂ := ∏ k : Fin n, (glueDenomPoly m (φ k)).leadingCoeff
  have hL_ne : L_prod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hD_info k).1
  let termFactor : (Fin n → Bool) → (Fin n →₀ ℕ) → Fin n → MvPolynomial (Fin n) ℂ :=
    fun σ α k ↦
      if σ k then
        MvPolynomial.C (-Complex.exp (Complex.I * (φ k : ℂ))) *
          (MvPolynomial.C Complex.I + MvPolynomial.X k) ^ (m - (N + 1 + α k))
      else
        MvPolynomial.C ((-1 : ℂ) ^ (N + 1 + α k)) *
          (MvPolynomial.C Complex.I - MvPolynomial.X k) ^ (m - (N + 1 + α k))
  let P_num : MvPolynomial (Fin n) ℂ := MvPolynomial.C L_prod⁻¹ *
    ∑ σ : Fin n → Bool, ∑ α ∈ (P_σ σ).support,
      MvPolynomial.C ((P_σ σ).coeff α) * ∏ k : Fin n, termFactor σ α k
  have hdeg_le : ∀ k₀ : Fin n, P_num.degreeOf k₀ ≤ m - (N + 1) := fun k₀ ↦ by
    refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
      ((MvPolynomial.degreeOf_sum_le k₀ Finset.univ _).trans (Finset.sup_le fun σ _ ↦ ?_))
    refine (MvPolynomial.degreeOf_sum_le k₀ _ _).trans (Finset.sup_le fun α _ ↦ ?_)
    refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
      ((MvPolynomial.degreeOf_prod_le k₀ Finset.univ _).trans ?_)
    have hterm_deg : ∀ k : Fin n,
        (termFactor σ α k).degreeOf k₀ ≤ if k = k₀ then m - (N + 1 + α k) else 0 := fun k ↦ by
      have hbase := degreeOf_C_add_or_sub_X (σ k) k k₀
      have hpow_le : ∀ (q : MvPolynomial (Fin n) ℂ),
          q.degreeOf k₀ ≤ (if k = k₀ then 1 else 0) →
          (q ^ (m - (N + 1 + α k))).degreeOf k₀ ≤ if k = k₀ then m - (N + 1 + α k) else 0 :=
        fun q hq ↦ (MvPolynomial.degreeOf_pow_le _ _ _).trans <| by
          by_cases h : k = k₀
          · simp only [h, ↓reduceIte] at hq ⊢; simpa using Nat.mul_le_mul_left _ hq
          · simp only [h, ↓reduceIte, Nat.le_zero] at hq ⊢; rw [hq, mul_zero]
      dsimp only [termFactor]; cases hσk : σ k
      · simp only [hσk, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (hpow_le _ hbase)
      · simp only [hσk, ↓reduceIte] at hbase ⊢
        exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (hpow_le _ hbase)
    refine (Finset.sum_le_sum fun k _ ↦ hterm_deg k).trans ?_
    rw [Finset.sum_ite_eq' Finset.univ k₀ (fun k ↦ m - (N + 1 + α k))]
    simp [Nat.sub_le_sub_left (Nat.le_add_right _ _) m]
  have hdeg_bound : ∀ k : Fin n, mvDegInVar k P_num ≤ m := fun k ↦ by
    rw [mvDegInVar_def]; exact (hdeg_le k).trans (Nat.sub_le m _)
  have hexp_gt_one : ∀ k : Fin n, 1 < ((m - mvDegInVar k P_num : ℕ) : ℝ) * p := fun k ↦ by
    have hmN : N + 1 ≤ m := le_trans (Nat.le_add_right _ _) (hm_ge (fun _ ↦ true) k)
    have hle_deg := hdeg_le k; rw [← mvDegInVar_def] at hle_deg
    exact lt_of_lt_of_le hNp
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hp0.le)
  refine ⟨⟨m, P_num, poles, fun k ↦ (hD_info k).2.choose_spec.1, hdeg_bound, hexp_gt_one⟩, ?_⟩
  have hgood_x : ∀ k : Fin n, ∀ᵐ x : Fin n → ℝ ∂volume,
      (glueDenomPoly m (φ k)).eval (x k : ℂ) ≠ 0 := fun k ↦ by
    filter_upwards [ae_coord_notMem_of_countable k (Set.countable_range (poles k))] with x hx
    rw [hD_fac k (x k : ℂ)]
    exact mul_ne_zero (hD_info k).1 (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      sub_ne_zero.mpr (Complex.ofReal_injective.ne fun heq ↦ hx ⟨j, heq.symm⟩))
  filter_upwards [ae_all_iff.mpr hgood_x] with x hx
  refine ⟨hx, ?_⟩
  have heval_den : (∏ k : Fin n, (glueDenomPoly m (φ k)).eval (x k : ℂ)) =
      L_prod * ∏ k : Fin n, ∏ j : Fin m, ((x k : ℂ) - (poles k j : ℂ)) := by
    dsimp only [L_prod]; simp_rw [hD_fac, Finset.prod_mul_distrib]
  have hterm_prod : ∀ (σ : Fin n → Bool) (α : Fin n →₀ ℕ), α ∈ (P_σ σ).support →
      (∏ k : Fin n, glueWeight m (σ k) (φ k) (x k : ℂ)) *
        ((∏ k : Fin n, ((x k : ℂ) + (Complex.octantSign (σ k) : ℂ) * Complex.I) ^
          (-(N + 1 : ℤ))) *
          ∏ k : Fin n, (((x k : ℂ) + (Complex.octantSign (σ k) : ℂ) * Complex.I)⁻¹) ^ α k) =
      (MvPolynomial.eval (fun j ↦ (x j : ℂ)) (∏ k : Fin n, termFactor σ α k)) /
        ∏ k : Fin n, (glueDenomPoly m (φ k)).eval (x k : ℂ) := fun σ α hα ↦ by
    have hα_le : ∀ k : Fin n, N + 1 + α k ≤ m := fun k ↦ by
      have hk : α k ≤ (P_σ σ).degreeOf k := MvPolynomial.degreeOf_le_iff.mp le_rfl α hα
      have hmk := hm_ge σ k; omega
    calc (∏ k : Fin n, glueWeight m (σ k) (φ k) (x k : ℂ)) *
          ((∏ k : Fin n, ((x k : ℂ) + (Complex.octantSign (σ k) : ℂ) * Complex.I) ^
            (-(N + 1 : ℤ))) *
            ∏ k : Fin n, (((x k : ℂ) + (Complex.octantSign (σ k) : ℂ) * Complex.I)⁻¹) ^ α k)
        = ∏ k : Fin n, (glueWeight m (σ k) (φ k) (x k : ℂ) *
            (((x k : ℂ) + (Complex.octantSign (σ k) : ℂ) * Complex.I) ^ (-(N + 1 : ℤ)) *
              (((x k : ℂ) + (Complex.octantSign (σ k) : ℂ) * Complex.I)⁻¹) ^ α k)) := by
          simp_rw [← Finset.prod_mul_distrib]
      _ = ∏ k : Fin n, (MvPolynomial.eval (fun j ↦ (x j : ℂ)) (termFactor σ α k) /
            (glueDenomPoly m (φ k)).eval (x k : ℂ)) := by
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [glueWeight_mul_shifted_inv_pow (hα_le k) (σ k) (φ k) (x k) (hx k)]
          dsimp only [termFactor]; cases σ k <;> simp
      _ = (MvPolynomial.eval (fun j ↦ (x j : ℂ)) (∏ k : Fin n, termFactor σ α k)) /
            ∏ k : Fin n, (glueDenomPoly m (φ k)).eval (x k : ℂ) := by
          rw [Finset.prod_div_distrib, map_prod]
  have hsum_eq : ∑ σ : Fin n → Bool,
      (∏ k : Fin n, glueWeight m (σ k) (φ k) (x k : ℂ)) * R_σ σ (fun j ↦ (x j : ℂ)) =
      MvPolynomial.eval (fun j ↦ (x j : ℂ))
        (∑ σ : Fin n → Bool, ∑ α ∈ (P_σ σ).support,
          MvPolynomial.C ((P_σ σ).coeff α) * ∏ k : Fin n, termFactor σ α k) /
        ∏ k : Fin n, (glueDenomPoly m (φ k)).eval (x k : ℂ) := by
    rw [map_sum]; simp only [map_sum, map_mul, MvPolynomial.eval_C, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hP_σ σ, MvPolynomial.eval_eq']; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hcomm :
        (∏ k : Fin n, glueWeight m (σ k) (φ k) (x k : ℂ)) *
          ((∏ j : Fin n, ((x j : ℂ) + (Complex.octantSign (σ j) : ℂ) * Complex.I) ^
              (-(N + 1 : ℤ))) *
            ((P_σ σ).coeff α *
              ∏ i : Fin n, (((x i : ℂ) + (Complex.octantSign (σ i) : ℂ) * Complex.I)⁻¹) ^ α i)) =
          (P_σ σ).coeff α *
            ((∏ k : Fin n, glueWeight m (σ k) (φ k) (x k : ℂ)) *
              ((∏ k : Fin n, ((x k : ℂ) + (Complex.octantSign (σ k) : ℂ) * Complex.I) ^
                  (-(N + 1 : ℤ))) *
                ∏ k : Fin n,
                  (((x k : ℂ) + (Complex.octantSign (σ k) : ℂ) * Complex.I)⁻¹) ^ α k)) := by ring
    rw [hcomm, hterm_prod σ α hα, mul_div_assoc']
  rw [RealPoleRationalSpec.evalReal_def, hsum_eq, heval_den]
  dsimp only [P_num]; rw [map_mul, MvPolynomial.eval_C]
  have hprod_ne : ∏ k : Fin n, ∏ j : Fin m, ((x k : ℂ) - (poles k j : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
      (Finset.prod_ne_zero_iff.mp ((mul_ne_zero_iff.mp (hD_fac k (x k : ℂ) ▸ hx k)).2))
        j (Finset.mem_univ j)
  field_simp [hL_ne, hprod_ne]

end GluingPolynomialAndPoles

section MainTheorem

private lemma sum_glueWeight_eq_one_of_eval_ne_zero {n m : ℕ} (φ x : Fin n → ℝ)
    (hx : ∀ k : Fin n, (glueDenomPoly m (φ k)).eval (x k : ℂ) ≠ 0) :
    ∑ σ : Fin n → Bool, ∏ k : Fin n, glueWeight m (σ k) (φ k) (x k : ℂ) = 1 := by
  rw [← Fintype.prod_sum (fun k (b : Bool) ↦ glueWeight m b (φ k) (x k : ℂ))]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  rw [Fintype.sum_bool]
  refine glueWeight_true_add_false m (φ k)
    (by rw [Complex.cayleyUHP_ofReal_eq_circleChar]; exact pow_ne_zero m (Complex.exp_ne_zero _))
    fun heq ↦ hx k ?_
  rw [glueDenomPoly_eval]
  rw [Complex.cayleyUHP_def, div_pow,
    div_eq_iff (pow_ne_zero m (add_I_ne_zero (x k)))] at heq
  exact sub_eq_zero.mpr heq

/-- **Octant Rational Gluing** (Section 4): given $0 < p < 1$, $(N + 1) p > 1$, and $2^n$ shifted
rational functions $R_\sigma \in \mathfrak{R}_N(\sigma_1 i, \dots, \sigma_n i)$ with
$R_\sigma - R_{\sigma_1} \in L^p(\mathbb{R}^n)$, gluing via the Cayley partition of unity and
averaging over phase angles produces a simple-real-pole rational function
`spec : RealPoleRationalSpec n p` approximating $R_{\sigma_1}$ in $L^p(\mathbb{R}^n)$. -/
theorem exists_realPoleRationalSpec_gluing {n N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hNp : 1 < ((N + 1 : ℕ) : ℝ) * p)
    (R_σ : (Fin n → Bool) → (Fin n → ℂ) → ℂ)
    (hR_mem : ∀ σ : Fin n → Bool,
      R_σ σ ∈ shiftedRationalClass n (fun j ↦ (Complex.octantSign (σ j) : ℂ) * Complex.I) N)
    (hint_diff : ∀ σ : Fin n → Bool,
      Integrable (fun x : Fin n → ℝ ↦
        ‖R_σ σ (fun j ↦ (x j : ℂ)) - R_σ (fun _ ↦ true) (fun j ↦ (x j : ℂ))‖ ^ p) volume) :
    ∃ spec : RealPoleRationalSpec n p,
      ∫ x : Fin n → ℝ, ‖spec.evalReal x - R_σ (fun _ ↦ true) (fun j ↦ (x j : ℂ))‖ ^ p ≤
        (((2 : ℝ) ^ (1 - p) * Real.pi) / (1 - p)) ^ n *
          ∑ σ : Fin n → Bool, ∫ x : Fin n → ℝ,
            ‖R_σ σ (fun j ↦ (x j : ℂ)) - R_σ (fun _ ↦ true) (fun j ↦ (x j : ℂ))‖ ^ p := by
  choose P_σ hP_σ using hR_mem
  let m : ℕ := N + 1 +
    Finset.univ.sup (fun σ : Fin n → Bool ↦ Finset.univ.sup fun j : Fin n ↦ (P_σ σ).degreeOf j)
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hm_ge : ∀ (σ : Fin n → Bool) (j : Fin n), N + 1 + (P_σ σ).degreeOf j ≤ m := fun σ j ↦
    Nat.add_le_add_left ((Finset.le_sup (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun σ : Fin n → Bool ↦
        Finset.univ.sup fun j : Fin n ↦ (P_σ σ).degreeOf j) (Finset.mem_univ σ))) (N + 1)
  have hR_meas : ∀ σ : Fin n → Bool, Measurable (R_σ σ) := fun σ ↦
    measurable_shiftedRational (⟨P_σ σ, hP_σ σ⟩ : R_σ σ ∈ shiftedRationalClass _ _ N)
  obtain ⟨φ, hφ_good, hφ_le⟩ := exists_good_angle_gluing_le hp0 hp1 hR_meas hint_diff
  obtain ⟨spec, hspec_ae⟩ :=
    exists_realPoleRationalSpec_of_good_angle hp0 hNp R_σ P_σ hP_σ hm_ge hm1 φ hφ_good
  refine ⟨spec, ?_⟩
  let σ₁ : Fin n → Bool := fun _ ↦ true
  let B : ℝ := (((2 : ℝ) ^ (1 - p) * Real.pi) / (1 - p)) ^ n *
    ∑ σ : Fin n → Bool,
      ∫ x : Fin n → ℝ, ‖R_σ σ (fun j ↦ (x j : ℂ)) - R_σ σ₁ (fun j ↦ (x j : ℂ))‖ ^ p
  have hB_nn : 0 ≤ B := mul_nonneg
    (pow_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) Real.pi_pos.le)
      (sub_pos.mpr hp1).le) n)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)
  have hae_diff : ∀ᵐ x : Fin n → ℝ ∂volume,
      spec.evalReal x - R_σ σ₁ (fun j ↦ (x j : ℂ)) =
        ∑ σ : Fin n → Bool, (∏ k : Fin n, glueWeight m (σ k) (φ k) (x k : ℂ)) *
          (R_σ σ (fun j ↦ (x j : ℂ)) - R_σ σ₁ (fun j ↦ (x j : ℂ))) := by
    filter_upwards [hspec_ae] with x ⟨hx_ne, hx⟩
    have hsum1 := sum_glueWeight_eq_one_of_eval_ne_zero φ x hx_ne
    have h1 : (∑ σ : Fin n → Bool, ∏ k : Fin n, glueWeight m (σ k) (φ k) (x k : ℂ)) *
        R_σ σ₁ (fun j ↦ (x j : ℂ)) = R_σ σ₁ (fun j ↦ (x j : ℂ)) := by rw [hsum1, one_mul]
    conv_lhs => rw [hx, ← h1, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ by ring
  have hspec_meas : Measurable (fun x : Fin n → ℝ ↦
      spec.evalReal x - R_σ σ₁ (fun j ↦ (x j : ℂ))) := by
    have hreal : Measurable (fun x : Fin n → ℝ ↦ fun j : Fin n ↦ (x j : ℂ)) :=
      measurable_pi_iff.mpr fun j ↦ Complex.measurable_ofReal.comp (measurable_pi_apply j)
    have heval : Measurable spec.evalReal := by
      rw [show spec.evalReal = fun x : Fin n → ℝ ↦
          MvPolynomial.eval (fun k ↦ (x k : ℂ)) spec.P /
            ∏ k : Fin n, ∏ j : Fin spec.m, ((x k : ℂ) - (spec.poles k j : ℂ)) from
        funext spec.evalReal_def]
      exact ((continuous_mvPolynomial_eval spec.P).measurable.comp hreal).div
        (Finset.measurable_prod Finset.univ fun k _ ↦ Finset.measurable_prod Finset.univ fun j _ ↦
          (Complex.measurable_ofReal.comp (measurable_pi_apply k)).sub measurable_const)
    exact heval.sub ((hR_meas σ₁).comp hreal)
  have hlint_le : (∫⁻ x : Fin n → ℝ,
      ‖spec.evalReal x - R_σ σ₁ (fun j ↦ (x j : ℂ))‖ₑ ^ p) ≤ ENNReal.ofReal B :=
    (lintegral_congr_ae (hae_diff.mono fun x hx ↦ by rw [hx])).trans_le hφ_le
  have hint_spec : Integrable (fun x : Fin n → ℝ ↦
      ‖spec.evalReal x - R_σ σ₁ (fun j ↦ (x j : ℂ))‖ ^ p) volume := by
    refine ⟨(hspec_meas.norm.pow_const p).aestronglyMeasurable, ?_⟩
    dsimp [HasFiniteIntegral]
    rw [lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p),
        ← ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp0.le, ofReal_norm]]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hofReal : ENNReal.ofReal
      (∫ x : Fin n → ℝ, ‖spec.evalReal x - R_σ σ₁ (fun j ↦ (x j : ℂ))‖ ^ p) =
      ∫⁻ x : Fin n → ℝ, ‖spec.evalReal x - R_σ σ₁ (fun j ↦ (x j : ℂ))‖ₑ ^ p := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_spec
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)]
    exact lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp0.le]
  exact (ENNReal.ofReal_le_ofReal_iff hB_nn).mp (hofReal.trans_le hlint_le)

end MainTheorem

end Papers.arxiv_1711_04918
