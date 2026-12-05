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

public import Papers.arxiv_1711_04918.RationalTubeHardy

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.Monoid

/-!
# Simple-Real-Pole Rational Functions and $X^p \subseteq \bigcap_\sigma H^p_\sigma$

This module formalizes the first half of Section 4's Theorem 4.3 and Remark 3.1 from Guan-Tie Deng,
Hai-Chou Li, and Tao Qian, *"Hardy Space Decompositions of $L^p(\mathbb{R}^n)$ for $0<p<1$ with
Rational Approximation"* (`arXiv:1711.04918v1`):

1. `integrable_rpow_realPoleRationalSpec` and `memLp_realPoleRationalSpec`: every simple-real-pole
   rational function satisfying $(m - \max_k \deg_k P) p > 1$ belongs to $L^p(\mathbb{R}^n)$ for
   $0 < p < 1$.
2. `mem_inter_octantBoundaryHardy_of_realPoleRationalSpec` and
   `intersectionClosureSpace_subset_inter_octantBoundaryHardy`: the inclusion
   $X^p \subseteq \bigcap_{\sigma \in \{\pm 1\}^n} H^p_\sigma(\mathbb{R}^n)$ obtained from
   Corollary 3.1 and closedness of each $H^p_\sigma(\mathbb{R}^n)$.
3. `exists_nonzero_mem_realPoleRationalSet` and `exists_nonzero_mem_intersectionClosureSpace`:
   explicit nonzero elements of `realPoleRationalSet n p` and `intersectionClosureSpace n p` (and
   hence of $\bigcap_\sigma H^p_\sigma(\mathbb{R}^n)$), establishing non-triviality (Remark 3.1).

All declarations are isolated inside `namespace Papers.arxiv_1711_04918`.
-/

public section

open Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_1711_04918

section IntegrabilityAndInclusion

private lemma rpow_finset_sum_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hi0 : 0 ≤ f i := hf i (Finset.mem_insert_self i s)
    have hs0 : 0 ≤ ∑ j ∈ s, f j :=
      Finset.sum_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact (Real.rpow_add_le_add_rpow hi0 hs0 hp0.le hp1).trans
      (add_le_add le_rfl (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrableOn_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : Set α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) A μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) A μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_finset_prod' {α β : Type*} [TopologicalSpace α]
    [CommMonoid β] [TopologicalSpace β] [ContinuousMul β]
    {ι : Type*} (s : Finset ι) {f : ι → α → β} {a : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∏ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i s hi ih =>
    convert (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) using 1
    ext x; exact Finset.prod_insert hi

private lemma memLp_of_integrable_norm_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) {f : α → ℂ} (hm : AEStronglyMeasurable f μ)
    (hint : Integrable (fun x ↦ ‖f x‖ ^ p) μ) :
    MemLp f (ENNReal.ofReal p) μ := by
  refine memLp_iff.mpr ?_
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hm, eLpNorm',
    ENNReal.toReal_ofReal hp.le]
  have hlin : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)]
    exact lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le]
  rw [hlin]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) ENNReal.ofReal_ne_top

private lemma intervalIntegrable_abs_rpow {p : ℝ} (hp1 : p < 1) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ |x| ^ (-p)) volume a b := by
  have h0 : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun x : ℝ ↦ |x| ^ (-p)) volume 0 c := by
    intro c hc
    have hbase : IntervalIntegrable (fun x : ℝ ↦ x ^ (-p)) volume 0 c :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -p)
    refine hbase.congr_uIoo fun x hx ↦ ?_
    dsimp only
    rw [abs_of_pos (lt_of_eq_of_lt (min_eq_left hc).symm hx.1)]
  have h_zero : ∀ c : ℝ, IntervalIntegrable (fun x : ℝ ↦ |x| ^ (-p)) volume 0 c := by
    intro c
    rcases le_total 0 c with hc | hc
    · exact h0 c hc
    · have h1 := h0 (-c) (by linarith)
      have h2 : IntervalIntegrable (fun x : ℝ ↦ |-x| ^ (-p)) volume (-0) (-c) := by
        simpa [abs_neg] using h1
      exact (IntervalIntegrable.iff_comp_neg (a := 0) (b := c)).mpr h2
  exact (h_zero a).symm.trans (h_zero b)

private lemma integrableOn_Icc_abs_sub_rpow {p : ℝ} (hp1 : p < 1) {M : ℝ} (hM : 0 ≤ M)
    (c : ℝ) :
    IntegrableOn (fun t : ℝ ↦ |t - c| ^ (-p)) (Icc (-M) M) volume := by
  have h := (intervalIntegrable_abs_rpow hp1 (-M - c) (M - c)).comp_sub_right c
  rw [sub_add_cancel, sub_add_cancel] at h
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp h

private lemma integrableOn_abs_rpow_compl_Icc {r : ℝ} (hr : 1 < r) {M : ℝ} (hM : 0 < M) :
    IntegrableOn (fun t : ℝ ↦ |t| ^ (-r)) (Icc (-M) M)ᶜ volume := by
  have hpos : IntegrableOn (fun t : ℝ ↦ |t| ^ (-r)) (Ioi M) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -r < -1) hM).congr_fun
      (fun t ht ↦ by dsimp only; rw [abs_of_pos (lt_trans hM ht)]) measurableSet_Ioi
  have hneg : IntegrableOn (fun t : ℝ ↦ |t| ^ (-r)) (Iio (-M)) volume := by
    have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
      Measure.measurePreserving_neg volume
    have hcomp := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
      (s := Ioi M)).mpr hpos
    rw [show (Neg.neg : ℝ → ℝ) ⁻¹' Ioi M = Iio (-M) by ext x; simp] at hcomp
    exact hcomp.congr_fun (fun x _ ↦ by simp [abs_neg]) measurableSet_Iio
  rw [show (Icc (-M) M)ᶜ = Iio (-M) ∪ Ioi M by
    ext x; simp only [mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]]
  exact hneg.union hpos

private lemma measurable_oneD_simple_real_poles (m s : ℕ) (p : ℝ) (a : Fin m → ℝ) :
    Measurable (fun t : ℝ ↦ ‖(t : ℂ) ^ s / ∏ j : Fin m, ((t : ℂ) - (a j : ℂ))‖ ^ p) := by
  have hnum : Measurable (fun t : ℝ ↦ (t : ℂ) ^ s) :=
    (Complex.continuous_ofReal.pow s).measurable
  have hden : Measurable (fun t : ℝ ↦ ∏ j : Fin m, ((t : ℂ) - (a j : ℂ))) :=
    Finset.measurable_prod Finset.univ fun j _ ↦
      (Complex.continuous_ofReal.sub continuous_const).measurable
  exact ((hnum.div hden).norm).pow_const p

private lemma integrable_oneD_simple_real_poles {m s : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (a : Fin m → ℝ) (ha : Function.Injective a) (hs : s ≤ m)
    (hmp : 1 < ((m - s : ℕ) : ℝ) * p) :
    Integrable (fun t : ℝ ↦ ‖(t : ℂ) ^ s / ∏ j : Fin m, ((t : ℂ) - (a j : ℂ))‖ ^ p) volume := by
  let f : ℝ → ℝ := fun t ↦ ‖(t : ℂ) ^ s / ∏ j : Fin m, ((t : ℂ) - (a j : ℂ))‖ ^ p
  have hf_meas : Measurable f := measurable_oneD_simple_real_poles m s p a
  let M : ℝ := 1 + 2 * ∑ j : Fin m, |a j|
  have hsum_nn : 0 ≤ ∑ j : Fin m, |a j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM_ge_one : 1 ≤ M := by dsimp [M]; linarith
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge_one
  have ha_le : ∀ j : Fin m, |a j| ≤ M / 2 := fun j ↦ by
    have hle : |a j| ≤ ∑ i : Fin m, |a i| :=
      Finset.single_le_sum (f := fun i ↦ |a i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    dsimp [M]; linarith
  let offDiag : Finset (Fin m × Fin m) := Finset.univ.filter fun q ↦ q.1 ≠ q.2
  let δ : ℝ :=
    if hne : offDiag.Nonempty then (offDiag.inf' hne fun q ↦ |a q.1 - a q.2|) / 2 else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]; split_ifs with hne
    · refine half_pos ((Finset.lt_inf'_iff hne).mpr fun q hq ↦ ?_)
      exact abs_pos.mpr (sub_ne_zero.mpr (ha.ne (Finset.mem_filter.mp hq).2))
    · exact zero_lt_one
  have hsep : ∀ {i j : Fin m} {t : ℝ}, i ≠ j → |t - a j| < δ → δ ≤ |t - a i| := by
    intro i j t hij htj
    have hij_mem : (i, j) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hne : offDiag.Nonempty := ⟨(i, j), hij_mem⟩
    have hδ_le : 2 * δ ≤ |a i - a j| := by
      have hinf : offDiag.inf' hne (fun q ↦ |a q.1 - a q.2|) ≤ |a i - a j| :=
        Finset.inf'_le (fun q ↦ |a q.1 - a q.2|) hij_mem
      dsimp [δ]; rw [dite_eq_left hne]; linarith
    have htri : |a i - a j| ≤ |t - a j| + |t - a i| := by
      have h1 : a i - a j = (t - a j) - (t - a i) := by ring
      rw [h1]; exact abs_sub _ _
    linarith
  have hnorm_eq : ∀ t : ℝ,
      ‖(t : ℂ) ^ s / ∏ j : Fin m, ((t : ℂ) - (a j : ℂ))‖ =
        |t| ^ s / ∏ j : Fin m, |t - a j| := fun t ↦ by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_prod]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [show (t : ℂ) - (a j : ℂ) = ((t - a j : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs]
  let C₀ : ℝ := (M ^ s / δ ^ m) ^ p
  let C₁ : ℝ := (M ^ s / δ ^ (m - 1)) ^ p
  let domIn : ℝ → ℝ := fun t ↦ C₀ + ∑ j : Fin m, C₁ * |t - a j| ^ (-p)
  have hint_domIn : IntegrableOn domIn (Icc (-M) M) volume := by
    have hc0 : IntegrableOn (fun _ : ℝ ↦ C₀) (Icc (-M) M) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hsum : IntegrableOn (fun t : ℝ ↦ ∑ j : Fin m, C₁ * |t - a j| ^ (-p))
        (Icc (-M) M) volume :=
      integrableOn_finset_sum' Finset.univ fun j _ ↦
        (integrableOn_Icc_abs_sub_rpow hp1 hM_pos.le (a j)).const_mul C₁
    exact hc0.add hsum
  have hint_in : IntegrableOn f (Icc (-M) M) volume := by
    refine hint_domIn.mono' hf_meas.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_)
    have hC₀_nn : 0 ≤ C₀ := Real.rpow_nonneg (div_nonneg (pow_nonneg hM_pos.le s)
      (pow_nonneg hδ_pos.le m)) p
    have hC₁_nn : 0 ≤ C₁ := Real.rpow_nonneg (div_nonneg (pow_nonneg hM_pos.le s)
      (pow_nonneg hδ_pos.le (m - 1))) p
    have hsum_dom_nn : 0 ≤ ∑ j : Fin m, C₁ * |t - a j| ^ (-p) := Finset.sum_nonneg fun j _ ↦
      mul_nonneg hC₁_nn (Real.rpow_nonneg (abs_nonneg _) (-p))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    by_cases hhit : ∃ j : Fin m, t = a j
    · obtain ⟨j, rfl⟩ := hhit
      have hprod0 : (∏ i : Fin m, ((a j : ℂ) - (a i : ℂ))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
      simp only [hprod0, div_zero, norm_zero, Real.zero_rpow hp0.ne']
      exact add_nonneg hC₀_nn hsum_dom_nn
    · push Not at hhit
      have ht_abs : |t| ≤ M := abs_le.mpr (mem_Icc.mp ht)
      have hnum_le : |t| ^ s ≤ M ^ s := pow_le_pow_left₀ (abs_nonneg t) ht_abs s
      by_cases hnear : ∃ j : Fin m, |t - a j| < δ
      · obtain ⟨j, htj⟩ := hnear
        have htj_pos : 0 < |t - a j| := abs_pos.mpr (sub_ne_zero.mpr (hhit j))
        have hprod_lb : |t - a j| * δ ^ (m - 1) ≤ ∏ i : Fin m, |t - a i| := by
          rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ |t - a i|) (Finset.mem_univ j)]
          refine mul_le_mul_of_nonneg_left ?_ htj_pos.le
          have hcard : (Finset.univ.erase j).card = m - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
          calc
            δ ^ (m - 1) = ∏ _i ∈ Finset.univ.erase j, δ := by
                rw [Finset.prod_const, hcard]
            _ ≤ ∏ i ∈ Finset.univ.erase j, |t - a i| :=
                Finset.prod_le_prod₀ (fun _ _ ↦ hδ_pos.le) fun i hi ↦
                  hsep (Finset.ne_of_mem_erase hi) htj
        have hden_pos : 0 < |t - a j| * δ ^ (m - 1) :=
          mul_pos htj_pos (pow_pos hδ_pos (m - 1))
        have hdiv_le : |t| ^ s / ∏ i : Fin m, |t - a i| ≤
            (M ^ s / δ ^ (m - 1)) * |t - a j| ^ (-1 : ℝ) := by
          calc
            |t| ^ s / ∏ i : Fin m, |t - a i|
                ≤ M ^ s / (|t - a j| * δ ^ (m - 1)) :=
                  div_le_div₀ (pow_nonneg hM_pos.le s) hnum_le hden_pos hprod_lb
            _ = (M ^ s / δ ^ (m - 1)) * |t - a j| ^ (-1 : ℝ) := by
                  rw [Real.rpow_neg_one]; ring
        have hrpow_le : f t ≤ C₁ * |t - a j| ^ (-p) := by
          dsimp [f]; rw [hnorm_eq]
          calc
            (|t| ^ s / ∏ i : Fin m, |t - a i|) ^ p
                ≤ ((M ^ s / δ ^ (m - 1)) * |t - a j| ^ (-1 : ℝ)) ^ p :=
                  Real.rpow_le_rpow (div_nonneg (pow_nonneg (abs_nonneg t) s)
                    (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)) hdiv_le hp0.le
            _ = C₁ * (|t - a j| ^ (-1 : ℝ)) ^ p :=
                  Real.mul_rpow (div_nonneg (pow_nonneg hM_pos.le s) (pow_nonneg hδ_pos.le _))
                    (Real.rpow_nonneg (abs_nonneg _) _)
            _ = C₁ * |t - a j| ^ (-p) := by
                  rw [← Real.rpow_mul (abs_nonneg _), neg_one_mul]
        have hsingle : C₁ * |t - a j| ^ (-p) ≤ ∑ i : Fin m, C₁ * |t - a i| ^ (-p) :=
          Finset.single_le_sum (f := fun i ↦ C₁ * |t - a i| ^ (-p))
            (fun i _ ↦ mul_nonneg hC₁_nn (Real.rpow_nonneg (abs_nonneg _) (-p)))
            (Finset.mem_univ j)
        exact hrpow_le.trans (hsingle.trans (le_add_of_nonneg_left hC₀_nn))
      · push Not at hnear
        have hprod_lb : δ ^ m ≤ ∏ i : Fin m, |t - a i| := by
          calc
            δ ^ m = ∏ _i : Fin m, δ := by rw [Finset.prod_const, Finset.card_fin]
            _ ≤ ∏ i : Fin m, |t - a i| :=
                Finset.prod_le_prod₀ (fun _ _ ↦ hδ_pos.le) fun i _ ↦ hnear i
        have hdiv_le : |t| ^ s / ∏ i : Fin m, |t - a i| ≤ M ^ s / δ ^ m :=
          div_le_div₀ (pow_nonneg hM_pos.le s) hnum_le (pow_pos hδ_pos m) hprod_lb
        have hrpow_le : f t ≤ C₀ := by
          dsimp [f]; rw [hnorm_eq]
          exact Real.rpow_le_rpow (div_nonneg (pow_nonneg (abs_nonneg t) s)
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)) hdiv_le hp0.le
        exact hrpow_le.trans (le_add_of_nonneg_right hsum_dom_nn)
  let C_out : ℝ := ((2 : ℝ) ^ m) ^ p
  have hint_domOut : IntegrableOn (fun t : ℝ ↦ C_out * |t| ^ (-(((m - s : ℕ) : ℝ) * p)))
      (Icc (-M) M)ᶜ volume :=
    (integrableOn_abs_rpow_compl_Icc hmp hM_pos).const_mul C_out
  have hint_out : IntegrableOn f (Icc (-M) M)ᶜ volume := by
    refine hint_domOut.mono' hf_meas.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem measurableSet_Icc.compl fun t ht ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    have ht_gt : M < |t| := by
      rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (lt_trans hM_pos hgt)]; exact hgt
    have ht_pos : 0 < |t| := lt_trans hM_pos ht_gt
    have hhalf_pos : 0 < |t| / 2 := half_pos ht_pos
    have hfactor_lb : ∀ j : Fin m, |t| / 2 ≤ |t - a j| := fun j ↦ by
      have haj : |a j| ≤ |t| / 2 := (ha_le j).trans (by linarith)
      have htri : |t| - |a j| ≤ |t - a j| := abs_sub_abs_le_abs_sub t (a j)
      linarith
    have hprod_lb : (|t| / 2) ^ m ≤ ∏ j : Fin m, |t - a j| := by
      calc
        (|t| / 2) ^ m = ∏ _j : Fin m, (|t| / 2) := by rw [Finset.prod_const, Finset.card_fin]
        _ ≤ ∏ j : Fin m, |t - a j| :=
            Finset.prod_le_prod₀ (fun _ _ ↦ hhalf_pos.le) fun j _ ↦ hfactor_lb j
    have hpow_sub : |t| ^ s / |t| ^ m = |t| ^ (-((m - s : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast |t| s, ← Real.rpow_natCast |t| m, ← Real.rpow_sub ht_pos]
      congr 1
      have hcast : ((m - s : ℕ) : ℝ) = (m : ℝ) - (s : ℝ) := Nat.cast_sub hs
      linarith
    have hdiv_le : |t| ^ s / ∏ j : Fin m, |t - a j| ≤
        (2 : ℝ) ^ m * |t| ^ (-((m - s : ℕ) : ℝ)) := by
      calc
        |t| ^ s / ∏ j : Fin m, |t - a j|
            ≤ |t| ^ s / (|t| / 2) ^ m :=
              div_le_div_of_nonneg_left (pow_nonneg ht_pos.le s) (pow_pos hhalf_pos m) hprod_lb
        _ = (2 : ℝ) ^ m * (|t| ^ s / |t| ^ m) := by rw [div_pow]; field_simp
        _ = (2 : ℝ) ^ m * |t| ^ (-((m - s : ℕ) : ℝ)) := by rw [hpow_sub]
    change (‖(t : ℂ) ^ s / ∏ j : Fin m, ((t : ℂ) - (a j : ℂ))‖) ^ p ≤ _
    rw [hnorm_eq]
    calc
      (|t| ^ s / ∏ j : Fin m, |t - a j|) ^ p
          ≤ ((2 : ℝ) ^ m * |t| ^ (-((m - s : ℕ) : ℝ))) ^ p :=
            Real.rpow_le_rpow (div_nonneg (pow_nonneg ht_pos.le s)
              (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)) hdiv_le hp0.le
      _ = C_out * (|t| ^ (-((m - s : ℕ) : ℝ))) ^ p :=
            Real.mul_rpow (pow_nonneg zero_le_two m) (Real.rpow_nonneg ht_pos.le _)
      _ = C_out * |t| ^ (-(((m - s : ℕ) : ℝ) * p)) := by
            rw [← Real.rpow_mul ht_pos.le, neg_mul]
  have huniv : IntegrableOn f Set.univ volume := by
    rw [← Set.union_compl_self (Icc (-M) M)]
    exact hint_in.union hint_out
  exact integrableOn_univ.mp huniv

private lemma measurable_realPoleRationalSpec_evalReal {n : ℕ} {p : ℝ}
    (spec : RealPoleRationalSpec n p) :
    Measurable spec.evalReal := by
  have hfun : spec.evalReal = fun x : Fin n → ℝ ↦
      MvPolynomial.eval (fun k ↦ (x k : ℂ)) spec.P /
        ∏ k : Fin n, ∏ j : Fin spec.m, ((x k : ℂ) - (spec.poles k j : ℂ)) :=
    funext spec.evalReal_def
  rw [hfun]
  have hx : Measurable (fun (x : Fin n → ℝ) (k : Fin n) ↦ (x k : ℂ)) :=
    measurable_pi_iff.mpr fun k ↦ Complex.continuous_ofReal.measurable.comp (measurable_pi_apply k)
  have hnum : Measurable (fun x : Fin n → ℝ ↦ MvPolynomial.eval (fun k ↦ (x k : ℂ)) spec.P) :=
    (MvPolynomial.differentiable_eval (𝕜 := ℂ) spec.P).continuous.measurable.comp hx
  have hden : Measurable (fun x : Fin n → ℝ ↦
      ∏ k : Fin n, ∏ j : Fin spec.m, ((x k : ℂ) - (spec.poles k j : ℂ))) :=
    Finset.measurable_prod Finset.univ fun k _ ↦
      Finset.measurable_prod Finset.univ fun j _ ↦
        (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply k)).sub measurable_const
  exact hnum.div hden

/-- Every `RealPoleRationalSpec n p` with `0 < p < 1` has `‖spec.evalReal x‖ ^ p` integrable
on `ℝ^n`. -/
theorem integrable_rpow_realPoleRationalSpec {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (spec : RealPoleRationalSpec n p) :
    Integrable (fun x : Fin n → ℝ ↦ ‖spec.evalReal x‖ ^ p) volume := by
  let term : (Fin n →₀ ℕ) → (Fin n → ℝ) → ℂ := fun d x ↦
    spec.P.coeff d *
      ∏ k : Fin n, ((x k : ℂ) ^ d k / ∏ j : Fin spec.m, ((x k : ℂ) - (spec.poles k j : ℂ)))
  have heval_eq : ∀ x : Fin n → ℝ, spec.evalReal x = ∑ d ∈ spec.P.support, term d x := by
    intro x
    rw [RealPoleRationalSpec.evalReal_def, MvPolynomial.eval_eq', Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    dsimp only [term]
    rw [mul_div_assoc, Finset.prod_div_distrib]
  have hterm_norm : ∀ d (x : Fin n → ℝ),
      ‖term d x‖ ^ p = ‖spec.P.coeff d‖ ^ p *
        ∏ k : Fin n, ‖(x k : ℂ) ^ d k / ∏ j : Fin spec.m, ((x k : ℂ) - (spec.poles k j : ℂ))‖ ^ p :=
    fun d x ↦ by
      dsimp only [term]
      rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), norm_prod,
        ← Real.finsetProd_rpow Finset.univ _ (fun _ _ ↦ norm_nonneg _)]
  have hint_dom : Integrable
      (fun x : Fin n → ℝ ↦ ∑ d ∈ spec.P.support, ‖term d x‖ ^ p) volume := by
    refine integrable_finset_sum' spec.P.support fun d hd ↦ ?_
    have hint_prod : Integrable
        (fun x : Fin n → ℝ ↦ ∏ k : Fin n,
          ‖(x k : ℂ) ^ d k / ∏ j : Fin spec.m, ((x k : ℂ) - (spec.poles k j : ℂ))‖ ^ p)
        volume := by
      rw [MeasureTheory.volume_pi]
      refine Integrable.fintype_prod
        (f := fun k (t : ℝ) ↦
          ‖(t : ℂ) ^ d k / ∏ j : Fin spec.m, ((t : ℂ) - (spec.poles k j : ℂ))‖ ^ p)
        (μ := fun _ ↦ (volume : Measure ℝ)) fun k ↦ ?_
      have hdk_deg : d k ≤ mvDegInVar k spec.P := by
        rw [mvDegInVar_def]; exact MvPolynomial.monomial_le_degreeOf k hd
      have hdk_m : d k ≤ spec.m := hdk_deg.trans (spec.deg_bound k)
      have hsub_le : spec.m - mvDegInVar k spec.P ≤ spec.m - d k :=
        Nat.sub_le_sub_left hdk_deg spec.m
      have hmp : 1 < ((spec.m - d k : ℕ) : ℝ) * p :=
        (spec.exponent_gt_one k).trans_le
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsub_le) hp0.le)
      exact integrable_oneD_simple_real_poles hp0 hp1 (spec.poles k) (spec.poles_inj k)
        hdk_m hmp
    simpa only [hterm_norm] using hint_prod.const_mul (‖spec.P.coeff d‖ ^ p)
  refine hint_dom.mono'
    ((measurable_realPoleRationalSpec_evalReal spec).norm.pow_const p).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p), heval_eq x]
  have hle : ‖∑ d ∈ spec.P.support, term d x‖ ≤ ∑ d ∈ spec.P.support, ‖term d x‖ :=
    norm_sum_le _ _
  exact (Real.rpow_le_rpow (norm_nonneg _) hle hp0.le).trans
    (rpow_finset_sum_le spec.P.support (fun _ _ ↦ norm_nonneg _) hp0 hp1.le)

/-- Every `RealPoleRationalSpec n p` with `0 < p < 1` defines an element of
`MemLp _ (ENNReal.ofReal p) volume`. -/
theorem memLp_realPoleRationalSpec {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (spec : RealPoleRationalSpec n p) :
    MemLp spec.evalReal (ENNReal.ofReal p) volume :=
  memLp_of_integrable_norm_rpow hp0
    (measurable_realPoleRationalSpec_evalReal spec).aestronglyMeasurable
    (integrable_rpow_realPoleRationalSpec hp0 hp1 spec)

private lemma measureZero_coord_eq {n : ℕ} (k : Fin n) (a : ℝ) :
    volume {x : Fin n → ℝ | x k = a} = 0 := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    let ek := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
    have hek_mp : MeasurePreserving ek volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
    have hsub : {x : Fin (m + 1) → ℝ | x k = a} ⊆ ek ⁻¹' ({a} ×ˢ Set.univ) := fun x hx ↦
      Set.mem_preimage.mpr (Set.mem_prod.mpr
        ⟨by simpa [ek, MeasurableEquiv.piFinSuccAbove_apply] using hx, Set.mem_univ _⟩)
    refine measure_mono_null hsub ?_
    rw [hek_mp.measure_preimage
      (((Set.finite_singleton a).measurableSet.prod MeasurableSet.univ).nullMeasurableSet),
      Measure.prod_prod, (Set.finite_singleton a).measure_zero volume, zero_mul]

/-- Every element of `realPoleRationalSet n p` ($0 < p < 1$) belongs to
$\bigcap_{\sigma \in \{\pm 1\}^n} H^p_\sigma(\mathbb{R}^n)$. -/
theorem mem_inter_octantBoundaryHardy_of_realPoleRationalSpec {n : ℕ} {p : ℝ}
    [Fact (0 < p)] (hp1 : p < 1)
    {g : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))}
    (hg : g ∈ realPoleRationalSet n p) :
    g ∈ ⋂ σ : Fin n → Bool, octantBoundaryHardy n p σ := by
  have hp0 : 0 < p := Fact.out
  obtain ⟨spec, hg_ae⟩ := hg
  let Q : Fin n → ℂ[X] := fun k ↦
    ∏ j : Fin spec.m, (Polynomial.X - Polynomial.C (spec.poles k j : ℂ))
  have hQ_ne : ∀ k : Fin n, Q k ≠ 0 := fun k ↦
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _
  have hQ_eval : ∀ (k : Fin n) (w : ℂ),
      (Q k).eval w = ∏ j : Fin spec.m, (w - (spec.poles k j : ℂ)) := fun k w ↦ by
    simp [Q, Polynomial.eval_prod]
  let R : (Fin n → ℂ) → ℂ := fun z ↦
    MvPolynomial.eval z spec.P / ∏ k : Fin n, (Q k).eval (z k)
  have hR_real : ∀ x : Fin n → ℝ, R (fun k ↦ (x k : ℂ)) = spec.evalReal x := fun x ↦ by
    dsimp only [R]
    rw [RealPoleRationalSpec.evalReal_def]
    congr 1
    exact Finset.prod_congr rfl fun k _ ↦ hQ_eval k (x k : ℂ)
  have hint_R : Integrable (fun x : Fin n → ℝ ↦ ‖R (fun k ↦ (x k : ℂ))‖ ^ p) volume := by
    simpa only [hR_real] using integrable_rpow_realPoleRationalSpec hp0 hp1 spec
  refine Set.mem_iInter.mpr fun σ ↦ ?_
  have hden_ne : ∀ z ∈ Complex.imagTubeDomain (Complex.octantCone σ),
      ∏ k : Fin n, (Q k).eval (z k) ≠ 0 := by
    intro z hz hprod0
    obtain ⟨k, _, hk0⟩ := Finset.prod_eq_zero_iff.mp hprod0
    rw [hQ_eval] at hk0
    obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hk0
    have hzk : z k = (spec.poles k j : ℂ) := sub_eq_zero.mp hj0
    have hmem := Complex.mem_octantCone_iff.mp ((Complex.mem_imagTubeDomain_iff (z := z)).mp hz) k
    rw [hzk, Complex.ofReal_im, mul_zero] at hmem
    exact lt_irrefl 0 hmem
  have hhol : DifferentiableOn ℂ R (Complex.imagTubeDomain (Complex.octantCone σ)) := by
    have hnum_diff : Differentiable ℂ (fun z : Fin n → ℂ ↦ MvPolynomial.eval z spec.P) :=
      MvPolynomial.differentiable_eval (𝕜 := ℂ) spec.P
    have hden_diff : Differentiable ℂ (fun z : Fin n → ℂ ↦ ∏ k : Fin n, (Q k).eval (z k)) := by
      classical
      suffices ∀ s : Finset (Fin n),
          Differentiable ℂ (fun z : Fin n → ℂ ↦ ∏ k ∈ s, (Q k).eval (z k)) from
        this Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty => simp [differentiable_const]
      | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact ((Q a).differentiable.comp (differentiable_apply a)).mul ih
    exact (hnum_diff.differentiableOn.mul (hden_diff.differentiableOn.inv hden_ne)).congr
      fun _ _ ↦ div_eq_mul_inv _ _
  have hth : Complex.IsTubeHardy p (Complex.octantCone σ) R :=
    corollary_3_1 hp0 hp1 σ spec.P Q hQ_ne hhol hint_R
  let F_σ : Complex.TubeHardy p (Complex.octantCone σ) := Complex.TubeHardy.mkOfIsTubeHardy R hth
  refine ⟨F_σ, MeasureTheory.Lp.ext ?_⟩
  have hcont_ae : ∀ᵐ x : Fin n → ℝ ∂volume, ContinuousAt R (fun k ↦ (x k : ℂ)) := by
    have havoid : ∀ (k : Fin n) (j : Fin spec.m),
        ∀ᵐ x : Fin n → ℝ ∂volume, x k ≠ spec.poles k j := fun k j ↦
      compl_mem_ae_iff.mpr (measureZero_coord_eq k (spec.poles k j))
    filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (havoid k)] with x hx
    have hden_x : (∏ k : Fin n, (Q k).eval (x k : ℂ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
      rw [hQ_eval]
      refine Finset.prod_ne_zero_iff.mpr fun j _ hsub0 ↦ hx k j ?_
      exact Complex.ofReal_injective (sub_eq_zero.mp hsub0)
    have hnum_c : ContinuousAt (fun z : Fin n → ℂ ↦ MvPolynomial.eval z spec.P)
        (fun k ↦ (x k : ℂ)) :=
      (MvPolynomial.differentiable_eval (𝕜 := ℂ) spec.P).continuous.continuousAt
    have hden_c : ContinuousAt (fun z : Fin n → ℂ ↦ ∏ k : Fin n, (Q k).eval (z k))
        (fun k ↦ (x k : ℂ)) :=
      continuousAt_finset_prod' Finset.univ fun k _ ↦
        ((Q k).continuous.comp (continuous_apply k)).continuousAt
    exact hnum_c.div hden_c hden_x
  have hbv_ae : Complex.TubeHardy.tubeBoundaryValue σ F_σ =ᵐ[volume] spec.evalReal := by
    filter_upwards [Complex.TubeHardy.ae_tendsto_tubeNTBL σ F_σ, hcont_ae] with x hx_nt hx_cont
    let seq : ℕ → Fin n → ℂ := fun r ↦
      Complex.tubePoint x (fun i ↦ Complex.octantSign (σ i) / ((r : ℝ) + 2))
    have hseq_mem : ∀ r : ℕ, seq r ∈ Complex.tubeStolzCone σ (fun _ ↦ 1) x := fun r ↦
      Complex.tubePoint_mem_tubeStolzCone (fun _ ↦ zero_lt_one) fun i ↦ by
        rw [← mul_div_assoc, ← sq, Complex.octantSign_sq]; positivity
    have hseq_tend : Tendsto seq atTop
        (𝓝[Complex.tubeStolzCone σ (fun _ ↦ 1) x] (fun i ↦ (x i : ℂ))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr fun i ↦ ?_,
        Eventually.of_forall hseq_mem⟩
      have ht : Tendsto (fun r : ℕ ↦ Complex.octantSign (σ i) / ((r : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa [seq, Complex.tubePoint_apply] using
        tendsto_const_nhds.add
          ((Complex.continuous_ofReal.tendsto 0 |>.comp ht).mul_const Complex.I)
    have h1 : Tendsto (fun r : ℕ ↦ F_σ (seq r)) atTop
        (𝓝 (Complex.TubeHardy.tubeBoundaryValue σ F_σ x)) :=
      (hx_nt (fun _ ↦ 1) (fun _ ↦ zero_lt_one)).comp hseq_tend
    have h2 : Tendsto (fun r : ℕ ↦ F_σ (seq r)) atTop (𝓝 (spec.evalReal x)) := by
      have heq : (fun r : ℕ ↦ F_σ (seq r)) = fun r : ℕ ↦ R (seq r) := funext fun r ↦
        Complex.TubeHardy.mkOfIsTubeHardy_apply_of_mem (hseq_mem r).1
      rw [heq, ← hR_real x]
      exact hx_cont.tendsto.comp (tendsto_nhdsWithin_iff.mp hseq_tend).1
    exact tendsto_nhds_unique h1 h2
  exact (Complex.TubeHardy.coeFn_tubeBoundaryLp σ F_σ).trans (hbv_ae.trans hg_ae.symm)

/-- The easy inclusion of Theorem 4.3 (`arXiv:1711.04918v1`): for $0 < p < 1$, the $L^p$ closure
$X^p$ of simple-real-pole rational functions is contained in
$\bigcap_{\sigma \in \{\pm 1\}^n} H^p_\sigma(\mathbb{R}^n)$. -/
theorem intersectionClosureSpace_subset_inter_octantBoundaryHardy {n : ℕ} {p : ℝ}
    [Fact (0 < p)] (hp1 : p < 1) :
    intersectionClosureSpace n p ⊆ ⋂ σ : Fin n → Bool, octantBoundaryHardy n p σ := by
  intro g hg
  refine Set.mem_iInter.mpr fun σ ↦ isClosed_octantBoundaryHardy σ ?_
  rw [Complex.TubeHardy.mem_lpClosure_iff]
  have hg' := Complex.TubeHardy.mem_lpClosure_iff.mp hg
  intro ε hε
  obtain ⟨h, hh_mem, hh_dist⟩ := hg' ε hε
  exact ⟨h, Set.mem_iInter.mp (mem_inter_octantBoundaryHardy_of_realPoleRationalSpec hp1 hh_mem) σ,
    hh_dist⟩

end IntegrabilityAndInclusion

section NonTriviality

private noncomputable def nonTrivialSpec (n : ℕ) {p : ℝ} (hp0 : 0 < p) :
    RealPoleRationalSpec n p where
  m := Nat.floor (1 / p) + 2
  P := 1
  poles _ j := (j : ℝ)
  poles_inj _ _ _ h := Fin.ext (Nat.cast_injective h)
  deg_bound k := by simp [mvDegInVar_def]
  exponent_gt_one k := by
    simp only [mvDegInVar_def, MvPolynomial.degreeOf_one, Nat.sub_zero]
    have hlt : 1 / p < ((Nat.floor (1 / p) + 2 : ℕ) : ℝ) := by
      have h1 : 1 / p < (Nat.floor (1 / p) : ℝ) + 1 := Nat.lt_floor_add_one (1 / p)
      push_cast
      linarith
    calc
      (1 : ℝ) = (1 / p) * p := (one_div_mul_cancel hp0.ne').symm
      _ < ((Nat.floor (1 / p) + 2 : ℕ) : ℝ) * p := mul_lt_mul_of_pos_right hlt hp0

private lemma nonTrivialSpec_lp_ne_zero (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (memLp_realPoleRationalSpec hp0 hp1 (nonTrivialSpec n hp0)).toLp
      (nonTrivialSpec n hp0).evalReal ≠ 0 := by
  set spec := nonTrivialSpec n hp0
  set g := (memLp_realPoleRationalSpec hp0 hp1 spec).toLp spec.evalReal
  intro hg0
  have hae0 : spec.evalReal =ᵐ[volume] (0 : (Fin n → ℝ) → ℂ) := by
    have hg_eq : (g : (Fin n → ℝ) → ℂ) =ᵐ[volume] 0 := by
      rw [hg0]
      exact Lp.coeFn_zero _ _ _
    exact (MemLp.coeFn_toLp (memLp_realPoleRationalSpec hp0 hp1 spec)).symm.trans hg_eq
  have hnull : volume {x : Fin n → ℝ | spec.evalReal x ≠ 0} = 0 := ae_iff.mp hae0
  let box : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Ioo (-3 / 2 : ℝ) (-1 / 2)
  have hsub : box ⊆ {x : Fin n → ℝ | spec.evalReal x ≠ 0} := by
    intro x hx
    have hx_neg : ∀ k : Fin n, x k < -1 / 2 := fun k ↦ (hx k (Set.mem_univ k)).2
    have hden_ne : (∏ k : Fin n, ∏ j : Fin spec.m, ((x k : ℂ) - (spec.poles k j : ℂ))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ ?_
      have hre := congr_arg Complex.re h0
      simp only [spec, nonTrivialSpec, Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
      have hjk : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith [hx_neg k]
    change spec.evalReal x ≠ 0
    rw [RealPoleRationalSpec.evalReal_def]
    refine div_ne_zero ?_ hden_ne
    simp [spec, nonTrivialSpec]
  have hvol0 : volume box = 0 := measure_mono_null hsub hnull
  have hvol1 : volume box = 1 := by
    dsimp [box]
    rw [Real.volume_pi_Ioo]
    have hlen : ((-1 / 2 : ℝ) - (-3 / 2 : ℝ)) = 1 := by norm_num
    simp [hlen]
  rw [hvol1] at hvol0
  exact one_ne_zero hvol0

/-- Explicit nonzero element in `realPoleRationalSet n p` for every dimension `n : ℕ` and
`0 < p < 1`. -/
theorem exists_nonzero_mem_realPoleRationalSet (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ g ∈ realPoleRationalSet n p, g ≠ 0 := by
  refine ⟨(memLp_realPoleRationalSpec hp0 hp1 (nonTrivialSpec n hp0)).toLp
    (nonTrivialSpec n hp0).evalReal, ⟨nonTrivialSpec n hp0, MemLp.coeFn_toLp _⟩,
    nonTrivialSpec_lp_ne_zero n hp0 hp1⟩

/-- Explicit nonzero element in $X^p = \overline{\text{realPoleRationalSet } n\ p}^{L^p}$ for
every dimension `n : ℕ` and `0 < p < 1` (Remark 3.1 / Theorem 4.3 non-emptiness and
non-triviality). -/
theorem exists_nonzero_mem_intersectionClosureSpace (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ g ∈ intersectionClosureSpace n p, g ≠ 0 := by
  obtain ⟨g, hg_mem, hg_ne⟩ := exists_nonzero_mem_realPoleRationalSet n hp0 hp1
  exact ⟨g, Complex.TubeHardy.mem_lpClosure_iff.mpr fun ε hε ↦ ⟨g, hg_mem, by simp [hε]⟩, hg_ne⟩

end NonTriviality

end Papers.arxiv_1711_04918
