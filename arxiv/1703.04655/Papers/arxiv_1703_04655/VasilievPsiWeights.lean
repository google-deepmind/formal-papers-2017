module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Babenko, Svitlana Konareva,
   "Inequalities of Jackson–Stechkin type for approximation of elements of Hilbert space
   (in Russian)", arXiv:1703.04655v1, https://arxiv.org/abs/1703.04655. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1703_04655.ModulusOfContinuity

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Vasil'ev Spline and Step Weights for Class `Ψ`

Formalization of the two explicit weight inequalities of S. N. Vasil'ev (2001, Theorems 1 and 2)
used in Theorems 5 and 6 (Section 6) of Babenko and Konareva,
*Inequalities of Jackson–Stechkin type for approximation of elements of Hilbert space
(in Russian)*, `arXiv:1703.04655v1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Vasil'ev spline weight for `Ψ`: `vasilievZ`, `integral_vasilievZ`, `isWeight_vasilievZ`,
  `vasilievVStar`, `isNormalizedWeight_vasilievVStar`, `psiMean_le_GFunc_vasilievVStar`.
- Vasil'ev step weight for `Ψ`: `vasilievVHat`, `isNormalizedWeight_vasilievVHat`,
  `three_fourths_psiMean_le_GFunc_vasilievVHat`.
-/

public section

namespace Papers.arxiv_1703_04655

open MeasureTheory Filter Set Topology

/-! ### 1. Shared Periodic-Integral & Weight Helpers -/

section SharedHelpers

private lemma periodic_primitive_of_mean_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi))
    (hzero : ∫ v in (0 : ℝ)..(2 * Real.pi), f v = 0) :
    Function.Periodic (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, f v) (2 * Real.pi) := by
  intro u; dsimp only
  have h1 : ∫ v in (0 : ℝ)..(u + 2 * Real.pi), f v =
      (∫ v in (0 : ℝ)..u, f v) + ∫ v in u..(u + 2 * Real.pi), f v :=
    (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 u)
      (hf.intervalIntegrable u (u + 2 * Real.pi))).symm
  rw [h1, hper.intervalIntegral_add_eq u 0, zero_add, hzero, add_zero]

private lemma integral_periodic_nat_mul {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) (a : ℝ) (k : ℕ) :
    ∫ u in a..(a + (k : ℝ) * (2 * Real.pi)), f u =
      (k : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), f u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : a + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
        (a + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [hadd, ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _), ih,
      hper.intervalIntegral_add_eq _ 0, zero_add]
    push_cast; ring

private lemma isWeight_of_continuous_pos_Ioo {W : ℝ → ℝ} (hcont : Continuous W)
    (hnonneg : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ W s)
    (hpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < W s) : IsWeight W := by
  rw [isWeight_iff]
  refine ⟨hcont.integrableOn_Icc, hnonneg, ?_⟩
  have hmem0 : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := by rw [ae_iff]; simp
  have hmem1 : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by rw [ae_iff]; simp
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hmem0, hmem1] with s hs0 hs1 hIcc
  exact (hpos s ⟨lt_of_le_of_ne hIcc.1 hs0.symm, lt_of_le_of_ne hIcc.2 hs1⟩).ne'

private lemma isNormalizedWeight_div_integral {W : ℝ → ℝ} (hW : IsWeight W) :
    IsNormalizedWeight (fun s : ℝ ↦ W s / ∫ u in (0 : ℝ)..1, W u) := by
  have hI : 0 < ∫ u in (0 : ℝ)..1, W u := hW.integral_pos
  rw [isNormalizedWeight_iff, isWeight_iff]
  refine ⟨⟨hW.integrableOn.div_const _, fun s hs ↦ div_nonneg (hW.nonneg hs) hI.le, ?_⟩, ?_⟩
  · filter_upwards [hW.ae_ne_zero] with s hs
    exact div_ne_zero hs hI.ne'
  · rw [intervalIntegral.integral_div, div_self hI.ne']

end SharedHelpers

/-! ### 3. Antiderivatives `F` and `H` for `ψ ∈ Ψ` -/

section PsiAntiderivatives

private noncomputable def psiPrimF (ψ : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..u, (ψ v - psiMean ψ)

private noncomputable def psiPrimH (ψ : ℝ → ℝ) (u : ℝ) : ℝ :=
  -(∫ v in (0 : ℝ)..u, psiPrimF ψ v)

private lemma psiPrimF_continuous {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) : Continuous (psiPrimF ψ) :=
  intervalIntegral.continuous_primitive
    (fun a b ↦ (hψ.inPhiClass.continuous.sub continuous_const).intervalIntegrable a b) 0

private lemma psiPrimF_hasDerivAt {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) (u : ℝ) :
    HasDerivAt (psiPrimF ψ) (ψ u - psiMean ψ) u := by
  have hc : Continuous (fun v : ℝ ↦ ψ v - psiMean ψ) :=
    hψ.inPhiClass.continuous.sub continuous_const
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
    (hc.stronglyMeasurableAtFilter volume (𝓝 u)) hc.continuousAt

private lemma psiPrimF_periodic {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) :
    Function.Periodic (psiPrimF ψ) (2 * Real.pi) := by
  refine periodic_primitive_of_mean_zero (hψ.inPhiClass.continuous.sub continuous_const)
    (fun u ↦ by simp [hψ.inPhiClass.periodic u]) ?_
  rw [intervalIntegral.integral_sub (hψ.inPhiClass.continuous.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    psiMean_def, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul, sub_self]

private lemma psiPrimF_zero (ψ : ℝ → ℝ) : psiPrimF ψ 0 = 0 := by simp [psiPrimF]

private lemma psiPrimF_odd {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) (u : ℝ) :
    psiPrimF ψ (-u) = -psiPrimF ψ u := by
  simp only [psiPrimF]
  have hcomp := intervalIntegral.integral_comp_neg (fun v ↦ ψ v - psiMean ψ) (a := (0 : ℝ)) (b := u)
  simp only [neg_zero, hψ.even] at hcomp
  rw [intervalIntegral.integral_symm (-u) 0, ← hcomp]

private lemma psiPrimF_pi {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) : psiPrimF ψ Real.pi = 0 := by
  simp only [psiPrimF]
  rw [intervalIntegral.integral_sub (hψ.inPhiClass.continuous.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    hψ.psiMean_eq_pi_avg, ← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul, sub_self]

private lemma psiPrimF_eq_sub {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) (u : ℝ) :
    psiPrimF ψ u = (∫ v in (0 : ℝ)..u, ψ v) - psiMean ψ * u := by
  simp only [psiPrimF]
  rw [intervalIntegral.integral_sub (hψ.inPhiClass.continuous.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

private lemma psiPrimF_nonpos_on_Icc {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) Real.pi) : psiPrimF ψ u ≤ 0 := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · simp [psiPrimF_zero]
  rcases eq_or_lt_of_le hu.2 with rfl | hupi
  · simp [psiPrimF_pi hψ]
  have havg := hψ.avg_le ⟨hu0, hupi⟩
  rw [← hψ.psiMean_eq_pi_avg, inv_mul_le_iff₀ hu0] at havg
  rw [psiPrimF_eq_sub hψ, mul_comm]; linarith

private lemma psiPrimF_two_pi_sub {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) (u : ℝ) :
    psiPrimF ψ (2 * Real.pi - u) = -psiPrimF ψ u := by
  rw [show 2 * Real.pi - u = -u + 2 * Real.pi by ring, psiPrimF_periodic hψ (-u), psiPrimF_odd hψ]

private lemma psiPrimF_nonneg_on_Icc {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) {u : ℝ}
    (hu : u ∈ Icc Real.pi (2 * Real.pi)) : 0 ≤ psiPrimF ψ u := by
  have h := psiPrimF_nonpos_on_Icc hψ (u := 2 * Real.pi - u)
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [psiPrimF_two_pi_sub hψ] at h; linarith

private lemma psiPrimF_ge_neg_mul_on_Icc {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) {r : ℝ}
    (hr : 0 ≤ r) : -psiMean ψ * r ≤ psiPrimF ψ r := by
  rw [psiPrimF_eq_sub hψ]
  have h : 0 ≤ ∫ v in (0 : ℝ)..r, ψ v :=
    intervalIntegral.integral_nonneg hr (fun v _ ↦ hψ.inPhiClass.nonneg v)
  linarith

private lemma psiPrimF_ge_neg_pi {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) (u : ℝ) :
    -psiMean ψ * Real.pi ≤ psiPrimF ψ u := by
  obtain ⟨s, hs, hus⟩ := (psiPrimF_periodic hψ).exists_mem_Ico₀ Real.two_pi_pos u
  rw [hus]
  by_cases hle : s ≤ Real.pi
  · linarith [psiPrimF_ge_neg_mul_on_Icc hψ hs.1,
      mul_le_mul_of_nonneg_left hle hψ.inPhiClass.psiMean_pos.le]
  · linarith [psiPrimF_nonneg_on_Icc hψ ⟨by linarith, hs.2.le⟩,
      mul_nonneg hψ.inPhiClass.psiMean_pos.le Real.pi_pos.le]

private lemma psiPrimH_continuous {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) : Continuous (psiPrimH ψ) :=
  (intervalIntegral.continuous_primitive
    (fun a b ↦ (psiPrimF_continuous hψ).intervalIntegrable a b) 0).neg

private lemma psiPrimH_hasDerivAt {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) (u : ℝ) :
    HasDerivAt (psiPrimH ψ) (-psiPrimF ψ u) u := by
  have hc := psiPrimF_continuous hψ
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
    (hc.stronglyMeasurableAtFilter volume (𝓝 u)) hc.continuousAt).neg

private lemma psiPrimH_zero (ψ : ℝ → ℝ) : psiPrimH ψ 0 = 0 := by simp [psiPrimH]

private lemma psiPrimH_even {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) (u : ℝ) :
    psiPrimH ψ (-u) = psiPrimH ψ u := by
  simp only [psiPrimH, neg_inj]
  have hcomp := intervalIntegral.integral_comp_neg (psiPrimF ψ) (a := (0 : ℝ)) (b := u)
  simp only [neg_zero, psiPrimF_odd hψ, intervalIntegral.integral_neg] at hcomp
  rw [← neg_eq_iff_eq_neg.mpr hcomp.symm, intervalIntegral.integral_symm]

private lemma psiPrimH_periodic {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) :
    Function.Periodic (psiPrimH ψ) (2 * Real.pi) := by
  have hmean : ∫ v in (0 : ℝ)..(2 * Real.pi), psiPrimF ψ v = 0 := by
    have hrefl := intervalIntegral.integral_comp_sub_left (psiPrimF ψ) (2 * Real.pi)
      (a := (0 : ℝ)) (b := 2 * Real.pi)
    simp only [sub_self, sub_zero, psiPrimF_two_pi_sub hψ, intervalIntegral.integral_neg] at hrefl
    linarith
  have hper := periodic_primitive_of_mean_zero (psiPrimF_continuous hψ) (psiPrimF_periodic hψ) hmean
  intro u; simp only [psiPrimH, hper u]

private lemma psiPrimH_two_pi_sub {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) (u : ℝ) :
    psiPrimH ψ (2 * Real.pi - u) = psiPrimH ψ u := by
  rw [show 2 * Real.pi - u = -u + 2 * Real.pi by ring, psiPrimH_periodic hψ (-u), psiPrimH_even hψ]

private lemma psiPrimH_monotoneOn_Icc {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) :
    MonotoneOn (psiPrimH ψ) (Icc 0 Real.pi) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi) (psiPrimH_continuous hψ).continuousOn
    (fun u _ ↦ (psiPrimH_hasDerivAt hψ u).differentiableAt.differentiableWithinAt) (fun u hu ↦ ?_)
  rw [interior_Icc] at hu; rw [(psiPrimH_hasDerivAt hψ u).deriv]
  linarith [psiPrimF_nonpos_on_Icc hψ ⟨hu.1.le, hu.2.le⟩]

private lemma psiPrimH_nonneg {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) (u : ℝ) : 0 ≤ psiPrimH ψ u := by
  obtain ⟨s, hs, hus⟩ := (psiPrimH_periodic hψ).exists_mem_Ico₀ Real.two_pi_pos u
  rw [hus]
  by_cases hle : s ≤ Real.pi
  · simpa [psiPrimH_zero] using psiPrimH_monotoneOn_Icc hψ
      ⟨le_rfl, Real.pi_pos.le⟩ ⟨hs.1, hle⟩ hs.1
  · have h := psiPrimH_monotoneOn_Icc hψ ⟨le_rfl, Real.pi_pos.le⟩
      (b := 2 * Real.pi - s) ⟨by linarith [hs.2], by linarith⟩ (by linarith [hs.2])
    rwa [psiPrimH_zero, psiPrimH_two_pi_sub hψ] at h

private lemma psiPrimH_le_of_abs_sub_pi {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) {x y : ℝ}
    (hy : |y - Real.pi| ≤ |x - Real.pi|) (hx : |x - Real.pi| ≤ Real.pi) :
    psiPrimH ψ x ≤ psiPrimH ψ y := by
  have hsym : ∀ z : ℝ, psiPrimH ψ z = psiPrimH ψ (Real.pi - |z - Real.pi|) := fun z ↦ by
    rcases le_total z Real.pi with hz | hz
    · rw [abs_of_nonpos (sub_nonpos.mpr hz)]; ring_nf
    · rw [abs_of_nonneg (sub_nonneg.mpr hz), show Real.pi - (z - Real.pi) = 2 * Real.pi - z by ring,
        psiPrimH_two_pi_sub hψ]
  rw [hsym x, hsym y]
  exact psiPrimH_monotoneOn_Icc hψ ⟨sub_nonneg.mpr hx, sub_le_self _ (abs_nonneg _)⟩
    ⟨sub_nonneg.mpr (hy.trans hx), sub_le_self _ (abs_nonneg _)⟩ (sub_le_sub_left hy _)

end PsiAntiderivatives

/-! ### 4. Part B: Vasil'ev Spline Weight `V*` for `ψ ∈ Ψ` and `γ ≥ 7π/5` -/

section PartB

/-- Unnormalized quadratic spline weight `Z(t)` of S. N. Vasil'ev (2001, Theorem 1). -/
noncomputable def vasilievZ (t : ℝ) : ℝ :=
  if t ≤ 1 / 7 then 2 * t / 7
  else if t ≤ 5 / 7 then -t ^ 2 / 2 + 3 * t / 7 - 1 / 98
  else t ^ 2 / 2 - t + 1 / 2

theorem vasilievZ_def (t : ℝ) :
    vasilievZ t =
      if t ≤ 1 / 7 then 2 * t / 7
      else if t ≤ 5 / 7 then -t ^ 2 / 2 + 3 * t / 7 - 1 / 98
      else t ^ 2 / 2 - t + 1 / 2 := by rfl

theorem vasilievZ_of_le_one_seventh {t : ℝ} (ht : t ≤ 1 / 7) :
    vasilievZ t = 2 * t / 7 := by
  rw [vasilievZ_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]

theorem vasilievZ_of_Ioc_one_seventh_five_sevenths {t : ℝ} (ht1 : 1 / 7 < t) (ht2 : t ≤ 5 / 7) :
    vasilievZ t = -t ^ 2 / 2 + 3 * t / 7 - 1 / 98 := by
  rw [vasilievZ_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht1)),
    ite_eq_left_iff.mpr (fun h ↦ absurd ht2 h)]

theorem vasilievZ_of_gt_five_sevenths {t : ℝ} (ht : 5 / 7 < t) :
    vasilievZ t = t ^ 2 / 2 - t + 1 / 2 := by
  rw [vasilievZ_def, ite_eq_right_iff.mpr (fun h ↦ by linarith),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht))]

private lemma continuous_vasilievZ : Continuous vasilievZ :=
  Continuous.if_le (by fun_prop)
    (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      (fun t ht ↦ by rw [ht]; norm_num))
    continuous_id continuous_const (fun t ht ↦ by rw [ht]; norm_num)

theorem vasilievZ_of_mem_Icc_mid {t : ℝ} (ht1 : 1 / 7 ≤ t) (ht2 : t ≤ 5 / 7) :
    vasilievZ t = -t ^ 2 / 2 + 3 * t / 7 - 1 / 98 := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · rw [vasilievZ_def]; norm_num
  · exact vasilievZ_of_Ioc_one_seventh_five_sevenths hlt ht2

theorem vasilievZ_of_ge_five_sevenths {t : ℝ} (ht : 5 / 7 ≤ t) :
    vasilievZ t = t ^ 2 / 2 - t + 1 / 2 := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [vasilievZ_def]; norm_num
  · exact vasilievZ_of_gt_five_sevenths hlt

private lemma integral_quad_poly (a b p q r : ℝ) :
    ∫ t in a..b, (p * t ^ 2 + q * t + r) =
      (p * b ^ 3 / 3 + q * b ^ 2 / 2 + r * b) - (p * a ^ 3 / 3 + q * a ^ 2 / 2 + r * a) := by
  have hder : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x : ℝ ↦ p * x ^ 3 / 3 + q * x ^ 2 / 2 + r * x)
        (p * t ^ 2 + q * t + r) t := fun t _ ↦ by
    have d1 : HasDerivAt (fun x : ℝ ↦ p * x ^ 3 / 3) (p * (3 * t ^ 2) / 3) t := by
      simpa using ((hasDerivAt_pow 3 t).const_mul p).div_const 3
    have d2 : HasDerivAt (fun x : ℝ ↦ q * x ^ 2 / 2) (q * (2 * t) / 2) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul q).div_const 2
    have d3 : HasDerivAt (fun x : ℝ ↦ r * x) r t := by simpa using (hasDerivAt_id t).const_mul r
    convert (d1.add d2).add d3 using 1; ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((by fun_prop : Continuous fun t : ℝ ↦ p * t ^ 2 + q * t + r).intervalIntegrable _ _)

/-- Exact integral of `vasilievZ` over `[0, 1]`. -/
theorem integral_vasilievZ : ∫ t in (0 : ℝ)..1, vasilievZ t = 47 / 1029 := by
  have hi := continuous_vasilievZ
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 7 : ℝ))
      (hi.intervalIntegrable _ _) (hi.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := (1 / 7 : ℝ)) (b := (5 / 7 : ℝ))
      (c := 1) (hi.intervalIntegrable _ _) (hi.intervalIntegrable _ _)]
  have h1 : ∫ t in (0 : ℝ)..(1 / 7), vasilievZ t =
      ∫ t in (0 : ℝ)..(1 / 7), (0 * t ^ 2 + (2 / 7) * t + 0) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht; rw [vasilievZ_of_le_one_seventh ht.2]; ring
  have h2 : ∫ t in (1 / 7 : ℝ)..(5 / 7), vasilievZ t =
      ∫ t in (1 / 7 : ℝ)..(5 / 7), ((-1 / 2) * t ^ 2 + (3 / 7) * t + (-1 / 98)) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht; rw [vasilievZ_of_mem_Icc_mid ht.1 ht.2]; ring
  have h3 : ∫ t in (5 / 7 : ℝ)..1, vasilievZ t =
      ∫ t in (5 / 7 : ℝ)..1, ((1 / 2) * t ^ 2 + (-1) * t + (1 / 2)) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht; rw [vasilievZ_of_ge_five_sevenths ht.1]; ring
  rw [h1, h2, h3, integral_quad_poly, integral_quad_poly, integral_quad_poly]; norm_num

/-- `vasilievZ` is a valid weight function on `[0, 1]`. -/
theorem isWeight_vasilievZ : IsWeight vasilievZ := by
  refine isWeight_of_continuous_pos_Ioo continuous_vasilievZ (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · by_cases h1 : s ≤ 1 / 7
    · rw [vasilievZ_of_le_one_seventh h1]; linarith [hs.1]
    · by_cases h2 : s ≤ 5 / 7
      · rw [vasilievZ_of_Ioc_one_seventh_five_sevenths (not_le.mp h1) h2]; nlinarith
      · rw [vasilievZ_of_gt_five_sevenths (not_le.mp h2)]
        rw [show s ^ 2 / 2 - s + 1 / 2 = (1 - s) ^ 2 / 2 by ring]; positivity
  · by_cases h1 : s ≤ 1 / 7
    · rw [vasilievZ_of_le_one_seventh h1]; linarith [hs.1]
    · by_cases h2 : s ≤ 5 / 7
      · rw [vasilievZ_of_Ioc_one_seventh_five_sevenths (not_le.mp h1) h2]; nlinarith
      · rw [vasilievZ_of_gt_five_sevenths (not_le.mp h2)]
        rw [show s ^ 2 / 2 - s + 1 / 2 = (1 - s) ^ 2 / 2 by ring]
        exact div_pos (sq_pos_of_pos (sub_pos.mpr hs.2)) two_pos

/-- Normalized Vasil'ev spline weight `V*(t) = Z(t) / ∫_0^1 Z(s) ds` (Section 6, Theorem 5 of
`arXiv:1703.04655v1`). -/
noncomputable def vasilievVStar (t : ℝ) : ℝ :=
  vasilievZ t / ∫ s in (0 : ℝ)..1, vasilievZ s

theorem vasilievVStar_def (t : ℝ) :
    vasilievVStar t = vasilievZ t / ∫ s in (0 : ℝ)..1, vasilievZ s := by rfl

@[simp]
theorem vasilievVStar_apply (t : ℝ) :
    vasilievVStar t = (1029 / 47 : ℝ) * vasilievZ t := by
  rw [vasilievVStar_def, integral_vasilievZ]; ring

/-- `vasilievVStar` is a normalized weight function on `[0, 1]`. -/
theorem isNormalizedWeight_vasilievVStar : IsNormalizedWeight vasilievVStar :=
  isNormalizedWeight_div_integral isWeight_vasilievZ

private lemma quad_double_ibp {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) {a b t p q r : ℝ}
    (ht : t ≠ 0) :
    ∫ s in a..b, (ψ (t * s) - psiMean ψ) * (p * s ^ 2 + q * s + r) =
      t⁻¹ * (psiPrimF ψ (t * b) * (p * b ^ 2 + q * b + r) -
        psiPrimF ψ (t * a) * (p * a ^ 2 + q * a + r)) +
      t⁻¹ ^ 2 * (psiPrimH ψ (t * b) * (2 * p * b + q) -
        psiPrimH ψ (t * a) * (2 * p * a + q)) -
      2 * p * t⁻¹ ^ 3 * ∫ u in (t * a)..(t * b), psiPrimH ψ u := by
  set P : ℝ → ℝ := fun s ↦ p * s ^ 2 + q * s + r
  set P' : ℝ → ℝ := fun s ↦ 2 * p * s + q
  have hψc := hψ.inPhiClass.continuous
  have hFc := psiPrimF_continuous hψ
  have hHc := psiPrimH_continuous hψ
  have hderF : ∀ s ∈ uIcc a b,
      HasDerivAt (fun x : ℝ ↦ psiPrimF ψ (t * x) / t) (ψ (t * s) - psiMean ψ) s := fun s _ ↦ by
    have h1 := ((psiPrimF_hasDerivAt hψ (t * s)).comp s ((hasDerivAt_id s).const_mul t)).div_const t
    simpa [mul_div_cancel_right₀ _ ht] using h1
  have hderP : ∀ s ∈ uIcc a b, HasDerivAt P (P' s) s := fun s _ ↦ by
    have d1 : HasDerivAt (fun x : ℝ ↦ p * x ^ 2) (2 * p * s) s := by
      convert (hasDerivAt_pow 2 s).const_mul p using 1; ring
    have d2 : HasDerivAt (fun x : ℝ ↦ q * x) q s := by simpa using (hasDerivAt_id s).const_mul q
    have h12 : HasDerivAt (fun x : ℝ ↦ p * x ^ 2 + q * x) (2 * p * s + q) s := d1.add d2
    simpa [P, P'] using h12.add_const r
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderP hderF
    ((by dsimp [P']; fun_prop : Continuous P').intervalIntegrable _ _)
    ((by fun_prop : Continuous fun s : ℝ ↦ ψ (t * s) - psiMean ψ).intervalIntegrable _ _)
  have hc1 : ∫ s in a..b, (ψ (t * s) - psiMean ψ) * P s =
      ∫ s in a..b, P s * (ψ (t * s) - psiMean ψ) :=
    intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
  have hderH : ∀ s ∈ uIcc a b,
      HasDerivAt (fun x : ℝ ↦ -psiPrimH ψ (t * x) / t) (psiPrimF ψ (t * s)) s := fun s _ ↦ by
    have h1 := (((psiPrimH_hasDerivAt hψ (t * s)).comp s
      ((hasDerivAt_id s).const_mul t)).neg).div_const t
    simpa [neg_div, mul_div_cancel_right₀ _ ht] using h1
  have hderP' : ∀ s ∈ uIcc a b, HasDerivAt P' (2 * p) s := fun s _ ↦ by
    have d1 : HasDerivAt (fun x : ℝ ↦ 2 * p * x) (2 * p) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * p)
    simpa [P'] using d1.add_const q
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderP' hderH
    intervalIntegrable_const
    ((by fun_prop : Continuous fun s : ℝ ↦ psiPrimF ψ (t * s)).intervalIntegrable _ _)
  have hc2 : ∫ s in a..b, P' s * (psiPrimF ψ (t * s) / t) =
      t⁻¹ * ∫ s in a..b, P' s * psiPrimF ψ (t * s) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hc3 : ∫ s in a..b, (2 * p) * (-psiPrimH ψ (t * s) / t) =
      -(2 * p * t⁻¹ ^ 2) * ∫ u in (t * a)..(t * b), psiPrimH ψ u := by
    have hpull : ∫ s in a..b, (2 * p) * (-psiPrimH ψ (t * s) / t) =
        -(2 * p * t⁻¹) * ∫ s in a..b, psiPrimH ψ (t * s) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hpull, intervalIntegral.integral_comp_mul_left _ ht, smul_eq_mul]; ring
  rw [hc1, hibp1, hc2, hibp2, hc3]; dsimp [P, P']; field_simp [ht]; ring

private lemma gammaKernel_vasilievZ_diff {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) {t : ℝ} (ht : 0 < t) :
    gammaKernel ψ vasilievZ t - psiMean ψ * (∫ s in (0 : ℝ)..1, vasilievZ s) =
      t⁻¹ ^ 3 * ((∫ u in (t / 7)..(5 * t / 7), psiPrimH ψ u) -
        ∫ u in (5 * t / 7)..t, psiPrimH ψ u) := by
  have hψc := hψ.inPhiClass.continuous
  have hZc := continuous_vasilievZ
  have hsub : gammaKernel ψ vasilievZ t - psiMean ψ * (∫ s in (0 : ℝ)..1, vasilievZ s) =
      ∫ s in (0 : ℝ)..1, (ψ (t * s) - psiMean ψ) * vasilievZ s := by
    rw [gammaKernel_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun s : ℝ ↦ ψ (t * s) * vasilievZ s).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun s : ℝ ↦ psiMean ψ * vasilievZ s).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hsub]
  have hf_cont : Continuous (fun s : ℝ ↦ (ψ (t * s) - psiMean ψ) * vasilievZ s) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 7 : ℝ))
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := (1 / 7 : ℝ)) (b := (5 / 7 : ℝ))
      (c := 1) (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)]
  have hi1 : ∫ s in (0 : ℝ)..(1 / 7), (ψ (t * s) - psiMean ψ) * vasilievZ s =
      ∫ s in (0 : ℝ)..(1 / 7), (ψ (t * s) - psiMean ψ) * (0 * s ^ 2 + (2 / 7) * s + 0) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le (by norm_num)] at hs; rw [vasilievZ_of_le_one_seventh hs.2]; ring
  have hi2 : ∫ s in (1 / 7 : ℝ)..(5 / 7), (ψ (t * s) - psiMean ψ) * vasilievZ s =
      ∫ s in (1 / 7 : ℝ)..(5 / 7),
        (ψ (t * s) - psiMean ψ) * ((-1 / 2) * s ^ 2 + (3 / 7) * s + (-1 / 98)) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le (by norm_num)] at hs; rw [vasilievZ_of_mem_Icc_mid hs.1 hs.2]; ring
  have hi3 : ∫ s in (5 / 7 : ℝ)..1, (ψ (t * s) - psiMean ψ) * vasilievZ s =
      ∫ s in (5 / 7 : ℝ)..1,
        (ψ (t * s) - psiMean ψ) * ((1 / 2) * s ^ 2 + (-1) * s + (1 / 2)) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le (by norm_num)] at hs; rw [vasilievZ_of_ge_five_sevenths hs.1]; ring
  rw [hi1, hi2, hi3, quad_double_ibp hψ ht.ne', quad_double_ibp hψ ht.ne',
    quad_double_ibp hψ ht.ne']
  simp only [mul_zero, psiPrimF_zero, psiPrimH_zero, mul_one,
    show t * (1 / 7 : ℝ) = t / 7 by ring, show t * (5 / 7 : ℝ) = 5 * t / 7 by ring]
  ring

private lemma integral_psiPrimH_compare {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) {t : ℝ}
    (ht : 7 * Real.pi / 5 ≤ t) :
    ∫ u in (5 * t / 7)..t, psiPrimH ψ u ≤ ∫ u in (t / 7)..(5 * t / 7), psiPrimH ψ u := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hHc : Continuous (psiPrimH ψ) := psiPrimH_continuous hψ
  have hH0 : ∀ u, 0 ≤ psiPrimH ψ u := psiPrimH_nonneg hψ
  have hsub : ∀ {a b c d : ℝ}, a ≤ c → c ≤ d → d ≤ b →
      ∫ u in c..d, psiPrimH ψ u ≤ ∫ u in a..b, psiPrimH ψ u := by
    intro a b c d hac hcd hdb
    have hsplit : ∫ u in a..b, psiPrimH ψ u =
        (∫ u in a..c, psiPrimH ψ u) + ((∫ u in c..d, psiPrimH ψ u) +
          ∫ u in d..b, psiPrimH ψ u) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hHc.intervalIntegrable c d)
        (hHc.intervalIntegrable d b), intervalIntegral.integral_add_adjacent_intervals
        (hHc.intervalIntegrable a c) (hHc.intervalIntegrable c b)]
    have h1 : 0 ≤ ∫ u in a..c, psiPrimH ψ u := intervalIntegral.integral_nonneg hac fun u _ ↦ hH0 u
    have h2 : 0 ≤ ∫ u in d..b, psiPrimH ψ u := intervalIntegral.integral_nonneg hdb fun u _ ↦ hH0 u
    linarith
  have hshift_per : ∀ a b : ℝ, ∫ u in (a + 2 * Real.pi)..(b + 2 * Real.pi), psiPrimH ψ u =
      ∫ v in a..b, psiPrimH ψ v := fun a b ↦
    (intervalIntegral.integral_comp_add_right (psiPrimH ψ) (2 * Real.pi)
      (a := a) (b := b)).symm.trans
      (intervalIntegral.integral_congr fun u _ ↦ psiPrimH_periodic hψ u)
  have hrefl_2pi : ∀ a b : ℝ, ∫ u in (2 * Real.pi - b)..(2 * Real.pi - a), psiPrimH ψ u =
      ∫ v in a..b, psiPrimH ψ v := fun a b ↦
    (intervalIntegral.integral_comp_sub_left (psiPrimH ψ) (2 * Real.pi)
      (a := a) (b := b)).symm.trans
      (intervalIntegral.integral_congr fun u _ ↦ psiPrimH_two_pi_sub hψ u)
  by_cases h1 : t ≤ 7 * Real.pi / 4
  · have hr := hrefl_2pi (2 * Real.pi - t) (2 * Real.pi - 5 * t / 7)
    rw [show 2 * Real.pi - (2 * Real.pi - 5 * t / 7) = 5 * t / 7 by ring,
      show 2 * Real.pi - (2 * Real.pi - t) = t by ring] at hr
    rw [hr]; exact hsub (by linarith) (by linarith) (by linarith)
  · push Not at h1
    by_cases h2 : t ≤ 2 * Real.pi
    · have hsh : ∫ u in (5 * t / 7)..t, psiPrimH ψ u =
          ∫ v in (3 * t / 7)..(5 * t / 7), psiPrimH ψ (v + 2 * t / 7) := by
        have hc := intervalIntegral.integral_comp_add_right (psiPrimH ψ) (2 * t / 7)
          (a := 3 * t / 7) (b := 5 * t / 7)
        rw [show 3 * t / 7 + 2 * t / 7 = 5 * t / 7 by ring,
          show 5 * t / 7 + 2 * t / 7 = t by ring] at hc
        exact hc.symm
      rw [hsh]
      have hdom : ∫ v in (3 * t / 7)..(5 * t / 7), psiPrimH ψ (v + 2 * t / 7) ≤
          ∫ v in (3 * t / 7)..(5 * t / 7), psiPrimH ψ v :=
        intervalIntegral.integral_mono_on (by linarith)
          ((by fun_prop : Continuous fun v : ℝ ↦ psiPrimH ψ (v + 2 * t / 7)).intervalIntegrable _ _)
          (hHc.intervalIntegrable _ _) (fun v hv ↦ psiPrimH_le_of_abs_sub_pi hψ
            (abs_le.mpr ⟨by rw [abs_of_nonneg (by linarith [hv.1])]; linarith [hv.1, hv.2],
              by rw [abs_of_nonneg (by linarith [hv.1])]; linarith [hv.1, hv.2]⟩)
            (by rw [abs_of_nonneg (by linarith [hv.1])]; linarith [hv.2]))
      exact hdom.trans (hsub (by linarith) (by linarith) le_rfl)
    · push Not at h2
      by_cases h3 : t ≤ 14 * Real.pi / 5
      · rw [← intervalIntegral.integral_add_adjacent_intervals (a := 5 * t / 7) (b := 2 * Real.pi)
            (c := t) (hHc.intervalIntegrable _ _) (hHc.intervalIntegrable _ _),
          ← intervalIntegral.integral_add_adjacent_intervals (a := t / 7) (b := Real.pi)
            (c := 5 * t / 7) (hHc.intervalIntegrable _ _) (hHc.intervalIntegrable _ _)]
        set L₁ : ℝ := 2 * Real.pi - 5 * t / 7
        set L₂ : ℝ := t - 2 * Real.pi
        have hpart1 : ∫ u in (5 * t / 7)..(2 * Real.pi), psiPrimH ψ u ≤
            ∫ u in (t / 7)..Real.pi, psiPrimH ψ u := by
          have hr : ∫ u in (5 * t / 7)..(2 * Real.pi), psiPrimH ψ u =
              ∫ w in (0 : ℝ)..L₁, psiPrimH ψ w := by
            have := hrefl_2pi 0 L₁
            rwa [sub_zero, show 2 * Real.pi - L₁ = 5 * t / 7 by dsimp [L₁]; ring] at this
          have hs : ∫ w in (0 : ℝ)..L₁, psiPrimH ψ (w + (Real.pi - L₁)) =
              ∫ v in (Real.pi - L₁)..Real.pi, psiPrimH ψ v := by
            have := intervalIntegral.integral_comp_add_right (psiPrimH ψ) (Real.pi - L₁)
              (a := (0 : ℝ)) (b := L₁)
            rwa [zero_add, add_sub_cancel] at this
          have hm : ∫ w in (0 : ℝ)..L₁, psiPrimH ψ w ≤
              ∫ w in (0 : ℝ)..L₁, psiPrimH ψ (w + (Real.pi - L₁)) :=
            intervalIntegral.integral_mono_on (by dsimp [L₁]; linarith) (hHc.intervalIntegrable _ _)
              ((by fun_prop : Continuous fun w : ℝ ↦
                psiPrimH ψ (w + (Real.pi - L₁))).intervalIntegrable _ _)
              (fun w hw ↦ psiPrimH_monotoneOn_Icc hψ
                ⟨hw.1, by have := hw.2; dsimp [L₁] at this; linarith⟩
                ⟨by have := hw.1; dsimp [L₁]; linarith,
                  by have := hw.2; dsimp [L₁] at this ⊢; linarith⟩
                (by dsimp [L₁]; linarith))
          rw [hr]; exact (hm.trans_eq hs).trans
            (hsub (by dsimp [L₁]; linarith) (by dsimp [L₁]; linarith) le_rfl)
        have hpart2 : ∫ u in (2 * Real.pi)..t, psiPrimH ψ u ≤
            ∫ u in Real.pi..(5 * t / 7), psiPrimH ψ u := by
          have hr : ∫ u in (2 * Real.pi)..t, psiPrimH ψ u = ∫ w in (0 : ℝ)..L₂, psiPrimH ψ w := by
            have := hshift_per 0 L₂
            rwa [zero_add, show L₂ + 2 * Real.pi = t by dsimp [L₂]; ring] at this
          have hs : ∫ w in (0 : ℝ)..L₂, psiPrimH ψ (Real.pi + L₂ - w) =
              ∫ v in Real.pi..(Real.pi + L₂), psiPrimH ψ v := by
            have := intervalIntegral.integral_comp_sub_left (psiPrimH ψ) (Real.pi + L₂)
              (a := (0 : ℝ)) (b := L₂)
            rwa [add_sub_cancel_right, sub_zero] at this
          have hm : ∫ w in (0 : ℝ)..L₂, psiPrimH ψ w ≤
              ∫ w in (0 : ℝ)..L₂, psiPrimH ψ (Real.pi + L₂ - w) :=
            intervalIntegral.integral_mono_on (by dsimp [L₂]; linarith) (hHc.intervalIntegrable _ _)
              ((by fun_prop : Continuous fun w : ℝ ↦
                psiPrimH ψ (Real.pi + L₂ - w)).intervalIntegrable _ _)
              (fun w hw ↦ by
                rw [show psiPrimH ψ (Real.pi + L₂ - w) = psiPrimH ψ (Real.pi - L₂ + w) by
                  rw [← psiPrimH_two_pi_sub hψ (Real.pi - L₂ + w)]; ring_nf]
                exact psiPrimH_monotoneOn_Icc hψ
                  ⟨hw.1, by have := hw.2; dsimp [L₂] at this; linarith⟩
                  ⟨by have := hw.1; dsimp [L₂]; linarith,
                    by have := hw.2; dsimp [L₂] at this ⊢; linarith⟩
                  (by dsimp [L₂]; linarith))
          rw [hr]; exact (hm.trans_eq hs).trans
            (hsub le_rfl (by dsimp [L₂]; linarith) (by dsimp [L₂]; linarith))
        linarith
      · push Not at h3
        by_cases h4 : t ≤ 7 * Real.pi / 2
        · have hsh : ∫ u in (5 * t / 7)..t, psiPrimH ψ u =
              ∫ v in (5 * t / 7 - 2 * Real.pi)..(t - 2 * Real.pi), psiPrimH ψ v := by
            simpa [sub_add_cancel] using hshift_per (5 * t / 7 - 2 * Real.pi) (t - 2 * Real.pi)
          rw [hsh, ← intervalIntegral.integral_add_adjacent_intervals
            (a := 5 * t / 7 - 2 * Real.pi) (b := t / 7) (c := t - 2 * Real.pi)
            (hHc.intervalIntegrable _ _) (hHc.intervalIntegrable _ _)]
          have hrefl : ∫ u in (t - 2 * Real.pi)..(2 * Real.pi), psiPrimH ψ u =
              ∫ w in (0 : ℝ)..(4 * Real.pi - t), psiPrimH ψ w := by
            have := hrefl_2pi 0 (4 * Real.pi - t)
            rwa [sub_zero, show 2 * Real.pi - (4 * Real.pi - t) = t - 2 * Real.pi by ring] at this
          have hle1 : ∫ v in (5 * t / 7 - 2 * Real.pi)..(t / 7), psiPrimH ψ v ≤
              ∫ u in (t - 2 * Real.pi)..(2 * Real.pi), psiPrimH ψ u := by
            rw [hrefl]; exact hsub (by linarith) (by linarith) (by linarith)
          have hcomb : (∫ v in (5 * t / 7 - 2 * Real.pi)..(t / 7), psiPrimH ψ v) +
              (∫ v in (t / 7)..(t - 2 * Real.pi), psiPrimH ψ v) ≤
              ∫ u in (t / 7)..(2 * Real.pi), psiPrimH ψ u := by
            rw [← intervalIntegral.integral_add_adjacent_intervals (a := t / 7)
              (b := t - 2 * Real.pi) (c := 2 * Real.pi)
              (hHc.intervalIntegrable _ _) (hHc.intervalIntegrable _ _)]
            linarith
          exact hcomb.trans (hsub le_rfl (by linarith) (by linarith))
        · push Not at h4
          set L : ℝ := 2 * t / 7
          have hL_ge : Real.pi ≤ L := by dsimp [L]; linarith
          set m : ℕ := ⌊L / (2 * Real.pi)⌋₊
          have hm_le : (m : ℝ) * (2 * Real.pi) ≤ L := by
            have := Nat.floor_le (div_nonneg (by linarith) Real.two_pi_pos.le)
            rwa [le_div_iff₀ Real.two_pi_pos] at this
          have hL_lt : L < ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
            have := Nat.lt_floor_add_one (L / (2 * Real.pi))
            rwa [div_lt_iff₀ Real.two_pi_pos, ← Nat.cast_add_one] at this
          have hI_nonneg : 0 ≤ ∫ u in (0 : ℝ)..(2 * Real.pi), psiPrimH ψ u :=
            intervalIntegral.integral_nonneg Real.two_pi_pos.le (fun u _ ↦ hH0 u)
          have hupper : ∫ u in (5 * t / 7)..t, psiPrimH ψ u ≤
              ((m + 1 : ℕ) : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), psiPrimH ψ u := by
            calc ∫ u in (5 * t / 7)..t, psiPrimH ψ u
                ≤ ∫ u in (5 * t / 7)..(5 * t / 7 + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi)),
                    psiPrimH ψ u :=
                  hsub le_rfl (by linarith) (by dsimp [L] at hL_lt; linarith)
              _ = ((m + 1 : ℕ) : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), psiPrimH ψ u :=
                  integral_periodic_nat_mul hHc (psiPrimH_periodic hψ) (5 * t / 7) (m + 1)
          rcases eq_or_ne m 0 with hm0 | hm_ne
          · rw [hm0] at hupper; simp only [Nat.zero_add, Nat.cast_one, one_mul] at hupper
            calc ∫ u in (5 * t / 7)..t, psiPrimH ψ u
                ≤ ∫ u in (0 : ℝ)..(2 * Real.pi), psiPrimH ψ u := hupper
              _ = ∫ u in (t / 7)..(t / 7 + 2 * Real.pi), psiPrimH ψ u := by
                  simpa [zero_add] using
                    ((psiPrimH_periodic hψ).intervalIntegral_add_eq (t / 7) 0).symm
              _ ≤ ∫ u in (t / 7)..(5 * t / 7), psiPrimH ψ u :=
                  hsub le_rfl (by linarith) (by dsimp [L] at hL_ge; linarith)
          · have hm_ge1 : (m + 1 : ℕ) ≤ 2 * m := by omega
            have h2m_le : ((2 * m : ℕ) : ℝ) * (2 * Real.pi) ≤ 2 * L := by push_cast; linarith
            calc ∫ u in (5 * t / 7)..t, psiPrimH ψ u
                ≤ ((m + 1 : ℕ) : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), psiPrimH ψ u := hupper
              _ ≤ ((2 * m : ℕ) : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), psiPrimH ψ u :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hm_ge1) hI_nonneg
              _ = ∫ u in (t / 7)..(t / 7 + ((2 * m : ℕ) : ℝ) * (2 * Real.pi)), psiPrimH ψ u :=
                  (integral_periodic_nat_mul hHc (psiPrimH_periodic hψ) (t / 7) (2 * m)).symm
              _ ≤ ∫ u in (t / 7)..(5 * t / 7), psiPrimH ψ u :=
                  hsub le_rfl (le_add_of_nonneg_right (by positivity))
                    (by dsimp [L] at h2m_le; linarith)

/-- **Vasil'ev (2001) Spline Weight Inequality** (Section 6, used in Theorem 5 of
`arXiv:1703.04655v1`): for every `ψ ∈ Ψ` and `γ ≥ 7π / 5`,
`psiMean ψ ≤ GFunc ψ vasilievVStar 1 γ`. -/
theorem psiMean_le_GFunc_vasilievVStar
    {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) {γ : ℝ} (hγ : 7 * Real.pi / 5 ≤ γ) :
    psiMean ψ ≤ GFunc ψ vasilievVStar 1 γ := by
  have hnorm := isNormalizedWeight_vasilievVStar
  rw [le_GFunc_iff hψ.inPhiClass hnorm.isWeight]
  intro t ht; rw [one_mul]
  have habs : gammaKernel ψ vasilievVStar t = gammaKernel ψ vasilievVStar |t| := by
    rcases le_or_gt 0 t with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg h0, gammaKernel_neg_of_even hψ.even]
  rw [habs]
  set u : ℝ := |t|
  have hu : 7 * Real.pi / 5 ≤ u := hγ.trans ht
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hI_pos : 0 < ∫ s in (0 : ℝ)..1, vasilievZ s := isWeight_vasilievZ.integral_pos
  have hkern : gammaKernel ψ vasilievVStar u =
      (gammaKernel ψ vasilievZ u) / ∫ s in (0 : ℝ)..1, vasilievZ s := by
    rw [gammaKernel_def, gammaKernel_def]
    simp_rw [vasilievVStar_def, ← mul_div_assoc, intervalIntegral.integral_div]
  rw [hkern, le_div_iff₀ hI_pos, ← sub_nonneg, gammaKernel_vasilievZ_diff hψ hu_pos]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (integral_psiPrimH_compare hψ hu))

end PartB

/-! ### 5. Part C: Vasil'ev Step Weight `V̂` for `ψ ∈ Ψ` and `γ = π` -/

section PartC

/-- Normalized step weight `V̂(t) = 5/4` on `[0, 1/2]` and `3/4` on `(1/2, 1]`
(Vasil'ev 2001, Theorem 2; Section 6, Theorem 6 of `arXiv:1703.04655v1`). -/
noncomputable def vasilievVHat (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 5 / 4 else 3 / 4

theorem vasilievVHat_def (t : ℝ) :
    vasilievVHat t = if t ≤ 1 / 2 then 5 / 4 else 3 / 4 := by rfl

theorem vasilievVHat_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : vasilievVHat t = 5 / 4 := by
  rw [vasilievVHat_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]

theorem vasilievVHat_of_gt_half {t : ℝ} (ht : 1 / 2 < t) : vasilievVHat t = 3 / 4 := by
  rw [vasilievVHat_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht))]

@[simp]
theorem vasilievVHat_zero : vasilievVHat 0 = 5 / 4 := vasilievVHat_of_le_half (by norm_num)

@[simp]
theorem vasilievVHat_one : vasilievVHat 1 = 3 / 4 := vasilievVHat_of_gt_half (by norm_num)

private lemma integrableOn_vasilievVHat_Icc (a b : ℝ) :
    IntegrableOn vasilievVHat (Icc a b) volume := by
  refine IntegrableOn.mono_set (t := Iic (1 / 2 : ℝ) ∩ Icc a b ∪ Ioi (1 / 2 : ℝ) ∩ Icc a b) ?_
    (fun s hs ↦ by
      rcases le_or_gt s (1 / 2 : ℝ) with h | h
      · exact Or.inl ⟨h, hs⟩
      · exact Or.inr ⟨h, hs⟩)
  rw [integrableOn_union]
  refine ⟨(integrableOn_const (hs := measure_Icc_lt_top.ne)).mono_set inter_subset_right
      |>.congr_fun (fun s hs ↦ (vasilievVHat_of_le_half hs.1).symm)
        (measurableSet_Iic.inter measurableSet_Icc),
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).mono_set inter_subset_right
      |>.congr_fun (fun s hs ↦ (vasilievVHat_of_gt_half hs.1).symm)
        (measurableSet_Ioi.inter measurableSet_Icc)⟩

/-- `vasilievVHat` is a normalized weight function on `[0, 1]`. -/
theorem isNormalizedWeight_vasilievVHat : IsNormalizedWeight vasilievVHat := by
  rw [isNormalizedWeight_iff, isWeight_iff]
  have hint_l : IntervalIntegrable vasilievVHat volume 0 (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      (integrableOn_vasilievVHat_Icc 0 (1 / 2))
  have hint_r : IntervalIntegrable vasilievVHat volume (1 / 2) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      (integrableOn_vasilievVHat_Icc (1 / 2) 1)
  refine ⟨⟨integrableOn_vasilievVHat_Icc 0 1,
    fun s _ ↦ by unfold vasilievVHat; split_ifs <;> norm_num,
    Filter.Eventually.of_forall (fun s ↦ by unfold vasilievVHat; split_ifs <;> norm_num)⟩, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_l hint_r]
  have hl : ∫ s in (0 : ℝ)..(1 / 2), vasilievVHat s = 5 / 8 := by
    have hc : ∫ s in (0 : ℝ)..(1 / 2), vasilievVHat s = ∫ _ in (0 : ℝ)..(1 / 2), (5 / 4 : ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le (by norm_num)] at hs; exact vasilievVHat_of_le_half hs.2
    rw [hc, intervalIntegral.integral_const]; norm_num
  have hr : ∫ s in (1 / 2 : ℝ)..1, vasilievVHat s = 3 / 8 := by
    have hc : ∫ s in (1 / 2 : ℝ)..1, vasilievVHat s = ∫ _ in (1 / 2 : ℝ)..1, (3 / 4 : ℝ) :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ by
        rw [uIoc_of_le (by norm_num)] at hs; exact vasilievVHat_of_gt_half hs.1)
    rw [hc, intervalIntegral.integral_const]; norm_num
  rw [hl, hr]; norm_num

private lemma gammaKernel_vasilievVHat_eq {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) {t : ℝ} (ht : 0 < t) :
    gammaKernel ψ vasilievVHat t - (3 / 4 : ℝ) * psiMean ψ =
      (4 * t)⁻¹ * (psiMean ψ * t + 2 * psiPrimF ψ (t / 2) + 3 * psiPrimF ψ t) := by
  have hψc := hψ.inPhiClass.continuous
  have hint_l : IntervalIntegrable (fun s : ℝ ↦ ψ (t * s) * vasilievVHat s) volume 0 (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
      (((by fun_prop : Continuous fun s : ℝ ↦ ψ (t * s) * (5 / 4 : ℝ)).integrableOn_Ioc).congr_fun
        (fun s hs ↦ by rw [vasilievVHat_of_le_half hs.2]) measurableSet_Ioc)
  have hint_r : IntervalIntegrable (fun s : ℝ ↦ ψ (t * s) * vasilievVHat s) volume (1 / 2) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
      (((by fun_prop : Continuous fun s : ℝ ↦ ψ (t * s) * (3 / 4 : ℝ)).integrableOn_Ioc).congr_fun
        (fun s hs ↦ by rw [vasilievVHat_of_gt_half hs.1]) measurableSet_Ioc)
  rw [gammaKernel_def, ← intervalIntegral.integral_add_adjacent_intervals hint_l hint_r]
  have hl : ∫ s in (0 : ℝ)..(1 / 2), ψ (t * s) * vasilievVHat s =
      (5 / 4) * t⁻¹ * ∫ u in (0 : ℝ)..(t / 2), ψ u := by
    have hc : ∫ s in (0 : ℝ)..(1 / 2), ψ (t * s) * vasilievVHat s =
        ∫ s in (0 : ℝ)..(1 / 2), (5 / 4 : ℝ) * ψ (t * s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le (by norm_num)] at hs; rw [vasilievVHat_of_le_half hs.2]; ring
    rw [hc, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ ht.ne',
      smul_eq_mul, mul_zero, show t * (1 / 2 : ℝ) = t / 2 by ring]; ring
  have hr : ∫ s in (1 / 2 : ℝ)..1, ψ (t * s) * vasilievVHat s =
      (3 / 4) * t⁻¹ * ∫ u in (t / 2)..t, ψ u := by
    have hc : ∫ s in (1 / 2 : ℝ)..1, ψ (t * s) * vasilievVHat s =
        ∫ s in (1 / 2 : ℝ)..1, (3 / 4 : ℝ) * ψ (t * s) :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ by
        rw [uIoc_of_le (by norm_num)] at hs; rw [vasilievVHat_of_gt_half hs.1]; ring)
    rw [hc, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ ht.ne',
      smul_eq_mul, mul_one, show t * (1 / 2 : ℝ) = t / 2 by ring]; ring
  have hsplit : ∫ u in (0 : ℝ)..t, ψ u =
      (∫ u in (0 : ℝ)..(t / 2), ψ u) + ∫ u in (t / 2)..t, ψ u :=
    (intervalIntegral.integral_add_adjacent_intervals (hψc.intervalIntegrable _ _)
      (hψc.intervalIntegrable _ _)).symm
  rw [hl, hr, psiPrimF_eq_sub hψ (t / 2), psiPrimF_eq_sub hψ t, hsplit]
  field_simp [ht.ne']; ring

/-- **Vasil'ev (2001) Step Weight Inequality** (Section 6, used in Theorem 6 of
`arXiv:1703.04655v1`): for every `ψ ∈ Ψ`, `(3 / 4) * psiMean ψ ≤ GFunc ψ vasilievVHat 1 π`. -/
theorem three_fourths_psiMean_le_GFunc_vasilievVHat
    {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) :
    (3 / 4 : ℝ) * psiMean ψ ≤ GFunc ψ vasilievVHat 1 Real.pi := by
  have hnorm := isNormalizedWeight_vasilievVHat
  rw [le_GFunc_iff hψ.inPhiClass hnorm.isWeight]
  intro x hx; rw [one_mul]
  have habs : gammaKernel ψ vasilievVHat x = gammaKernel ψ vasilievVHat |x| := by
    rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg h0, gammaKernel_neg_of_even hψ.even]
  rw [habs]
  set t : ℝ := |x|
  have ht : Real.pi ≤ t := hx
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht_pos : 0 < t := lt_of_lt_of_le hpi ht
  have hA_pos : 0 < psiMean ψ := hψ.inPhiClass.psiMean_pos
  rw [← sub_nonneg, gammaKernel_vasilievVHat_eq hψ ht_pos]
  refine mul_nonneg (by positivity) ?_
  by_cases h1 : t ≤ 2 * Real.pi
  · linarith [psiPrimF_nonneg_on_Icc hψ ⟨ht, h1⟩,
      psiPrimF_ge_neg_mul_on_Icc hψ (r := t / 2) (by linarith)]
  · push Not at h1
    by_cases h2 : t ≤ 3 * Real.pi
    · set r : ℝ := t - 2 * Real.pi
      have hr0 : 0 ≤ r := by dsimp [r]; linarith
      have hrpi : r ≤ Real.pi := by dsimp [r]; linarith
      have hFt : psiPrimF ψ t = psiPrimF ψ r := by
        rw [show t = r + 2 * Real.pi by dsimp [r]; ring, psiPrimF_periodic hψ]
      by_cases hr23 : r ≤ 2 * Real.pi / 3
      · rw [hFt]
        have hF2 := psiPrimF_nonneg_on_Icc hψ (u := t / 2) ⟨by linarith, by linarith⟩
        have hFr := psiPrimF_ge_neg_mul_on_Icc hψ hr0
        have hAr : 0 ≤ psiMean ψ * (2 * Real.pi - 2 * r) := mul_nonneg hA_pos.le (by linarith)
        have : psiMean ψ * t - 3 * psiMean ψ * r = psiMean ψ * (2 * Real.pi - 2 * r) := by
          dsimp [r]; ring
        linarith
      · push Not at hr23
        have hψc := hψ.inPhiClass.continuous
        have hint_pi : ∫ v in (0 : ℝ)..Real.pi, ψ v = psiMean ψ * Real.pi := by
          rw [hψ.psiMean_eq_pi_avg]; field_simp [hpi.ne']
        have hF_pi_sub : ∀ s : ℝ, psiPrimF ψ s =
            psiMean ψ * (Real.pi - s) - ∫ v in s..Real.pi, ψ v := fun s ↦ by
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (μ := volume) (a := 0) (b := s) (c := Real.pi)
            (hψc.intervalIntegrable 0 s) (hψc.intervalIntegrable s Real.pi)
          rw [psiPrimF_eq_sub hψ]; linarith
        have hF2_sym : psiPrimF ψ (t / 2) = -psiPrimF ψ (Real.pi - r / 2) := by
          rw [show t / 2 = 2 * Real.pi - (Real.pi - r / 2) by dsimp [r]; ring,
            psiPrimF_two_pi_sub hψ]
        rw [hFt, hF2_sym, hF_pi_sub (Real.pi - r / 2), hF_pi_sub r]
        have hint_mono : ∫ v in r..Real.pi, ψ v ≤ ∫ v in (Real.pi - r / 2)..Real.pi, ψ v := by
          rw [← intervalIntegral.integral_add_adjacent_intervals (a := Real.pi - r / 2) (b := r)
            (c := Real.pi) (hψc.intervalIntegrable _ _) (hψc.intervalIntegrable _ _)]
          have hnn : 0 ≤ ∫ v in (Real.pi - r / 2)..r, ψ v :=
            intervalIntegral.integral_nonneg (by linarith) (fun v _ ↦ hψ.inPhiClass.nonneg v)
          linarith
        have hint_le_pi : ∫ v in r..Real.pi, ψ v ≤ psiMean ψ * Real.pi := by
          rw [← hint_pi, ← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := r)
            (c := Real.pi) (hψc.intervalIntegrable _ _) (hψc.intervalIntegrable _ _)]
          have hnn : 0 ≤ ∫ v in (0 : ℝ)..r, ψ v :=
            intervalIntegral.integral_nonneg hr0 (fun v _ ↦ hψ.inPhiClass.nonneg v)
          linarith
        have hA_rem : 0 ≤ psiMean ψ * (4 * Real.pi - 3 * r) := mul_nonneg hA_pos.le (by linarith)
        have halg : psiMean ψ * t +
            2 * -(psiMean ψ * (Real.pi - (Real.pi - r / 2)) -
              ∫ v in (Real.pi - r / 2)..Real.pi, ψ v) +
            3 * (psiMean ψ * (Real.pi - r) - ∫ v in r..Real.pi, ψ v) =
            psiMean ψ * (4 * Real.pi - 3 * r) + (psiMean ψ * Real.pi - ∫ v in r..Real.pi, ψ v) +
              2 * ((∫ v in (Real.pi - r / 2)..Real.pi, ψ v) - ∫ v in r..Real.pi, ψ v) := by
          dsimp [r]; ring
        linarith
    · push Not at h2
      by_cases h3 : t ≤ 4 * Real.pi
      · have hF2 := psiPrimF_nonneg_on_Icc hψ (u := t / 2) ⟨by linarith, by linarith⟩
        have hFt : 0 ≤ psiPrimF ψ t := by
          rw [show t = (t - 2 * Real.pi) + 2 * Real.pi by ring, psiPrimF_periodic hψ]
          exact psiPrimF_nonneg_on_Icc hψ ⟨by linarith, by linarith⟩
        linarith [mul_nonneg hA_pos.le ht_pos.le]
      · push Not at h3
        by_cases h4 : t ≤ 5 * Real.pi
        · set r : ℝ := t - 4 * Real.pi
          have hr0 : 0 ≤ r := by dsimp [r]; linarith
          have hrpi : r ≤ Real.pi := by dsimp [r]; linarith
          have hF2 : psiPrimF ψ (t / 2) = psiPrimF ψ (r / 2) := by
            rw [show t / 2 = r / 2 + 2 * Real.pi by dsimp [r]; ring, psiPrimF_periodic hψ]
          have hFt : psiPrimF ψ t = psiPrimF ψ r := by
            rw [show t = (r + 2 * Real.pi) + 2 * Real.pi by dsimp [r]; ring,
              psiPrimF_periodic hψ, psiPrimF_periodic hψ]
          rw [hF2, hFt]
          have hb1 := psiPrimF_ge_neg_mul_on_Icc hψ (r := r / 2) (by linarith)
          have hb2 := psiPrimF_ge_neg_mul_on_Icc hψ hr0
          have hA_rem : 0 ≤ psiMean ψ * (4 * Real.pi - 3 * r) := mul_nonneg hA_pos.le (by linarith)
          have halg : psiMean ψ * t + 2 * (-psiMean ψ * (r / 2)) + 3 * (-psiMean ψ * r) =
              psiMean ψ * (4 * Real.pi - 3 * r) := by dsimp [r]; ring
          linarith
        · push Not at h4
          linarith [psiPrimF_ge_neg_pi hψ (t / 2), psiPrimF_ge_neg_pi hψ t,
            mul_nonneg hA_pos.le (by linarith : 0 ≤ t - 5 * Real.pi)]

end PartC

end Papers.arxiv_1703_04655
