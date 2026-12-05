module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Niyazi Cankaya, Olcay Arslan, "On
   the Robustness and Asymptotic Properties for Maximum Likelihood Estimators of Parameters in
   Exponential Power and its Scale Mixture Form Distributions", arXiv:1707.05857 (v1),
   https://arxiv.org/abs/1707.05857. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1707_05857.AsymptoticESEPFisher
public import Papers.arxiv_1707_05857.AsymptoticESEPScore

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Closed-Form ESN Score and Piecewise-Linear Seam Lipschitz Bound

This module establishes the closed-form ESN (`α = 2`) log-likelihood score (`esn_score_eq`) and
uniform Lipschitz continuity across the location seam `τ 0 = x` (`esn_score_seam_lipschitz`) via
`norm_sub_le_of_piecewise_linear_split` (`arXiv:1707.05857v1`, Section 4.1, lines 488–491).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators

namespace Papers.arxiv_1707_05857

/-- Closed-form ESN (`α = 2`) score vector components valid everywhere on `esepParamSpace`
(including across the seam `x = τ 0`). -/
theorem esn_score_eq {τ : EuclideanSpace ℝ (Fin 3)} (hτ : τ ∈ esepParamSpace) (x : ℝ) :
    logLikScore (esepParamDensity 2) τ x 0 =
      (x - τ 0) / (skewScaleFactor (τ 2) (x - τ 0) ^ 2 * τ 1 ^ 2) ∧
    logLikScore (esepParamDensity 2) τ x 1 =
      -1 / τ 1 + (x - τ 0) ^ 2 / (skewScaleFactor (τ 2) (x - τ 0) ^ 2 * τ 1 ^ 3) ∧
    logLikScore (esepParamDensity 2) τ x 2 =
      -((x - τ 0) ^ 2 * Real.sign (x - τ 0) /
        (skewScaleFactor (τ 2) (x - τ 0) ^ 3 * τ 1 ^ 2)) := by
  obtain ⟨h0, h1, h2⟩ := logLikScore_esepParamDensity (by norm_num : (1 : ℝ) < 2) hτ x
  have hs := skewScaleFactor_pos hτ.2 (x - τ 0)
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hD : (√2 * skewScaleFactor (τ 2) (x - τ 0) * τ 1) ^ (2 : ℝ) =
      2 * skewScaleFactor (τ 2) (x - τ 0) ^ 2 * τ 1 ^ 2 := by
    rw [Real.rpow_two, mul_pow, mul_pow, hsq2]
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, hD, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_assoc, abs_mul_sign]
    field_simp [hs.ne', hτ.1.ne']
  · rw [h1, hD, Real.rpow_two, sq_abs]
    field_simp [hs.ne', hτ.1.ne']
  · rw [h2, hD, Real.rpow_two, sq_abs]
    field_simp [hs.ne', hτ.1.ne']

private lemma euclidean_norm_le_sum_abs {p : ℕ} (w : EuclideanSpace ℝ (Fin p)) :
    ‖w‖ ≤ ∑ j : Fin p, |w j| := by
  have hw : w = ∑ j : Fin p, w j • coordBasis j := by
    ext k; simp [Finset.sum_apply]
  calc
    ‖w‖ = ‖∑ j : Fin p, w j • coordBasis j‖ := by conv_lhs => rw [hw]
    _ ≤ ∑ j : Fin p, ‖w j • coordBasis j‖ := norm_sum_le _ _
    _ = ∑ j : Fin p, |w j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, coordBasis_def, PiLp.norm_single, norm_one, mul_one]

private def esnSeamBranch (x sgn : ℝ) (τ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![
    (x - τ 0) / ((1 - sgn * τ 2) ^ 2 * τ 1 ^ 2),
    -1 / τ 1 + (x - τ 0) ^ 2 / ((1 - sgn * τ 2) ^ 2 * τ 1 ^ 3),
    -((x - τ 0) ^ 2 * sgn / ((1 - sgn * τ 2) ^ 3 * τ 1 ^ 2))
  ]

private lemma esnSeamBranch_zero (x sgn : ℝ) (τ : EuclideanSpace ℝ (Fin 3)) :
    esnSeamBranch x sgn τ 0 = (x - τ 0) / ((1 - sgn * τ 2) ^ 2 * τ 1 ^ 2) := rfl

private lemma esnSeamBranch_one (x sgn : ℝ) (τ : EuclideanSpace ℝ (Fin 3)) :
    esnSeamBranch x sgn τ 1 =
      -1 / τ 1 + (x - τ 0) ^ 2 / ((1 - sgn * τ 2) ^ 2 * τ 1 ^ 3) := rfl

private lemma esnSeamBranch_two (x sgn : ℝ) (τ : EuclideanSpace ℝ (Fin 3)) :
    esnSeamBranch x sgn τ 2 =
      -((x - τ 0) ^ 2 * sgn / ((1 - sgn * τ 2) ^ 3 * τ 1 ^ 2)) := rfl

private lemma esnSeamBranch_contDiffOn (x : ℝ) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (j : Fin 3) :
    ContDiffOn ℝ 1 (fun τ ↦ esnSeamBranch x sgn τ j) esepParamSpace := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff (n := (1 : WithTop ℕ∞))
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff (n := (1 : WithTop ℕ∞))
  have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff (n := (1 : WithTop ℕ∞))
  have hs_ne : ∀ τ ∈ esepParamSpace, 1 - sgn * τ 2 ≠ 0 := fun τ hτ ↦ by
    rcases hsgn with rfl | rfl <;> linarith [hτ.2.1, hτ.2.2]
  have hs2_ne : ∀ τ ∈ esepParamSpace, (1 - sgn * τ 2) ^ 2 * τ 1 ^ 2 ≠ 0 := fun τ hτ ↦
    mul_ne_zero (pow_ne_zero 2 (hs_ne τ hτ)) (pow_ne_zero 2 hτ.1.ne')
  have hs3_ne : ∀ τ ∈ esepParamSpace, (1 - sgn * τ 2) ^ 2 * τ 1 ^ 3 ≠ 0 := fun τ hτ ↦
    mul_ne_zero (pow_ne_zero 2 (hs_ne τ hτ)) (pow_ne_zero 3 hτ.1.ne')
  have hs4_ne : ∀ τ ∈ esepParamSpace, (1 - sgn * τ 2) ^ 3 * τ 1 ^ 2 ≠ 0 := fun τ hτ ↦
    mul_ne_zero (pow_ne_zero 3 (hs_ne τ hτ)) (pow_ne_zero 2 hτ.1.ne')
  have hlin : ContDiff ℝ 1 (fun τ : EuclideanSpace ℝ (Fin 3) ↦ 1 - sgn * τ 2) :=
    contDiff_const.sub (contDiff_const.mul hp2)
  have hnum0 : ContDiff ℝ 1 (fun τ : EuclideanSpace ℝ (Fin 3) ↦ x - τ 0) :=
    contDiff_const.sub hp0
  fin_cases j
  · exact hnum0.contDiffOn.div ((hlin.pow 2).mul (hp1.pow 2)).contDiffOn hs2_ne
  · exact (contDiff_const.contDiffOn.div (s := esepParamSpace) hp1.contDiffOn
        fun _ hτ ↦ hτ.1.ne').add
      ((hnum0.pow 2).contDiffOn.div ((hlin.pow 2).mul (hp1.pow 3)).contDiffOn hs3_ne)
  · exact (((hnum0.pow 2).mul contDiff_const).contDiffOn.div
      ((hlin.pow 3).mul (hp1.pow 2)).contDiffOn hs4_ne).neg

private lemma hasDerivAt_inv_pow_add {a : ℝ} (ha : a ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    HasDerivAt (fun t : ℝ ↦ ((a + t) ^ m)⁻¹) (-(m : ℝ) / a ^ (m + 1)) 0 := by
  have hbase : HasDerivAt (fun t : ℝ ↦ a + t) 1 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) a).fun_add (hasDerivAt_id (0 : ℝ))
  have hpow : HasDerivAt (fun t : ℝ ↦ (a + t) ^ m) ((m : ℝ) * (a + 0) ^ (m - 1) * 1) 0 :=
    hbase.fun_pow m
  have hinv := hpow.inv (pow_ne_zero m (by simpa using ha))
  refine hinv.congr_deriv ?_
  cases m with
  | zero => omega
  | succ k =>
    simp only [add_zero, Nat.succ_sub_one, mul_one, pow_succ]
    field_simp [ha]

private lemma hasDerivAt_inv_pow_skew_add {sgn a : ℝ} (hs : 1 - sgn * a ≠ 0) (m : ℕ)
    (hm : 1 ≤ m) :
    HasDerivAt (fun t : ℝ ↦ ((1 - sgn * (a + t)) ^ m)⁻¹)
      ((m : ℝ) * sgn / (1 - sgn * a) ^ (m + 1)) 0 := by
  have hbase : HasDerivAt (fun t : ℝ ↦ 1 - sgn * (a + t)) (-sgn) 0 := by
    have := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
      (((hasDerivAt_const (0 : ℝ) a).fun_add (hasDerivAt_id (0 : ℝ))).const_mul sgn)
    exact this.congr_deriv (by ring)
  have hpow : HasDerivAt (fun t : ℝ ↦ (1 - sgn * (a + t)) ^ m)
      ((m : ℝ) * (1 - sgn * (a + 0)) ^ (m - 1) * (-sgn)) 0 := hbase.fun_pow m
  have hinv := hpow.inv (pow_ne_zero m (by simpa using hs))
  refine hinv.congr_deriv ?_
  cases m with
  | zero => omega
  | succ k =>
    simp only [add_zero, Nat.succ_sub_one, pow_succ]
    field_simp [hs]

private lemma esnSeamBranch_partialDeriv₁_eval (x sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    {τ : EuclideanSpace ℝ (Fin 3)} (hτ : τ ∈ esepParamSpace) (j k : Fin 3) :
    partialDeriv₁ (fun τ' ↦ esnSeamBranch x sgn τ' j) k τ =
      if j = 0 then
        if k = 0 then -1 / ((1 - sgn * τ 2) ^ 2 * τ 1 ^ 2)
        else if k = 1 then -2 * (x - τ 0) / ((1 - sgn * τ 2) ^ 2 * τ 1 ^ 3)
        else 2 * sgn * (x - τ 0) / ((1 - sgn * τ 2) ^ 3 * τ 1 ^ 2)
      else if j = 1 then
        if k = 0 then -2 * (x - τ 0) / ((1 - sgn * τ 2) ^ 2 * τ 1 ^ 3)
        else if k = 1 then 1 / τ 1 ^ 2 - 3 * (x - τ 0) ^ 2 / ((1 - sgn * τ 2) ^ 2 * τ 1 ^ 4)
        else 2 * sgn * (x - τ 0) ^ 2 / ((1 - sgn * τ 2) ^ 3 * τ 1 ^ 3)
      else
        if k = 0 then 2 * sgn * (x - τ 0) / ((1 - sgn * τ 2) ^ 3 * τ 1 ^ 2)
        else if k = 1 then 2 * sgn * (x - τ 0) ^ 2 / ((1 - sgn * τ 2) ^ 3 * τ 1 ^ 3)
        else -3 * sgn ^ 2 * (x - τ 0) ^ 2 / ((1 - sgn * τ 2) ^ 4 * τ 1 ^ 2) := by
  have hs_pos : 0 < 1 - sgn * τ 2 := by
    rcases hsgn with rfl | rfl <;> linarith [hτ.2.1, hτ.2.2]
  have hσ_pos : 0 < τ 1 := hτ.1
  have hdiff : DifferentiableAt ℝ (fun τ' ↦ esnSeamBranch x sgn τ' j) τ :=
    ((esnSeamBranch_contDiffOn x hsgn j).differentiableOn one_ne_zero).differentiableAt
      (isOpen_esepParamSpace.mem_nhds hτ)
  rw [partialDeriv₁_eq_deriv_of_differentiableAt hdiff k]
  have hlin0 : HasDerivAt (fun t : ℝ ↦ x - (τ 0 + t)) (-1) 0 :=
    ((hasDerivAt_const (0 : ℝ) x).fun_sub
      ((hasDerivAt_const (0 : ℝ) (τ 0)).fun_add (hasDerivAt_id (0 : ℝ)))).congr_deriv (by ring)
  fin_cases j <;> fin_cases k <;> (conv_rhs => simp [Fin.ext_iff])
  · have hev : (fun t : ℝ ↦ esnSeamBranch x sgn (τ + t • coordBasis 0) 0) =ᶠ[𝓝 0]
        (fun t : ℝ ↦ (x - (τ 0 + t)) / ((1 - sgn * τ 2) ^ 2 * τ 1 ^ 2)) :=
      Eventually.of_forall fun t ↦ by simp [esnSeamBranch_zero]
    have h1 := (hlin0.div_const ((1 - sgn * τ 2) ^ 2 * τ 1 ^ 2)).congr_of_eventuallyEq hev
    refine (h1.congr_deriv ?_).deriv
    ring
  · let c := (x - τ 0) / (1 - sgn * τ 2) ^ 2
    have hev : (fun t : ℝ ↦ esnSeamBranch x sgn (τ + t • coordBasis 1) 0) =ᶠ[𝓝 0]
        (fun t : ℝ ↦ c * ((τ 1 + t) ^ 2)⁻¹) := Eventually.of_forall fun t ↦ by
      simp [esnSeamBranch_zero, c, div_eq_mul_inv, mul_left_comm, mul_comm]
    have h1 := ((hasDerivAt_inv_pow_add hσ_pos.ne' 2 (by norm_num)).const_mul c)
      |>.congr_of_eventuallyEq hev
    refine (h1.congr_deriv ?_).deriv
    dsimp [c]; field_simp [hs_pos.ne', hσ_pos.ne']
  · let c := (x - τ 0) / τ 1 ^ 2
    have hev : (fun t : ℝ ↦ esnSeamBranch x sgn (τ + t • coordBasis 2) 0) =ᶠ[𝓝 0]
        (fun t : ℝ ↦ c * ((1 - sgn * (τ 2 + t)) ^ 2)⁻¹) := Eventually.of_forall fun t ↦ by
      simp [esnSeamBranch_zero, c, div_eq_mul_inv, mul_assoc, mul_comm]
    have h1 := ((hasDerivAt_inv_pow_skew_add hs_pos.ne' 2 (by norm_num)).const_mul c)
      |>.congr_of_eventuallyEq hev
    refine (h1.congr_deriv ?_).deriv
    dsimp [c]; field_simp [hs_pos.ne', hσ_pos.ne']
  · have hev : (fun t : ℝ ↦ esnSeamBranch x sgn (τ + t • coordBasis 0) 1) =ᶠ[𝓝 0]
        (fun t : ℝ ↦ -1 / τ 1 + (x - (τ 0 + t)) ^ 2 / ((1 - sgn * τ 2) ^ 2 * τ 1 ^ 3)) :=
      Eventually.of_forall fun t ↦ by simp [esnSeamBranch_one]
    have h1 := ((hasDerivAt_const (0 : ℝ) (-1 / τ 1)).fun_add
      ((hlin0.fun_pow 2).div_const ((1 - sgn * τ 2) ^ 2 * τ 1 ^ 3))).congr_of_eventuallyEq hev
    refine (h1.congr_deriv ?_).deriv
    simp only [add_zero]; ring
  · let c := (x - τ 0) ^ 2 / (1 - sgn * τ 2) ^ 2
    have hbase : HasDerivAt (fun t : ℝ ↦ τ 1 + t) 1 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (τ 1)).fun_add (hasDerivAt_id (0 : ℝ))
    have hi1 := (hbase.inv (by simpa using hσ_pos.ne')).neg
    have hi3 := (hasDerivAt_inv_pow_add hσ_pos.ne' 3 (by norm_num)).const_mul c
    have hev : (fun t : ℝ ↦ esnSeamBranch x sgn (τ + t • coordBasis 1) 1) =ᶠ[𝓝 0]
        (fun t : ℝ ↦ -((τ 1 + t)⁻¹) + c * ((τ 1 + t) ^ 3)⁻¹) :=
      Eventually.of_forall fun t ↦ by
        simp [esnSeamBranch_one, c, div_eq_mul_inv, mul_left_comm, mul_comm]
    have h1 := (hi1.fun_add hi3).congr_of_eventuallyEq hev
    refine (h1.congr_deriv ?_).deriv
    dsimp [c]; simp only [add_zero]; field_simp [hs_pos.ne', hσ_pos.ne']; ring
  · let c := (x - τ 0) ^ 2 / τ 1 ^ 3
    have hev : (fun t : ℝ ↦ esnSeamBranch x sgn (τ + t • coordBasis 2) 1) =ᶠ[𝓝 0]
        (fun t : ℝ ↦ -1 / τ 1 + c * ((1 - sgn * (τ 2 + t)) ^ 2)⁻¹) :=
      Eventually.of_forall fun t ↦ by
        simp [esnSeamBranch_one, c, div_eq_mul_inv, mul_assoc, mul_comm]
    have h1 := ((hasDerivAt_const (0 : ℝ) (-1 / τ 1)).fun_add
      ((hasDerivAt_inv_pow_skew_add hs_pos.ne' 2 (by norm_num)).const_mul c))
      |>.congr_of_eventuallyEq hev
    refine (h1.congr_deriv ?_).deriv
    dsimp [c]; field_simp [hs_pos.ne', hσ_pos.ne']; ring
  · have hev : (fun t : ℝ ↦ esnSeamBranch x sgn (τ + t • coordBasis 0) 2) =ᶠ[𝓝 0]
        (fun t : ℝ ↦ -((x - (τ 0 + t)) ^ 2 * sgn / ((1 - sgn * τ 2) ^ 3 * τ 1 ^ 2))) :=
      Eventually.of_forall fun t ↦ by simp [esnSeamBranch_two]
    have h1 := ((((hlin0.fun_pow 2).mul_const sgn).div_const
      ((1 - sgn * τ 2) ^ 3 * τ 1 ^ 2)).neg).congr_of_eventuallyEq hev
    refine (h1.congr_deriv ?_).deriv
    simp only [add_zero]; ring
  · let c := (x - τ 0) ^ 2 * sgn / (1 - sgn * τ 2) ^ 3
    have hev : (fun t : ℝ ↦ esnSeamBranch x sgn (τ + t • coordBasis 1) 2) =ᶠ[𝓝 0]
        (fun t : ℝ ↦ -(c * ((τ 1 + t) ^ 2)⁻¹)) := Eventually.of_forall fun t ↦ by
      simp [esnSeamBranch_two, c, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    have h1 := ((hasDerivAt_inv_pow_add hσ_pos.ne' 2 (by norm_num)).const_mul c).neg
      |>.congr_of_eventuallyEq hev
    refine (h1.congr_deriv ?_).deriv
    dsimp [c]; field_simp [hs_pos.ne', hσ_pos.ne']
  · let c := (x - τ 0) ^ 2 * sgn / τ 1 ^ 2
    have hev : (fun t : ℝ ↦ esnSeamBranch x sgn (τ + t • coordBasis 2) 2) =ᶠ[𝓝 0]
        (fun t : ℝ ↦ -(c * ((1 - sgn * (τ 2 + t)) ^ 3)⁻¹)) := Eventually.of_forall fun t ↦ by
      simp [esnSeamBranch_two, c, div_eq_mul_inv, mul_assoc, mul_comm]
    have h1 := ((hasDerivAt_inv_pow_skew_add hs_pos.ne' 3 (by norm_num)).const_mul c).neg
      |>.congr_of_eventuallyEq hev
    refine (h1.congr_deriv ?_).deriv
    dsimp [c]; field_simp [hs_pos.ne', hσ_pos.ne']

private lemma esnSeamBranch_entry_le {θ₀ σ₀ ε₀ r₀ δ_b x sgn : ℝ}
    (hr₀ : 0 < r₀) (hδ_b : 0 < δ_b) (hδ_b_le1 : δ_b ≤ 1) (hsgn : sgn = 1 ∨ sgn = -1)
    (hK_sub : closedBall (toLp 2 ![θ₀, σ₀, ε₀]) (2 * r₀) ⊆ esepParamSpace)
    (hK_bounds : ∀ τ ∈ closedBall (toLp 2 ![θ₀, σ₀, ε₀]) (2 * r₀),
      δ_b ≤ τ 1 ∧ δ_b ≤ 1 - τ 2 ∧ δ_b ≤ 1 + τ 2)
    {τ : EuclideanSpace ℝ (Fin 3)} (hτ : τ ∈ closedBall (toLp 2 ![θ₀, σ₀, ε₀]) r₀)
    (j k : Fin 3) :
    |partialDeriv₁ (fun τ' ↦ esnSeamBranch x sgn τ' j) k τ| ≤
      (3 / δ_b ^ 6) * (1 + (1 + r₀) + (2 + 2 * r₀ ^ 2)) * (1 + |x - θ₀| ^ 2) := by
  let τ₀ : EuclideanSpace ℝ (Fin 3) := toLp 2 ![θ₀, σ₀, ε₀]
  have hτK : τ ∈ closedBall τ₀ (2 * r₀) := closedBall_subset_closedBall (by linarith) hτ
  have hτ_open : τ ∈ esepParamSpace := hK_sub hτK
  have hkb := hK_bounds τ hτK
  have hs_ge : δ_b ≤ 1 - sgn * τ 2 := by
    rcases hsgn with rfl | rfl <;> linarith [hkb.2.1, hkb.2.2]
  have hσ_ge : δ_b ≤ τ 1 := hkb.1
  have hs_pos : 0 < 1 - sgn * τ 2 := lt_of_lt_of_le hδ_b hs_ge
  have hσ_pos : 0 < τ 1 := lt_of_lt_of_le hδ_b hσ_ge
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hden_ge (a b : ℕ) (hab : a + b ≤ 6) : δ_b ^ 6 ≤ (1 - sgn * τ 2) ^ a * τ 1 ^ b := by
    have h1 : δ_b ^ 6 ≤ δ_b ^ (a + b) := pow_le_pow_of_le_one hδ_b.le hδ_b_le1 hab
    rw [pow_add] at h1
    exact h1.trans (mul_le_mul (pow_le_pow_left₀ hδ_b.le hs_ge a)
      (pow_le_pow_left₀ hδ_b.le hσ_ge b) (pow_nonneg hδ_b.le b) (pow_nonneg hs_pos.le a))
  have hu_le : |x - τ 0| ≤ |x - θ₀| + r₀ := by
    have hd0 : |τ 0 - θ₀| ≤ r₀ := by
      have hdist : ‖τ - τ₀‖ ≤ r₀ := by
        simpa only [dist_eq_norm] using mem_closedBall.mp (show τ ∈ closedBall τ₀ r₀ from hτ)
      simpa [τ₀, Real.norm_eq_abs] using (PiLp.norm_apply_le (τ - τ₀) 0).trans hdist
    calc
      |x - τ 0| = |(x - θ₀) - (τ 0 - θ₀)| := by congr 1; ring
      _ ≤ |x - θ₀| + |τ 0 - θ₀| := abs_sub _ _
      _ ≤ |x - θ₀| + r₀ := by linarith
  have hq_base : 1 ≤ 1 + |x - θ₀| ^ 2 := by linarith [sq_nonneg |x - θ₀|]
  have hu1 : |x - τ 0| ≤ (1 + r₀) * (1 + |x - θ₀| ^ 2) := by
    nlinarith [sq_nonneg (|x - θ₀| - 1), abs_nonneg (x - θ₀)]
  have hu2 : |x - τ 0| ^ 2 ≤ (2 + 2 * r₀ ^ 2) * (1 + |x - θ₀| ^ 2) := by
    have hsq : |x - τ 0| ^ 2 ≤ (|x - θ₀| + r₀) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu_le 2
    nlinarith [sq_nonneg (|x - θ₀| - r₀), sq_nonneg |x - θ₀|, sq_nonneg r₀]
  let M_entry : ℝ := (3 / δ_b ^ 6) * (1 + (1 + r₀) + (2 + 2 * r₀ ^ 2)) * (1 + |x - θ₀| ^ 2)
  have hnum_le (a0 a1 a2 : ℝ) (ha0 : 0 ≤ a0) (ha0' : a0 ≤ 3) (ha1 : 0 ≤ a1) (ha1' : a1 ≤ 3)
      (ha2 : 0 ≤ a2) (ha2' : a2 ≤ 3) :
      (a0 + a1 * |x - τ 0| + a2 * |x - τ 0| ^ 2) / δ_b ^ 6 ≤ M_entry := by
    have hnum : a0 + a1 * |x - τ 0| + a2 * |x - τ 0| ^ 2 ≤
        3 * (1 + (1 + r₀) + (2 + 2 * r₀ ^ 2)) * (1 + |x - θ₀| ^ 2) := by
      have t0 : a0 ≤ 3 * (1 + |x - θ₀| ^ 2) := by nlinarith
      have t1 : a1 * |x - τ 0| ≤ 3 * ((1 + r₀) * (1 + |x - θ₀| ^ 2)) := by
        nlinarith [abs_nonneg (x - τ 0)]
      have t2 : a2 * |x - τ 0| ^ 2 ≤ 3 * ((2 + 2 * r₀ ^ 2) * (1 + |x - θ₀| ^ 2)) := by
        nlinarith [sq_nonneg |x - τ 0|]
      linarith
    calc
      (a0 + a1 * |x - τ 0| + a2 * |x - τ 0| ^ 2) / δ_b ^ 6
          ≤ (3 * (1 + (1 + r₀) + (2 + 2 * r₀ ^ 2)) * (1 + |x - θ₀| ^ 2)) / δ_b ^ 6 :=
        div_le_div_of_nonneg_right hnum (pow_nonneg hδ_b.le 6)
      _ = M_entry := by dsimp [M_entry]; ring
  rw [esnSeamBranch_partialDeriv₁_eval x sgn hsgn hτ_open j k]
  fin_cases j <;> fin_cases k <;> (conv_lhs => arg 1; simp [Fin.ext_iff])
  · rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity : 0 < (1 - sgn * τ 2) ^ 2 * τ 1 ^ 2)]
    refine (div_le_div_of_nonneg_left zero_le_one (pow_pos hδ_b 6)
      (hden_ge 2 2 (by norm_num))).trans ?_
    have h := hnum_le 1 0 0 zero_le_one (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)
    dsimp [M_entry] at h; simpa only [zero_mul, one_mul, add_zero, zero_add] using h
  · rw [abs_div, abs_neg, abs_mul, abs_of_pos two_pos,
      abs_of_pos (by positivity : 0 < (1 - sgn * τ 2) ^ 2 * τ 1 ^ 3)]
    refine (div_le_div_of_nonneg_left (by positivity) (pow_pos hδ_b 6)
      (hden_ge 2 3 (by norm_num))).trans ?_
    have h := hnum_le 0 2 0 le_rfl (by norm_num) zero_le_two (by norm_num) le_rfl (by norm_num)
    dsimp [M_entry] at h; simpa only [zero_mul, one_mul, add_zero, zero_add] using h
  · rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos, hsgn_abs, mul_one,
      abs_of_pos (by positivity : 0 < (1 - sgn * τ 2) ^ 3 * τ 1 ^ 2)]
    refine (div_le_div_of_nonneg_left (by positivity) (pow_pos hδ_b 6)
      (hden_ge 3 2 (by norm_num))).trans ?_
    have h := hnum_le 0 2 0 le_rfl (by norm_num) zero_le_two (by norm_num) le_rfl (by norm_num)
    dsimp [M_entry] at h; simpa only [zero_mul, one_mul, add_zero, zero_add] using h
  · rw [abs_div, abs_neg, abs_mul, abs_of_pos two_pos,
      abs_of_pos (by positivity : 0 < (1 - sgn * τ 2) ^ 2 * τ 1 ^ 3)]
    refine (div_le_div_of_nonneg_left (by positivity) (pow_pos hδ_b 6)
      (hden_ge 2 3 (by norm_num))).trans ?_
    have h := hnum_le 0 2 0 le_rfl (by norm_num) zero_le_two (by norm_num) le_rfl (by norm_num)
    dsimp [M_entry] at h; simpa only [zero_mul, one_mul, add_zero, zero_add] using h
  · have hb1 : |(τ 1 ^ 2)⁻¹| ≤ 1 / δ_b ^ 6 := by
      rw [abs_inv, abs_of_pos (sq_pos_of_pos hσ_pos), ← one_div]
      have hd : δ_b ^ 6 ≤ (1 - sgn * τ 2) ^ 0 * τ 1 ^ 2 := hden_ge 0 2 (by norm_num)
      simp only [pow_zero, one_mul] at hd
      exact div_le_div_of_nonneg_left zero_le_one (pow_pos hδ_b 6) hd
    have hb2 : |3 * (x - τ 0) ^ 2 / ((1 - sgn * τ 2) ^ 2 * τ 1 ^ 4)| ≤
        3 * |x - τ 0| ^ 2 / δ_b ^ 6 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow,
        abs_of_pos (by positivity : 0 < (1 - sgn * τ 2) ^ 2 * τ 1 ^ 4)]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hδ_b 6) (hden_ge 2 4 (by norm_num))
    refine ((abs_sub _ _).trans (add_le_add hb1 hb2)).trans ?_
    rw [← add_div]
    have h := hnum_le 1 0 3 zero_le_one (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl
    dsimp [M_entry] at h; simpa only [zero_mul, one_mul, add_zero, zero_add] using h
  · rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos, hsgn_abs, mul_one, abs_pow,
      abs_of_pos (by positivity : 0 < (1 - sgn * τ 2) ^ 3 * τ 1 ^ 3)]
    refine (div_le_div_of_nonneg_left (by positivity) (pow_pos hδ_b 6)
      (hden_ge 3 3 (by norm_num))).trans ?_
    have h := hnum_le 0 0 2 le_rfl (by norm_num) le_rfl (by norm_num) zero_le_two (by norm_num)
    dsimp [M_entry] at h; simpa only [zero_mul, one_mul, add_zero, zero_add] using h
  · rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos, hsgn_abs, mul_one,
      abs_of_pos (by positivity : 0 < (1 - sgn * τ 2) ^ 3 * τ 1 ^ 2)]
    refine (div_le_div_of_nonneg_left (by positivity) (pow_pos hδ_b 6)
      (hden_ge 3 2 (by norm_num))).trans ?_
    have h := hnum_le 0 2 0 le_rfl (by norm_num) zero_le_two (by norm_num) le_rfl (by norm_num)
    dsimp [M_entry] at h; simpa only [zero_mul, one_mul, add_zero, zero_add] using h
  · rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos, hsgn_abs, mul_one, abs_pow,
      abs_of_pos (by positivity : 0 < (1 - sgn * τ 2) ^ 3 * τ 1 ^ 3)]
    refine (div_le_div_of_nonneg_left (by positivity) (pow_pos hδ_b 6)
      (hden_ge 3 3 (by norm_num))).trans ?_
    have h := hnum_le 0 0 2 le_rfl (by norm_num) le_rfl (by norm_num) zero_le_two (by norm_num)
    dsimp [M_entry] at h; simpa only [zero_mul, one_mul, add_zero, zero_add] using h
  · rw [hsgn_sq, mul_one, abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_pow, abs_of_pos (by positivity : 0 < (1 - sgn * τ 2) ^ 4 * τ 1 ^ 2)]
    refine (div_le_div_of_nonneg_left (by positivity) (pow_pos hδ_b 6)
      (hden_ge 4 2 (by norm_num))).trans ?_
    have h := hnum_le 0 0 3 le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl
    dsimp [M_entry] at h; simpa only [zero_mul, one_mul, add_zero, zero_add] using h

/-- Uniform piecewise-smooth Lipschitz bound for `logLikScore (esepParamDensity 2) · x` on
`closedBall (toLp 2 ![θ₀, σ₀, ε₀]) r₀` across the location seam `τ 0 = x`. -/
theorem esn_score_seam_lipschitz {θ₀ σ₀ ε₀ r₀ δ_b : ℝ}
    (hr₀ : 0 < r₀) (hδ_b : 0 < δ_b) (hδ_b_le1 : δ_b ≤ 1)
    (hK_sub : closedBall (toLp 2 ![θ₀, σ₀, ε₀]) (2 * r₀) ⊆ esepParamSpace)
    (hK_bounds : ∀ τ ∈ closedBall (toLp 2 ![θ₀, σ₀, ε₀]) (2 * r₀),
      δ_b ≤ τ 1 ∧ δ_b ≤ 1 - τ 2 ∧ δ_b ≤ 1 + τ 2)
    (x : ℝ) {τ₁ τ₂ : EuclideanSpace ℝ (Fin 3)}
    (hτ₁ : τ₁ ∈ closedBall (toLp 2 ![θ₀, σ₀, ε₀]) r₀)
    (hτ₂ : τ₂ ∈ closedBall (toLp 2 ![θ₀, σ₀, ε₀]) r₀) :
    ‖logLikScore (esepParamDensity 2) τ₁ x - logLikScore (esepParamDensity 2) τ₂ x‖ ≤
      (9 * (3 / δ_b ^ 6 * (1 + (1 + r₀) + (2 + 2 * r₀ ^ 2))) * (1 + |x - θ₀| ^ 2)) *
        ‖τ₁ - τ₂‖ := by
  let τ₀ : EuclideanSpace ℝ (Fin 3) := toLp 2 ![θ₀, σ₀, ε₀]
  let B : Set (EuclideanSpace ℝ (Fin 3)) := closedBall τ₀ r₀
  let L_x : ℝ := 9 * (3 / δ_b ^ 6 * (1 + (1 + r₀) + (2 + 2 * r₀ ^ 2))) * (1 + |x - θ₀| ^ 2)
  have hB_sub_K : B ⊆ closedBall τ₀ (2 * r₀) := closedBall_subset_closedBall (by linarith)
  have hB_sub_open : B ⊆ esepParamSpace := hB_sub_K.trans hK_sub
  have hle_eq : ∀ τ ∈ B, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) τ ≤ x →
      logLikScore (esepParamDensity 2) τ x = esnSeamBranch x 1 τ := by
    intro τ hτ hle
    obtain ⟨s0, s1, s2⟩ := esn_score_eq (hB_sub_open hτ) x
    have hx_nn : 0 ≤ x - τ 0 := sub_nonneg.mpr hle
    ext j; fin_cases j
    · change logLikScore (esepParamDensity 2) τ x 0 =
        (x - τ 0) / ((1 - 1 * τ 2) ^ 2 * τ 1 ^ 2)
      rw [s0]; rcases eq_or_lt_of_le hx_nn with h0 | hpos
      · simp [← h0]
      · rw [skewScaleFactor_of_pos hpos]; ring
    · change logLikScore (esepParamDensity 2) τ x 1 =
        -1 / τ 1 + (x - τ 0) ^ 2 / ((1 - 1 * τ 2) ^ 2 * τ 1 ^ 3)
      rw [s1]; rcases eq_or_lt_of_le hx_nn with h0 | hpos
      · simp [← h0]
      · rw [skewScaleFactor_of_pos hpos]; ring
    · change logLikScore (esepParamDensity 2) τ x 2 =
        -((x - τ 0) ^ 2 * 1 / ((1 - 1 * τ 2) ^ 3 * τ 1 ^ 2))
      rw [s2]; rcases eq_or_lt_of_le hx_nn with h0 | hpos
      · simp [← h0]
      · rw [skewScaleFactor_of_pos hpos, Real.sign_of_pos hpos]; ring
  have hge_eq : ∀ τ ∈ B, x ≤ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) τ →
      logLikScore (esepParamDensity 2) τ x = esnSeamBranch x (-1) τ := by
    intro τ hτ hge
    obtain ⟨s0, s1, s2⟩ := esn_score_eq (hB_sub_open hτ) x
    have hx_np : x - τ 0 ≤ 0 := sub_nonpos.mpr hge
    ext j; fin_cases j
    · change logLikScore (esepParamDensity 2) τ x 0 =
        (x - τ 0) / ((1 - (-1) * τ 2) ^ 2 * τ 1 ^ 2)
      rw [s0]; rcases eq_or_lt_of_le hx_np with h0 | hneg
      · simp [h0]
      · rw [skewScaleFactor_of_neg hneg]; ring
    · change logLikScore (esepParamDensity 2) τ x 1 =
        -1 / τ 1 + (x - τ 0) ^ 2 / ((1 - (-1) * τ 2) ^ 2 * τ 1 ^ 3)
      rw [s1]; rcases eq_or_lt_of_le hx_np with h0 | hneg
      · simp [h0]
      · rw [skewScaleFactor_of_neg hneg]; ring
    · change logLikScore (esepParamDensity 2) τ x 2 =
        -((x - τ 0) ^ 2 * (-1) / ((1 - (-1) * τ 2) ^ 3 * τ 1 ^ 2))
      rw [s2]; rcases eq_or_lt_of_le hx_np with h0 | hneg
      · simp [h0]
      · rw [skewScaleFactor_of_neg hneg, Real.sign_of_neg hneg]; ring
  have hbranch_lip (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
      ∀ a ∈ B, ∀ b ∈ B, ‖esnSeamBranch x sgn a - esnSeamBranch x sgn b‖ ≤ L_x * ‖a - b‖ := by
    let M_entry : ℝ := (3 / δ_b ^ 6) * (1 + (1 + r₀) + (2 + 2 * r₀ ^ 2)) * (1 + |x - θ₀| ^ 2)
    have hM_nn : 0 ≤ M_entry := by dsimp [M_entry]; positivity
    have hdiff_j (j : Fin 3) (τ : EuclideanSpace ℝ (Fin 3)) (hτ : τ ∈ B) :
        DifferentiableAt ℝ (fun τ' ↦ esnSeamBranch x sgn τ' j) τ :=
      ((esnSeamBranch_contDiffOn x hsgn j).differentiableOn one_ne_zero).differentiableAt
        (isOpen_esepParamSpace.mem_nhds (hB_sub_open hτ))
    have hfderiv_j (j : Fin 3) (τ : EuclideanSpace ℝ (Fin 3)) (hτ : τ ∈ B) :
        ‖fderiv ℝ (fun τ' ↦ esnSeamBranch x sgn τ' j) τ‖ ≤ 3 * M_entry := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hv_sum : v = ∑ k : Fin 3, v k • coordBasis k := by ext m; simp [Finset.sum_apply]
      have hval : fderiv ℝ (fun τ' ↦ esnSeamBranch x sgn τ' j) τ v =
          ∑ k : Fin 3, v k * partialDeriv₁ (fun τ' ↦ esnSeamBranch x sgn τ' j) k τ := by
        calc
          fderiv ℝ (fun τ' ↦ esnSeamBranch x sgn τ' j) τ v
              = fderiv ℝ (fun τ' ↦ esnSeamBranch x sgn τ' j) τ
                  (∑ k : Fin 3, v k • coordBasis k) := by conv_lhs => rw [hv_sum]
          _ = ∑ k : Fin 3, v k * partialDeriv₁ (fun τ' ↦ esnSeamBranch x sgn τ' j) k τ := by
                  simp [map_sum, map_smul, partialDeriv₁_apply, smul_eq_mul]
      rw [Real.norm_eq_abs, hval]
      calc
        |∑ k : Fin 3, v k * partialDeriv₁ (fun τ' ↦ esnSeamBranch x sgn τ' j) k τ|
            ≤ ∑ k : Fin 3, |v k * partialDeriv₁ (fun τ' ↦ esnSeamBranch x sgn τ' j) k τ| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin 3, |v k| * |partialDeriv₁ (fun τ' ↦ esnSeamBranch x sgn τ' j) k τ| := by
            simp only [abs_mul]
        _ ≤ ∑ _k : Fin 3, ‖v‖ * M_entry :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul (PiLp.norm_apply_le v k)
              (esnSeamBranch_entry_le hr₀ hδ_b hδ_b_le1 hsgn hK_sub hK_bounds
                (show τ ∈ closedBall (toLp 2 ![θ₀, σ₀, ε₀]) r₀ from hτ) j k)
              (abs_nonneg _) (norm_nonneg v)
        _ = 3 * M_entry * ‖v‖ := by simp [Finset.sum_const]; ring
    intro a ha b hb
    have hlip_j (j : Fin 3) : |esnSeamBranch x sgn a j - esnSeamBranch x sgn b j| ≤
        3 * M_entry * ‖a - b‖ := by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun τ hτ ↦ hdiff_j j τ hτ) (hfderiv_j j) (convex_closedBall τ₀ r₀) hb ha
    calc
      ‖esnSeamBranch x sgn a - esnSeamBranch x sgn b‖
          ≤ ∑ j : Fin 3, |(esnSeamBranch x sgn a - esnSeamBranch x sgn b) j| :=
        euclidean_norm_le_sum_abs _
      _ = ∑ j : Fin 3, |esnSeamBranch x sgn a j - esnSeamBranch x sgn b j| := rfl
      _ ≤ ∑ _j : Fin 3, 3 * M_entry * ‖a - b‖ := Finset.sum_le_sum fun j _ ↦ hlip_j j
      _ = L_x * ‖a - b‖ := by
          simp [Finset.sum_const]
          dsimp [L_x, M_entry]; ring
  exact norm_sub_le_of_piecewise_linear_split (convex_closedBall τ₀ r₀)
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x L_x
    (fun τ ↦ logLikScore (esepParamDensity 2) τ x)
    (esnSeamBranch x 1) (esnSeamBranch x (-1))
    hle_eq hge_eq (fun a ha b hb _ _ ↦ hbranch_lip 1 (Or.inl rfl) a ha b hb)
    (fun a ha b hb _ _ ↦ hbranch_lip (-1) (Or.inr rfl) a ha b hb) τ₁ hτ₁ τ₂ hτ₂

end Papers.arxiv_1707_05857
