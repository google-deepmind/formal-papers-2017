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

public import Papers.arxiv_1707_05857.AsymptoticESGTFisher
public import Papers.arxiv_1707_05857.AsymptoticESGTScore

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Piecewise-Linear Seam Lipschitz Bound for the ESt Score

This module proves `est_score_seam_lipschitz`, establishing uniform Lipschitz continuity of the
ESt log-likelihood score `logLikScore (estParamDensity ν) · x` across the location seam
`τ 0 = x` via `norm_sub_le_of_piecewise_linear_split` (`arXiv:1707.05857v1`, Section 4.2).
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators

namespace Papers.arxiv_1707_05857

private def estSeamWeight (ν x sgn : ℝ) (τ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (ν + 1) / (ν * (1 - sgn * τ 2) ^ 2 + ((x - τ 0) / τ 1) ^ 2)

private def estSeamBranch (ν x sgn : ℝ) (τ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![
    estSeamWeight ν x sgn τ * (x - τ 0) / τ 1 ^ 2,
    -1 / τ 1 + estSeamWeight ν x sgn τ * (x - τ 0) ^ 2 / τ 1 ^ 3,
    -(estSeamWeight ν x sgn τ * ((x - τ 0) ^ 2 * sgn) / (τ 1 ^ 2 * (1 - sgn * τ 2)))
  ]

/-- Uniform coordinate-wise derivative bound for the ESt piecewise score branches on
`closedBall τ₀ r₀`. -/
def estSeamEntryBound (ν σ₀ r₀ δ_b : ℝ) : ℝ :=
  let B_scale : ℝ := 2 * (σ₀ + 2 * r₀)
  let R1 : ℝ := max 1 ν
  let R2 : ℝ := max 1 (ν ^ 2)
  let W_max : ℝ := (ν + 1) / (ν * δ_b ^ 2)
  let W1 : ℝ := ((ν + 1) / (ν * δ_b)) * B_scale * R1
  let W2 : ℝ := ((ν + 1) / ν) * B_scale ^ 2 * R1
  let Wsq (m : ℕ) : ℝ := ((ν + 1) / (ν ^ 2 * δ_b ^ 4)) * B_scale ^ m * R2
  (B_scale ^ 4 + B_scale ^ 2 * W_max + 2 * B_scale ^ 2 * W1 + 3 * B_scale ^ 2 * W2 +
    4 * ν * Wsq 1 + (2 + 8 * ν) * Wsq 2 + 2 * Wsq 3 + 2 * Wsq 4) / δ_b ^ 6

/-- Unfolding lemma for `estSeamEntryBound`. -/
theorem estSeamEntryBound_def (ν σ₀ r₀ δ_b : ℝ) :
    estSeamEntryBound ν σ₀ r₀ δ_b =
      let B_scale : ℝ := 2 * (σ₀ + 2 * r₀)
      let R1 : ℝ := max 1 ν
      let R2 : ℝ := max 1 (ν ^ 2)
      let W_max : ℝ := (ν + 1) / (ν * δ_b ^ 2)
      let W1 : ℝ := ((ν + 1) / (ν * δ_b)) * B_scale * R1
      let W2 : ℝ := ((ν + 1) / ν) * B_scale ^ 2 * R1
      let Wsq (m : ℕ) : ℝ := ((ν + 1) / (ν ^ 2 * δ_b ^ 4)) * B_scale ^ m * R2
      (B_scale ^ 4 + B_scale ^ 2 * W_max + 2 * B_scale ^ 2 * W1 + 3 * B_scale ^ 2 * W2 +
        4 * ν * Wsq 1 + (2 + 8 * ν) * Wsq 2 + 2 * Wsq 3 + 2 * Wsq 4) / δ_b ^ 6 :=
  rfl

/-- Nonnegativity of `estSeamEntryBound` when `0 < ν`, `0 ≤ σ₀ + 2 * r₀`, and `0 ≤ δ_b`. -/
theorem estSeamEntryBound_nonneg {ν σ₀ r₀ δ_b : ℝ} (hν : 0 < ν) (hσ : 0 ≤ σ₀ + 2 * r₀)
    (hδ : 0 ≤ δ_b) : 0 ≤ estSeamEntryBound ν σ₀ r₀ δ_b := by
  dsimp [estSeamEntryBound]
  positivity

private lemma estSeamWeight_contDiffOn {ν : ℝ} (hν : 0 < ν) (x : ℝ)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    ContDiffOn ℝ 1 (estSeamWeight ν x sgn) estParamSpace := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff (n := (1 : WithTop ℕ∞))
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff (n := (1 : WithTop ℕ∞))
  have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff (n := (1 : WithTop ℕ∞))
  have hw_den_ne : ∀ τ ∈ estParamSpace,
      ν * (1 - sgn * τ 2) ^ 2 + ((x - τ 0) / τ 1) ^ 2 ≠ 0 := fun τ hτ ↦ by
    have hs_pos : 0 < 1 - sgn * τ 2 := by
      rcases hsgn with rfl | rfl <;> linarith [hτ.2.1, hτ.2.2]
    positivity
  exact contDiff_const.contDiffOn.div
    ((contDiff_const.contDiffOn.mul
      ((contDiff_const.sub (contDiff_const.mul hp2)).pow 2).contDiffOn).add
      (((contDiff_const.sub hp0).contDiffOn.div hp1.contDiffOn
        fun _ (hτ : _ ∈ estParamSpace) ↦ hτ.1.ne').pow 2))
    hw_den_ne

private lemma estSeamBranch_contDiffOn {ν : ℝ} (hν : 0 < ν) (x : ℝ)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    ContDiffOn ℝ 1 (estSeamBranch ν x sgn) estParamSpace := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff (n := (1 : WithTop ℕ∞))
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff (n := (1 : WithTop ℕ∞))
  have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff (n := (1 : WithTop ℕ∞))
  have hw_cd := estSeamWeight_contDiffOn hν x hsgn
  have hs_ne : ∀ τ ∈ estParamSpace, 1 - sgn * τ 2 ≠ 0 := fun τ hτ ↦ by
    rcases hsgn with rfl | rfl <;> linarith [hτ.2.1, hτ.2.2]
  have hc0 : ContDiffOn ℝ 1 (fun τ : EuclideanSpace ℝ (Fin 3) ↦
      estSeamWeight ν x sgn τ * (x - τ 0) / τ 1 ^ 2) estParamSpace :=
    (hw_cd.mul (contDiff_const.sub hp0).contDiffOn).div (hp1.pow 2).contDiffOn
      fun _ (hτ : _ ∈ estParamSpace) ↦ pow_ne_zero 2 hτ.1.ne'
  have hc1 : ContDiffOn ℝ 1 (fun τ : EuclideanSpace ℝ (Fin 3) ↦
      -1 / τ 1 + estSeamWeight ν x sgn τ * (x - τ 0) ^ 2 / τ 1 ^ 3) estParamSpace :=
    (contDiff_const.contDiffOn.div hp1.contDiffOn
      fun _ (hτ : _ ∈ estParamSpace) ↦ hτ.1.ne').add
      ((hw_cd.mul ((contDiff_const.sub hp0).pow 2).contDiffOn).div (hp1.pow 3).contDiffOn
        fun _ (hτ : _ ∈ estParamSpace) ↦ pow_ne_zero 3 hτ.1.ne')
  have hc2 : ContDiffOn ℝ 1 (fun τ : EuclideanSpace ℝ (Fin 3) ↦
      -(estSeamWeight ν x sgn τ * ((x - τ 0) ^ 2 * sgn) /
        (τ 1 ^ 2 * (1 - sgn * τ 2)))) estParamSpace :=
    ((hw_cd.mul (((contDiff_const.sub hp0).pow 2).mul contDiff_const).contDiffOn).div
      (((hp1.pow 2).mul (contDiff_const.sub (contDiff_const.mul hp2))).contDiffOn)
      fun τ hτ ↦ mul_ne_zero (pow_ne_zero 2 hτ.1.ne') (hs_ne τ hτ)).neg
  have hpi : ContDiffOn ℝ 1 (fun τ (j : Fin 3) ↦ estSeamBranch ν x sgn τ j) estParamSpace :=
    contDiffOn_pi.mpr fun j ↦ by fin_cases j <;> assumption
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp_contDiffOn hpi

private lemma estSeamWeight_partialDeriv₁ {ν : ℝ} (hν : 0 < ν) (x : ℝ)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {τ : EuclideanSpace ℝ (Fin 3)} (hτ : τ ∈ estParamSpace) (k : Fin 3) :
    partialDeriv₁ (estSeamWeight ν x sgn) k τ =
      (estSeamWeight ν x sgn τ ^ 2 / (ν + 1)) *
        (if k = 0 then 2 * (x - τ 0) / τ 1 ^ 2
         else if k = 1 then 2 * (x - τ 0) ^ 2 / τ 1 ^ 3
         else 2 * ν * sgn * (1 - sgn * τ 2)) := by
  have hs_pos : 0 < 1 - sgn * τ 2 := by
    rcases hsgn with rfl | rfl <;> linarith [hτ.2.1, hτ.2.2]
  have hσ_pos : 0 < τ 1 := hτ.1
  have hp0_fd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := τ)
  have hp1_fd := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := τ)
  have hp2_fd := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := τ)
  have hs_fd := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) τ).sub (hp2_fd.const_mul sgn)
  have hq_fd := ((hasFDerivAt_const (𝕜 := ℝ) x τ).sub hp0_fd).mul
    ((hasFDerivAt_inv hσ_pos.ne').comp τ hp1_fd)
  have hq_fd' : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ (x - z 0) / z 1) _ τ :=
    hq_fd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (isOpen_estParamSpace.mem_nhds hτ) fun _ _ ↦ div_eq_mul_inv _ _)
  have hden_fd := ((hs_fd.pow 2).const_mul ν).add (hq_fd'.pow 2)
  have hden_ne : ν * (1 - sgn * τ 2) ^ 2 + ((x - τ 0) / τ 1) ^ 2 ≠ 0 := by positivity
  have hw_fd : HasFDerivAt (estSeamWeight ν x sgn) _ τ :=
    (((hasFDerivAt_inv hden_ne).comp τ hden_fd).const_mul
      (ν + 1)).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
        (isOpen_estParamSpace.mem_nhds hτ)
        fun _ _ ↦ by simp [estSeamWeight, div_eq_mul_inv])
  rw [partialDeriv₁_apply, hw_fd.fderiv]
  have hν1 : ν + 1 ≠ 0 := by linarith
  fin_cases k <;> simp [estSeamWeight, div_eq_mul_inv] <;>
    field_simp [hν1, hσ_pos.ne', hs_pos.ne']

private structure EstSeamPointCtx (ν σ₀ r₀ δ_b x sgn : ℝ) (τ : EuclideanSpace ℝ (Fin 3)) :
    Prop where
  hν : 0 < ν
  hδ_b : 0 < δ_b
  hδ_b_le1 : δ_b ≤ 1
  hsgn : sgn = 1 ∨ sgn = -1
  hτ_open : τ ∈ estParamSpace
  hσ_ge : δ_b ≤ τ 1
  hσ_le : τ 1 ≤ σ₀ + 2 * r₀
  hs_ge : δ_b ≤ 1 - sgn * τ 2
  hs_le2 : 1 - sgn * τ 2 ≤ 2

private lemma estSeam_den_ge {ν σ₀ r₀ δ_b x sgn : ℝ} {τ : EuclideanSpace ℝ (Fin 3)}
    (ctx : EstSeamPointCtx ν σ₀ r₀ δ_b x sgn τ) (a b : ℕ) (hab : a + b ≤ 6) :
    δ_b ^ 6 ≤ (1 - sgn * τ 2) ^ a * τ 1 ^ b := by
  have hs_pos : 0 < 1 - sgn * τ 2 := lt_of_lt_of_le ctx.hδ_b ctx.hs_ge
  have h1 : δ_b ^ 6 ≤ δ_b ^ (a + b) := pow_le_pow_of_le_one ctx.hδ_b.le ctx.hδ_b_le1 hab
  rw [pow_add] at h1
  exact h1.trans (mul_le_mul (pow_le_pow_left₀ ctx.hδ_b.le ctx.hs_ge a)
    (pow_le_pow_left₀ ctx.hδ_b.le ctx.hσ_ge b) (pow_nonneg ctx.hδ_b.le b) (pow_nonneg hs_pos.le a))

private lemma estSeam_weight_eq_u {ν σ₀ r₀ δ_b x sgn : ℝ} {τ : EuclideanSpace ℝ (Fin 3)}
    (ctx : EstSeamPointCtx ν σ₀ r₀ δ_b x sgn τ) :
    let u : ℝ := |x - τ 0| / ((1 - sgn * τ 2) * τ 1)
    estSeamWeight ν x sgn τ = ((ν + 1) / (ν * (1 - sgn * τ 2) ^ 2)) / (1 + u ^ 2 / ν) := by
  have hν := ctx.hν
  have hs_pos : 0 < 1 - sgn * τ 2 := lt_of_lt_of_le ctx.hδ_b ctx.hs_ge
  have hσ_pos : 0 < τ 1 := lt_of_lt_of_le ctx.hδ_b ctx.hσ_ge
  intro u
  have hu_sq : u ^ 2 = (x - τ 0) ^ 2 / ((1 - sgn * τ 2) ^ 2 * τ 1 ^ 2) := by
    dsimp [u]; rw [div_pow, sq_abs, mul_pow]
  dsimp [estSeamWeight]; rw [hu_sq]
  field_simp [hν.ne', hs_pos.ne', hσ_pos.ne']

private lemma estSeam_abs_sub_le {ν σ₀ r₀ δ_b x sgn : ℝ} {τ : EuclideanSpace ℝ (Fin 3)}
    (ctx : EstSeamPointCtx ν σ₀ r₀ δ_b x sgn τ) :
    |x - τ 0| ≤ (2 * (σ₀ + 2 * r₀)) * (|x - τ 0| / ((1 - sgn * τ 2) * τ 1)) := by
  have hs_pos : 0 < 1 - sgn * τ 2 := lt_of_lt_of_le ctx.hδ_b ctx.hs_ge
  have hσ_pos : 0 < τ 1 := lt_of_lt_of_le ctx.hδ_b ctx.hσ_ge
  have hprod : (1 - sgn * τ 2) * τ 1 ≤ 2 * (σ₀ + 2 * r₀) := by nlinarith [ctx.hσ_le, ctx.hs_le2]
  have heq : |x - τ 0| = ((1 - sgn * τ 2) * τ 1) * (|x - τ 0| / ((1 - sgn * τ 2) * τ 1)) := by
    field_simp [hs_pos.ne', hσ_pos.ne']
  conv_lhs => rw [heq]
  exact mul_le_mul_of_nonneg_right hprod (by positivity)

private lemma estSeam_weight_le {ν σ₀ r₀ δ_b x sgn : ℝ} {τ : EuclideanSpace ℝ (Fin 3)}
    (ctx : EstSeamPointCtx ν σ₀ r₀ δ_b x sgn τ) :
    estSeamWeight ν x sgn τ ≤ (ν + 1) / (ν * δ_b ^ 2) := by
  have hν := ctx.hν
  have hδ_b := ctx.hδ_b
  dsimp [estSeamWeight]
  have hden' : ν * δ_b ^ 2 ≤ ν * (1 - sgn * τ 2) ^ 2 + ((x - τ 0) / τ 1) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_b.le ctx.hs_ge 2) hν.le,
      sq_nonneg ((x - τ 0) / τ 1)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden'

private lemma estSeam_weight_mul_abs_le {ν σ₀ r₀ δ_b x sgn : ℝ} {τ : EuclideanSpace ℝ (Fin 3)}
    (ctx : EstSeamPointCtx ν σ₀ r₀ δ_b x sgn τ) :
    estSeamWeight ν x sgn τ * |x - τ 0| ≤
      ((ν + 1) / (ν * δ_b)) * (2 * (σ₀ + 2 * r₀)) * max 1 ν := by
  have hν := ctx.hν
  have hδ_b := ctx.hδ_b
  have hs_pos : 0 < 1 - sgn * τ 2 := lt_of_lt_of_le hδ_b ctx.hs_ge
  have hσ_pos : 0 < τ 1 := lt_of_lt_of_le hδ_b ctx.hσ_ge
  let u : ℝ := |x - τ 0| / ((1 - sgn * τ 2) * τ 1)
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  rw [estSeam_weight_eq_u ctx]
  have h1 : |x - τ 0| = ((1 - sgn * τ 2) * τ 1) * u := by
    dsimp [u]; field_simp [hs_pos.ne', hσ_pos.ne']
  conv_lhs => rhs; rw [h1]
  change ((ν + 1) / (ν * (1 - sgn * τ 2) ^ 2)) / (1 + u ^ 2 / ν) *
      (((1 - sgn * τ 2) * τ 1) * u) ≤ _
  have hrew : ((ν + 1) / (ν * (1 - sgn * τ 2) ^ 2)) / (1 + u ^ 2 / ν) *
      (((1 - sgn * τ 2) * τ 1) * u) =
      ((ν + 1) / (ν * (1 - sgn * τ 2))) * τ 1 * (u / (1 + u ^ 2 / ν)) := by
    field_simp [hν.ne', hs_pos.ne']
  rw [hrew]
  have c1 : (ν + 1) / (ν * (1 - sgn * τ 2)) ≤ (ν + 1) / (ν * δ_b) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left ctx.hs_ge hν.le)
  have c2 : τ 1 ≤ 2 * (σ₀ + 2 * r₀) := by linarith [hσ_pos, ctx.hσ_le]
  have hB_nn : 0 ≤ 2 * (σ₀ + 2 * r₀) := by linarith [hσ_pos, ctx.hσ_le]
  have c3 : u / (1 + u ^ 2 / ν) ≤ max 1 ν := by
    simpa using rpow_div_one_add_sq_div_le hν hu_nn (m := 1) (k := 1) (by norm_num)
  exact mul_le_mul (mul_le_mul c1 c2 hσ_pos.le (by positivity)) c3 (by positivity)
    (mul_nonneg (by positivity) hB_nn)

private lemma estSeam_weight_mul_sq_le {ν σ₀ r₀ δ_b x sgn : ℝ} {τ : EuclideanSpace ℝ (Fin 3)}
    (ctx : EstSeamPointCtx ν σ₀ r₀ δ_b x sgn τ) :
    estSeamWeight ν x sgn τ * |x - τ 0| ^ 2 ≤
      ((ν + 1) / ν) * (2 * (σ₀ + 2 * r₀)) ^ 2 * max 1 ν := by
  have hν := ctx.hν
  have hδ_b := ctx.hδ_b
  have hs_pos : 0 < 1 - sgn * τ 2 := lt_of_lt_of_le hδ_b ctx.hs_ge
  have hσ_pos : 0 < τ 1 := lt_of_lt_of_le hδ_b ctx.hσ_ge
  let u : ℝ := |x - τ 0| / ((1 - sgn * τ 2) * τ 1)
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  rw [estSeam_weight_eq_u ctx]
  have h1 : |x - τ 0| ^ 2 = ((1 - sgn * τ 2) * τ 1) ^ 2 * u ^ 2 := by
    dsimp [u]; field_simp [hs_pos.ne', hσ_pos.ne']
  conv_lhs => rhs; rw [h1]
  change ((ν + 1) / (ν * (1 - sgn * τ 2) ^ 2)) / (1 + u ^ 2 / ν) *
      (((1 - sgn * τ 2) * τ 1) ^ 2 * u ^ 2) ≤ _
  have hrew : ((ν + 1) / (ν * (1 - sgn * τ 2) ^ 2)) / (1 + u ^ 2 / ν) *
      (((1 - sgn * τ 2) * τ 1) ^ 2 * u ^ 2) =
      ((ν + 1) / ν) * τ 1 ^ 2 * (u ^ 2 / (1 + u ^ 2 / ν)) := by
    field_simp [hν.ne', hs_pos.ne']
  rw [hrew]
  have c2 : τ 1 ^ 2 ≤ (2 * (σ₀ + 2 * r₀)) ^ 2 :=
    pow_le_pow_left₀ hσ_pos.le (by linarith [hσ_pos, ctx.hσ_le]) 2
  have c3 : u ^ 2 / (1 + u ^ 2 / ν) ≤ max 1 ν := by
    simpa using rpow_div_one_add_sq_div_le hν hu_nn (m := 2) (k := 1) (by norm_num)
  exact mul_le_mul (mul_le_mul_of_nonneg_left c2 (by positivity)) c3 (by positivity) (by positivity)

private lemma estSeam_weight_sq_mul_pow_le {ν σ₀ r₀ δ_b x sgn : ℝ} {τ : EuclideanSpace ℝ (Fin 3)}
    (ctx : EstSeamPointCtx ν σ₀ r₀ δ_b x sgn τ) {m : ℕ} (hm : m ≤ 4) :
    (estSeamWeight ν x sgn τ ^ 2 / (ν + 1)) * |x - τ 0| ^ m ≤
      ((ν + 1) / (ν ^ 2 * δ_b ^ 4)) * (2 * (σ₀ + 2 * r₀)) ^ m * max 1 (ν ^ 2) := by
  have hν := ctx.hν
  have hδ_b := ctx.hδ_b
  have hs_pos : 0 < 1 - sgn * τ 2 := lt_of_lt_of_le hδ_b ctx.hs_ge
  have hσ_pos : 0 < τ 1 := lt_of_lt_of_le hδ_b ctx.hσ_ge
  let B_scale : ℝ := 2 * (σ₀ + 2 * r₀)
  have hB_nn : 0 ≤ B_scale := by dsimp [B_scale]; linarith [hσ_pos, ctx.hσ_le]
  let u : ℝ := |x - τ 0| / ((1 - sgn * τ 2) * τ 1)
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  rw [estSeam_weight_eq_u ctx]
  have hrew : (((ν + 1) / (ν * (1 - sgn * τ 2) ^ 2)) / (1 + u ^ 2 / ν)) ^ 2 / (ν + 1) *
      |x - τ 0| ^ m =
      ((ν + 1) / (ν ^ 2 * (1 - sgn * τ 2) ^ 4)) * (|x - τ 0| ^ m / (1 + u ^ 2 / ν) ^ 2) := by
    have hν1 : ν + 1 ≠ 0 := by linarith
    field_simp [hν1, hν.ne', hs_pos.ne']
  change (((ν + 1) / (ν * (1 - sgn * τ 2) ^ 2)) / (1 + u ^ 2 / ν)) ^ 2 / (ν + 1) *
      |x - τ 0| ^ m ≤ _
  rw [hrew]
  have c1 : (ν + 1) / (ν ^ 2 * (1 - sgn * τ 2) ^ 4) ≤ (ν + 1) / (ν ^ 2 * δ_b ^ 4) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_b.le ctx.hs_ge 4) (sq_nonneg ν))
  have c2 : |x - τ 0| ^ m / (1 + u ^ 2 / ν) ^ 2 ≤ B_scale ^ m * max 1 (ν ^ 2) := by
    have hpow : |x - τ 0| ^ m ≤ B_scale ^ m * u ^ m := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (estSeam_abs_sub_le ctx) m
    calc
      |x - τ 0| ^ m / (1 + u ^ 2 / ν) ^ 2 ≤ (B_scale ^ m * u ^ m) / (1 + u ^ 2 / ν) ^ 2 :=
        div_le_div_of_nonneg_right hpow (by positivity)
      _ = B_scale ^ m * (u ^ m / (1 + u ^ 2 / ν) ^ 2) := by ring
      _ ≤ B_scale ^ m * max 1 (ν ^ 2) :=
        mul_le_mul_of_nonneg_left
          (rpow_div_one_add_sq_div_le hν hu_nn (k := 2) (by omega)) (pow_nonneg hB_nn m)
  rw [mul_assoc]
  exact mul_le_mul c1 c2 (by positivity) (by positivity)

private lemma estSeam_div_den_le {ν σ₀ r₀ δ_b num den : ℝ} (hδ_b : 0 < δ_b)
    (hden : δ_b ^ 6 ≤ den)
    (hnum : |num| ≤
      let B_scale : ℝ := 2 * (σ₀ + 2 * r₀)
      let R1 : ℝ := max 1 ν
      let R2 : ℝ := max 1 (ν ^ 2)
      let W_max : ℝ := (ν + 1) / (ν * δ_b ^ 2)
      let W1 : ℝ := ((ν + 1) / (ν * δ_b)) * B_scale * R1
      let W2 : ℝ := ((ν + 1) / ν) * B_scale ^ 2 * R1
      let Wsq (m : ℕ) : ℝ := ((ν + 1) / (ν ^ 2 * δ_b ^ 4)) * B_scale ^ m * R2
      B_scale ^ 4 + B_scale ^ 2 * W_max + 2 * B_scale ^ 2 * W1 + 3 * B_scale ^ 2 * W2 +
        4 * ν * Wsq 1 + (2 + 8 * ν) * Wsq 2 + 2 * Wsq 3 + 2 * Wsq 4) :
    |num / den| ≤ estSeamEntryBound ν σ₀ r₀ δ_b := by
  rw [abs_div, abs_of_pos (lt_of_lt_of_le (pow_pos hδ_b 6) hden)]
  calc
    |num| / den ≤ |num| / δ_b ^ 6 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hδ_b 6) hden
    _ ≤ _ := div_le_div_of_nonneg_right hnum (pow_nonneg hδ_b.le 6)
    _ = estSeamEntryBound ν σ₀ r₀ δ_b := rfl

private lemma estSeam_frac_le {ν σ₀ r₀ δ_b x sgn : ℝ} {τ : EuclideanSpace ℝ (Fin 3)}
    (ctx : EstSeamPointCtx ν σ₀ r₀ δ_b x sgn τ) {num den : ℝ} (hden : δ_b ^ 6 ≤ den)
    {a0 aw aw1 aw2 aq1 aq2 aq3 aq4 : ℝ}
    (ha0' : a0 ≤ (2 * (σ₀ + 2 * r₀)) ^ 4)
    (haw' : aw ≤ (2 * (σ₀ + 2 * r₀)) ^ 2)
    (haw1' : aw1 ≤ 2 * (2 * (σ₀ + 2 * r₀)) ^ 2)
    (haw2' : aw2 ≤ 3 * (2 * (σ₀ + 2 * r₀)) ^ 2)
    (haq1' : aq1 ≤ 4 * ν)
    (haq2' : aq2 ≤ 2 + 8 * ν)
    (haq3' : aq3 ≤ 2)
    (haq4' : aq4 ≤ 2)
    (hnum : |num| ≤ a0 + aw * estSeamWeight ν x sgn τ +
      aw1 * (estSeamWeight ν x sgn τ * |x - τ 0|) +
      aw2 * (estSeamWeight ν x sgn τ * |x - τ 0| ^ 2) +
      aq1 * ((estSeamWeight ν x sgn τ ^ 2 / (ν + 1)) * |x - τ 0| ^ 1) +
      aq2 * ((estSeamWeight ν x sgn τ ^ 2 / (ν + 1)) * |x - τ 0| ^ 2) +
      aq3 * ((estSeamWeight ν x sgn τ ^ 2 / (ν + 1)) * |x - τ 0| ^ 3) +
      aq4 * ((estSeamWeight ν x sgn τ ^ 2 / (ν + 1)) * |x - τ 0| ^ 4)) :
    |num / den| ≤ estSeamEntryBound ν σ₀ r₀ δ_b := by
  have hν := ctx.hν
  have hδ_b := ctx.hδ_b
  have hw_nn : 0 ≤ estSeamWeight ν x sgn τ := by dsimp [estSeamWeight]; positivity
  have hq_nn : 0 ≤ estSeamWeight ν x sgn τ ^ 2 / (ν + 1) := by positivity
  have tw := mul_le_mul haw' (estSeam_weight_le ctx) hw_nn (by positivity)
  have tw1 := mul_le_mul haw1' (estSeam_weight_mul_abs_le ctx)
    (mul_nonneg hw_nn (abs_nonneg _)) (by positivity)
  have tw2 := mul_le_mul haw2' (estSeam_weight_mul_sq_le ctx)
    (mul_nonneg hw_nn (sq_nonneg _)) (by positivity)
  have tq1 := mul_le_mul haq1' (estSeam_weight_sq_mul_pow_le ctx (m := 1) (by norm_num))
    (mul_nonneg hq_nn (pow_nonneg (abs_nonneg _) 1)) (by positivity)
  have tq2 := mul_le_mul haq2' (estSeam_weight_sq_mul_pow_le ctx (m := 2) (by norm_num))
    (mul_nonneg hq_nn (pow_nonneg (abs_nonneg _) 2)) (by positivity)
  have tq3 := mul_le_mul haq3' (estSeam_weight_sq_mul_pow_le ctx (m := 3) (by norm_num))
    (mul_nonneg hq_nn (pow_nonneg (abs_nonneg _) 3)) (by positivity)
  have tq4 := mul_le_mul haq4' (estSeam_weight_sq_mul_pow_le ctx (m := 4) (by norm_num))
    (mul_nonneg hq_nn (pow_nonneg (abs_nonneg _) 4)) (by positivity)
  exact estSeam_div_den_le hδ_b hden
    (hnum.trans (by linarith [ha0', tw, tw1, tw2, tq1, tq2, tq3, tq4]))

private lemma estSeam_frac_le_unit_w2 {ν σ₀ r₀ δ_b x sgn : ℝ} {τ : EuclideanSpace ℝ (Fin 3)}
    (ctx : EstSeamPointCtx ν σ₀ r₀ δ_b x sgn τ) {num den : ℝ} (hden : δ_b ^ 6 ≤ den)
    {aw2 aq2 : ℝ} (haw2' : aw2 ≤ 1) (haq2' : aq2 ≤ 8 * ν)
    (hnum : |num| ≤ aw2 * (estSeamWeight ν x sgn τ * |x - τ 0| ^ 2) +
      aq2 * ((estSeamWeight ν x sgn τ ^ 2 / (ν + 1)) * |x - τ 0| ^ 2)) :
    |num / den| ≤ estSeamEntryBound ν σ₀ r₀ δ_b := by
  have hν := ctx.hν
  have hδ_b := ctx.hδ_b
  have hs_pos : 0 < 1 - sgn * τ 2 := lt_of_lt_of_le hδ_b ctx.hs_ge
  have hσ_pos : 0 < τ 1 := lt_of_lt_of_le hδ_b ctx.hσ_ge
  let B_scale : ℝ := 2 * (σ₀ + 2 * r₀)
  let R1 : ℝ := max 1 ν
  let R2 : ℝ := max 1 (ν ^ 2)
  let W_max : ℝ := (ν + 1) / (ν * δ_b ^ 2)
  let W1 : ℝ := ((ν + 1) / (ν * δ_b)) * B_scale * R1
  let W2 : ℝ := ((ν + 1) / ν) * B_scale ^ 2 * R1
  let Wsq (m : ℕ) : ℝ := ((ν + 1) / (ν ^ 2 * δ_b ^ 4)) * B_scale ^ m * R2
  have hw_nn : 0 ≤ estSeamWeight ν x sgn τ := by dsimp [estSeamWeight]; positivity
  have hq_nn : 0 ≤ estSeamWeight ν x sgn τ ^ 2 / (ν + 1) := by positivity
  have hδ4_le1 : δ_b ^ 4 ≤ 1 := pow_le_one₀ hδ_b.le ctx.hδ_b_le1
  have hW2_le : W2 ≤ 2 * Wsq 2 := by
    dsimp [W2, Wsq, R1, R2]
    rcases le_or_gt ν 1 with hν1 | hν1
    · rw [max_eq_left hν1, max_eq_left (by nlinarith : ν ^ 2 ≤ 1), mul_one, mul_one]
      have hratio : (ν + 1) / ν ≤ 2 * ((ν + 1) / (ν ^ 2 * δ_b ^ 4)) := by
        rw [div_le_iff₀ hν, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have h1 : ν * δ_b ^ 4 ≤ 1 := by nlinarith [pow_pos hδ_b 4]
        have h2 : 0 ≤ (ν + 1) * ν := by positivity
        nlinarith
      exact (mul_le_mul_of_nonneg_right hratio (sq_nonneg B_scale)).trans_eq (mul_assoc _ _ _)
    · rw [max_eq_right hν1.le, max_eq_right (by nlinarith : 1 ≤ ν ^ 2)]
      have h1 : (ν + 1) / ν * B_scale ^ 2 * ν = (ν + 1) * B_scale ^ 2 := by field_simp [hν.ne']
      have h2 : 2 * ((ν + 1) / (ν ^ 2 * δ_b ^ 4) * B_scale ^ 2 * ν ^ 2) =
          (2 * (ν + 1) / δ_b ^ 4) * B_scale ^ 2 := by field_simp [hν.ne', (pow_pos hδ_b 4).ne']
      rw [h1, h2]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg B_scale)
      rw [le_div_iff₀ (pow_pos hδ_b 4)]; nlinarith [pow_pos hδ_b 4]
  have tw2 := mul_le_mul haw2' (estSeam_weight_mul_sq_le ctx)
    (mul_nonneg hw_nn (sq_nonneg _)) zero_le_one
  have tq2 := mul_le_mul haq2' (estSeam_weight_sq_mul_pow_le ctx (m := 2) (by norm_num))
    (mul_nonneg hq_nn (sq_nonneg _)) (by positivity)
  have hnonneg : 0 ≤ B_scale ^ 4 + B_scale ^ 2 * W_max + 2 * B_scale ^ 2 * W1 +
      3 * B_scale ^ 2 * W2 + 4 * ν * Wsq 1 + 2 * Wsq 3 + 2 * Wsq 4 := by
    have hB : 0 ≤ B_scale := by dsimp [B_scale]; linarith [hσ_pos, ctx.hσ_le]
    dsimp [W_max, W1, W2, Wsq, R1, R2]; positivity
  exact estSeam_div_den_le hδ_b hden (hnum.trans (by linarith [tw2, tq2, hW2_le, hnonneg]))

private lemma estSeamBranch_partialDeriv₁_eval {ν x sgn : ℝ} (hν : 0 < ν)
    (hsgn : sgn = 1 ∨ sgn = -1) {τ : EuclideanSpace ℝ (Fin 3)} (hτ : τ ∈ estParamSpace)
    (j k : Fin 3) :
    let w := estSeamWeight ν x sgn τ
    let dw := estSeamWeight ν x sgn τ ^ 2 / (ν + 1)
    let u := x - τ 0
    let s := 1 - sgn * τ 2
    let σ := τ 1
    (j = 0 → k = 0 → partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 0) 0 τ =
      (dw * 2 * u ^ 2 - w * σ ^ 2) / σ ^ 4) ∧
    (j = 0 → k = 1 → partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 0) 1 τ =
      (dw * 2 * u ^ 3 - 2 * w * u * σ ^ 2) / σ ^ 5) ∧
    (j = 0 → k = 2 → partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 0) 2 τ =
      (dw * 2 * ν * sgn * s * u) / σ ^ 2) ∧
    (j = 1 → k = 0 → partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 1) 0 τ =
      (dw * 2 * u ^ 3 - 2 * w * u * σ ^ 2) / σ ^ 5) ∧
    (j = 1 → k = 1 → partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 1) 1 τ =
      (σ ^ 4 + dw * 2 * u ^ 4 - 3 * w * u ^ 2 * σ ^ 2) / σ ^ 6) ∧
    (j = 1 → k = 2 → partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 1) 2 τ =
      (dw * 2 * ν * sgn * s * u ^ 2) / σ ^ 3) ∧
    (j = 2 → k = 0 → partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 2) 0 τ =
      -((dw * 2 * u ^ 3 * sgn - 2 * w * u * sgn * σ ^ 2) / (s * σ ^ 4))) ∧
    (j = 2 → k = 1 → partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 2) 1 τ =
      -((dw * 2 * u ^ 4 * sgn - 2 * w * u ^ 2 * sgn * σ ^ 2) / (s * σ ^ 5))) ∧
    (j = 2 → k = 2 → partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 2) 2 τ =
      -((dw * 2 * ν * sgn ^ 2 * u ^ 2 * s ^ 2 + w * u ^ 2 * sgn ^ 2) / (s ^ 2 * σ ^ 2))) := by
  have hs_pos : 0 < 1 - sgn * τ 2 := by
    rcases hsgn with rfl | rfl <;> linarith [hτ.2.1, hτ.2.2]
  have hσ_pos : 0 < τ 1 := hτ.1
  have hp0_fd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := τ)
  have hp1_fd := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := τ)
  have hp2_fd := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := τ)
  have hw_da : DifferentiableAt ℝ (estSeamWeight ν x sgn) τ :=
    (((estSeamWeight_contDiffOn hν x hsgn).differentiableOn one_ne_zero).differentiableAt
      (isOpen_estParamSpace.mem_nhds hτ))
  have hs_fd := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) τ).sub (hp2_fd.const_mul sgn)
  have hfin0 : ∀ (h : 0 < 3), (⟨0, h⟩ : Fin 3) = 0 := fun _ ↦ rfl
  have hfin1 : ∀ (h : 1 < 3), (⟨1, h⟩ : Fin 3) = 1 := fun _ ↦ rfl
  have hfin2 : ∀ (h : 2 < 3), (⟨2, h⟩ : Fin 3) = 2 := fun _ ↦ rfl
  have h0 : ∀ m : Fin 3,
      partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 0) m τ =
        if m = 0 then (estSeamWeight ν x sgn τ ^ 2 / (ν + 1) * 2 * (x - τ 0) ^ 2 -
            estSeamWeight ν x sgn τ * τ 1 ^ 2) / τ 1 ^ 4
        else if m = 1 then (estSeamWeight ν x sgn τ ^ 2 / (ν + 1) * 2 * (x - τ 0) ^ 3 -
            2 * estSeamWeight ν x sgn τ * (x - τ 0) * τ 1 ^ 2) / τ 1 ^ 5
        else (estSeamWeight ν x sgn τ ^ 2 / (ν + 1) * 2 * ν * sgn *
            (1 - sgn * τ 2) * (x - τ 0)) / τ 1 ^ 2 := by
    intro m
    have hnum := hw_da.hasFDerivAt.mul ((hasFDerivAt_const (x := τ) x).sub hp0_fd)
    have hinv := (hasFDerivAt_inv (pow_ne_zero 2 hσ_pos.ne')).comp τ (hp1_fd.pow 2)
    have hev : (fun z : EuclideanSpace ℝ (Fin 3) ↦ estSeamBranch ν x sgn z 0) =ᶠ[𝓝 τ]
        (fun z ↦ estSeamWeight ν x sgn z * (x - z 0)) * ((fun t ↦ t⁻¹) ∘ (fun z ↦ z 1 ^ 2)) :=
      Filter.eventuallyEq_of_mem (isOpen_estParamSpace.mem_nhds hτ)
        fun z _ ↦ by simp [estSeamBranch, div_eq_mul_inv]
    rw [partialDeriv₁_apply, ((hnum.mul hinv).congr_of_eventuallyEq hev).fderiv]
    simp only [add_apply, sub_apply, smul_apply, zero_apply, Pi.mul_apply, Pi.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      PiLp.proj_apply, coordBasis_apply, Function.comp_apply,
      nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul,
      ← partialDeriv₁_apply, estSeamWeight_partialDeriv₁ hν x hsgn hτ]
    fin_cases m <;> simp only [hfin0, hfin1, hfin2, Fin.reduceEq, ↓reduceIte] <;>
      field_simp [hσ_pos.ne'] <;> ring
  have h1 : ∀ m : Fin 3,
      partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 1) m τ =
        if m = 0 then (estSeamWeight ν x sgn τ ^ 2 / (ν + 1) * 2 * (x - τ 0) ^ 3 -
            2 * estSeamWeight ν x sgn τ * (x - τ 0) * τ 1 ^ 2) / τ 1 ^ 5
        else if m = 1 then (τ 1 ^ 4 + estSeamWeight ν x sgn τ ^ 2 / (ν + 1) * 2 * (x - τ 0) ^ 4 -
            3 * estSeamWeight ν x sgn τ * (x - τ 0) ^ 2 * τ 1 ^ 2) / τ 1 ^ 6
        else (estSeamWeight ν x sgn τ ^ 2 / (ν + 1) * 2 * ν * sgn *
            (1 - sgn * τ 2) * (x - τ 0) ^ 2) / τ 1 ^ 3 := by
    intro m
    have hinv1 := ((hasFDerivAt_inv hσ_pos.ne').comp τ hp1_fd).const_mul (-1 : ℝ)
    have hnum := hw_da.hasFDerivAt.mul (((hasFDerivAt_const (x := τ) x).sub hp0_fd).pow 2)
    have hinv13 := (hasFDerivAt_inv (pow_ne_zero 3 hσ_pos.ne')).comp τ (hp1_fd.pow 3)
    have hev : (fun z : EuclideanSpace ℝ (Fin 3) ↦ estSeamBranch ν x sgn z 1) =ᶠ[𝓝 τ]
        (fun z ↦ (-1 : ℝ) * (z 1)⁻¹ +
          (estSeamWeight ν x sgn z * (x - z 0) ^ 2) * ((z 1 ^ 3)⁻¹)) :=
      Filter.eventuallyEq_of_mem (isOpen_estParamSpace.mem_nhds hτ)
        fun z _ ↦ by simp [estSeamBranch, div_eq_mul_inv]
    rw [partialDeriv₁_apply, ((hinv1.add (hnum.mul hinv13)).congr_of_eventuallyEq hev).fderiv]
    simp only [add_apply, sub_apply, smul_apply, zero_apply, Pi.mul_apply, Pi.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      PiLp.proj_apply, coordBasis_apply, Function.comp_apply,
      nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul,
      ← partialDeriv₁_apply, estSeamWeight_partialDeriv₁ hν x hsgn hτ]
    fin_cases m <;> simp only [hfin0, hfin1, hfin2, Fin.reduceEq, ↓reduceIte] <;>
      field_simp [hσ_pos.ne'] <;> ring
  have h2 : ∀ m : Fin 3,
      partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 2) m τ =
        if m = 0 then -((estSeamWeight ν x sgn τ ^ 2 / (ν + 1) * 2 * (x - τ 0) ^ 3 * sgn -
            2 * estSeamWeight ν x sgn τ * (x - τ 0) * sgn * τ 1 ^ 2) /
            ((1 - sgn * τ 2) * τ 1 ^ 4))
        else if m = 1 then -((estSeamWeight ν x sgn τ ^ 2 / (ν + 1) * 2 * (x - τ 0) ^ 4 * sgn -
            2 * estSeamWeight ν x sgn τ * (x - τ 0) ^ 2 * sgn * τ 1 ^ 2) /
            ((1 - sgn * τ 2) * τ 1 ^ 5))
        else -((estSeamWeight ν x sgn τ ^ 2 / (ν + 1) * 2 * ν * sgn ^ 2 *
            (x - τ 0) ^ 2 * (1 - sgn * τ 2) ^ 2 +
            estSeamWeight ν x sgn τ * (x - τ 0) ^ 2 * sgn ^ 2) /
            ((1 - sgn * τ 2) ^ 2 * τ 1 ^ 2)) := by
    intro m
    have hnum := hw_da.hasFDerivAt.mul
      ((((hasFDerivAt_const (x := τ) x).sub hp0_fd).pow 2).mul_const sgn)
    have hinv := (hasFDerivAt_inv
      (mul_ne_zero (pow_ne_zero 2 hσ_pos.ne') hs_pos.ne')).comp τ ((hp1_fd.pow 2).mul hs_fd)
    have hev : (fun z : EuclideanSpace ℝ (Fin 3) ↦ estSeamBranch ν x sgn z 2) =ᶠ[𝓝 τ]
        -((fun z ↦ estSeamWeight ν x sgn z * ((x - z 0) ^ 2 * sgn)) *
          ((fun t ↦ t⁻¹) ∘ (fun z ↦ z 1 ^ 2 * (1 - sgn * z 2)))) :=
      Filter.eventuallyEq_of_mem (isOpen_estParamSpace.mem_nhds hτ)
        fun z _ ↦ by simp [estSeamBranch, div_eq_mul_inv]
    rw [partialDeriv₁_apply, ((hnum.mul hinv).neg.congr_of_eventuallyEq hev).fderiv]
    simp only [neg_apply, add_apply, sub_apply, smul_apply, zero_apply, Pi.mul_apply, Pi.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      PiLp.proj_apply, coordBasis_apply, Function.comp_apply,
      nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul,
      ← partialDeriv₁_apply, estSeamWeight_partialDeriv₁ hν x hsgn hτ]
    fin_cases m <;> simp only [hfin0, hfin1, hfin2, Fin.reduceEq, ↓reduceIte] <;>
      field_simp [hσ_pos.ne', hs_pos.ne'] <;> ring
  refine ⟨fun _ hk ↦ ?_, fun _ hk ↦ ?_, fun _ hk ↦ ?_, fun _ hk ↦ ?_, fun _ hk ↦ ?_,
    fun _ hk ↦ ?_, fun _ hk ↦ ?_, fun _ hk ↦ ?_, fun _ hk ↦ ?_⟩ <;> subst hk
  · simpa using h0 0
  · simpa using h0 1
  · simpa using h0 2
  · simpa using h1 0
  · simpa using h1 1
  · simpa using h1 2
  · simpa using h2 0
  · simpa using h2 1
  · simpa using h2 2

private lemma estSeamBranch_partialDeriv₁_0_le {ν σ₀ r₀ δ_b x sgn : ℝ}
    {τ : EuclideanSpace ℝ (Fin 3)} (ctx : EstSeamPointCtx ν σ₀ r₀ δ_b x sgn τ) (k : Fin 3) :
    |partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 0) k τ| ≤
      estSeamEntryBound ν σ₀ r₀ δ_b := by
  have hν := ctx.hν
  have hs_pos : 0 < 1 - sgn * τ 2 := lt_of_lt_of_le ctx.hδ_b ctx.hs_ge
  have hσ_pos : 0 < τ 1 := lt_of_lt_of_le ctx.hδ_b ctx.hσ_ge
  have hsgn_abs : |sgn| = 1 := by rcases ctx.hsgn with rfl | rfl <;> norm_num
  have hw_pos : 0 < estSeamWeight ν x sgn τ := by dsimp [estSeamWeight]; positivity
  have hσ_leB : τ 1 ≤ 2 * (σ₀ + 2 * r₀) := by linarith [hσ_pos, ctx.hσ_le]
  have hσ_sqB : τ 1 ^ 2 ≤ (2 * (σ₀ + 2 * r₀)) ^ 2 := pow_le_pow_left₀ hσ_pos.le hσ_leB 2
  fin_cases k
  · change |partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 0) 0 τ| ≤ _
    rw [(estSeamBranch_partialDeriv₁_eval (x := x) hν ctx.hsgn ctx.hτ_open 0 0).1 rfl rfl]
    refine estSeam_frac_le ctx (by simpa using estSeam_den_ge ctx 0 4 (by norm_num))
      (a0 := 0) (aw := τ 1 ^ 2) (aw1 := 0) (aw2 := 0) (aq1 := 0) (aq2 := 2)
      (aq3 := 0) (aq4 := 0)
      (by positivity) hσ_sqB (by positivity) (by positivity)
      (by positivity) (by linarith) zero_le_two zero_le_two ?_
    have ha := abs_sub ((estSeamWeight ν x sgn τ ^ 2 / (ν + 1)) * 2 * (x - τ 0) ^ 2)
      (estSeamWeight ν x sgn τ * τ 1 ^ 2)
    simp only [abs_mul, abs_pow,
      abs_of_pos (by positivity : 0 < estSeamWeight ν x sgn τ ^ 2 / (ν + 1)),
      abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hw_pos,
      abs_of_pos (sq_pos_of_pos hσ_pos)] at ha
    linarith
  · change |partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 0) 1 τ| ≤ _
    rw [(estSeamBranch_partialDeriv₁_eval (x := x) hν ctx.hsgn ctx.hτ_open 0 1).2.1 rfl rfl]
    refine estSeam_frac_le ctx (by simpa using estSeam_den_ge ctx 0 5 (by norm_num))
      (a0 := 0) (aw := 0) (aw1 := 2 * τ 1 ^ 2) (aw2 := 0) (aq1 := 0) (aq2 := 0)
      (aq3 := 2) (aq4 := 0)
      (by positivity) (by positivity) (by nlinarith) (by positivity)
      (by positivity) (by positivity) le_rfl zero_le_two ?_
    have ha := abs_sub ((estSeamWeight ν x sgn τ ^ 2 / (ν + 1)) * 2 * (x - τ 0) ^ 3)
      (2 * estSeamWeight ν x sgn τ * (x - τ 0) * τ 1 ^ 2)
    simp only [abs_mul, abs_pow,
      abs_of_pos (by positivity : 0 < estSeamWeight ν x sgn τ ^ 2 / (ν + 1)),
      abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hw_pos,
      abs_of_pos (sq_pos_of_pos hσ_pos)] at ha
    linarith
  · change |partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 0) 2 τ| ≤ _
    rw [(estSeamBranch_partialDeriv₁_eval (x := x) hν ctx.hsgn ctx.hτ_open 0 2).2.2.1 rfl rfl]
    refine estSeam_frac_le ctx (by simpa using estSeam_den_ge ctx 0 2 (by norm_num))
      (a0 := 0) (aw := 0) (aw1 := 0) (aw2 := 0)
      (aq1 := 2 * ν * (1 - sgn * τ 2)) (aq2 := 0) (aq3 := 0) (aq4 := 0)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (by have := ctx.hs_le2; nlinarith) (by positivity) zero_le_two zero_le_two ?_
    simp only [abs_mul, hsgn_abs,
      abs_of_pos (by positivity : 0 < estSeamWeight ν x sgn τ ^ 2 / (ν + 1)),
      abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hν, abs_of_pos hs_pos,
      pow_one, mul_one]
    linarith

private lemma estSeamBranch_partialDeriv₁_1_le {ν σ₀ r₀ δ_b x sgn : ℝ}
    {τ : EuclideanSpace ℝ (Fin 3)} (ctx : EstSeamPointCtx ν σ₀ r₀ δ_b x sgn τ) (k : Fin 3) :
    |partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 1) k τ| ≤
      estSeamEntryBound ν σ₀ r₀ δ_b := by
  have hν := ctx.hν
  have hs_pos : 0 < 1 - sgn * τ 2 := lt_of_lt_of_le ctx.hδ_b ctx.hs_ge
  have hσ_pos : 0 < τ 1 := lt_of_lt_of_le ctx.hδ_b ctx.hσ_ge
  have hsgn_abs : |sgn| = 1 := by rcases ctx.hsgn with rfl | rfl <;> norm_num
  have hw_pos : 0 < estSeamWeight ν x sgn τ := by dsimp [estSeamWeight]; positivity
  have hσ_leB : τ 1 ≤ 2 * (σ₀ + 2 * r₀) := by linarith [hσ_pos, ctx.hσ_le]
  have hσ_4B : τ 1 ^ 4 ≤ (2 * (σ₀ + 2 * r₀)) ^ 4 := pow_le_pow_left₀ hσ_pos.le hσ_leB 4
  fin_cases k
  · change |partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 1) 0 τ| ≤ _
    rw [(estSeamBranch_partialDeriv₁_eval (x := x) hν ctx.hsgn ctx.hτ_open 1 0).2.2.2.1 rfl rfl]
    refine estSeam_frac_le ctx (by simpa using estSeam_den_ge ctx 0 5 (by norm_num))
      (a0 := 0) (aw := 0) (aw1 := 2 * τ 1 ^ 2) (aw2 := 0) (aq1 := 0) (aq2 := 0)
      (aq3 := 2) (aq4 := 0)
      (by positivity) (by positivity) (by nlinarith) (by positivity)
      (by positivity) (by positivity) le_rfl zero_le_two ?_
    have ha := abs_sub ((estSeamWeight ν x sgn τ ^ 2 / (ν + 1)) * 2 * (x - τ 0) ^ 3)
      (2 * estSeamWeight ν x sgn τ * (x - τ 0) * τ 1 ^ 2)
    simp only [abs_mul, abs_pow,
      abs_of_pos (by positivity : 0 < estSeamWeight ν x sgn τ ^ 2 / (ν + 1)),
      abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hw_pos,
      abs_of_pos (sq_pos_of_pos hσ_pos)] at ha
    linarith
  · change |partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 1) 1 τ| ≤ _
    rw [(estSeamBranch_partialDeriv₁_eval (x := x) hν ctx.hsgn ctx.hτ_open 1 1).2.2.2.2.1 rfl rfl]
    refine estSeam_frac_le ctx (by simpa using estSeam_den_ge ctx 0 6 (by norm_num))
      (a0 := τ 1 ^ 4) (aw := 0) (aw1 := 0) (aw2 := 3 * τ 1 ^ 2)
      (aq1 := 0) (aq2 := 0) (aq3 := 0) (aq4 := 2)
      hσ_4B (by positivity) (by positivity) (by nlinarith)
      (by positivity) (by positivity) zero_le_two le_rfl ?_
    have ha1 := abs_sub (τ 1 ^ 4 + (estSeamWeight ν x sgn τ ^ 2 / (ν + 1)) * 2 * (x - τ 0) ^ 4)
      (3 * estSeamWeight ν x sgn τ * (x - τ 0) ^ 2 * τ 1 ^ 2)
    have ha2 := abs_add_le (τ 1 ^ 4)
      ((estSeamWeight ν x sgn τ ^ 2 / (ν + 1)) * 2 * (x - τ 0) ^ 4)
    simp only [abs_mul, abs_pow, abs_of_pos (pow_pos hσ_pos 4),
      abs_of_pos (by positivity : 0 < estSeamWeight ν x sgn τ ^ 2 / (ν + 1)),
      abs_of_pos (two_pos : (0 : ℝ) < 2)] at ha2
    simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos hw_pos, abs_of_pos (sq_pos_of_pos hσ_pos)] at ha1
    linarith
  · change |partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 1) 2 τ| ≤ _
    rw [(estSeamBranch_partialDeriv₁_eval (x := x) hν ctx.hsgn ctx.hτ_open 1 2).2.2.2.2.2.1
      rfl rfl]
    refine estSeam_frac_le ctx (by simpa using estSeam_den_ge ctx 0 3 (by norm_num))
      (a0 := 0) (aw := 0) (aw1 := 0) (aw2 := 0)
      (aq1 := 0) (aq2 := 2 * ν * (1 - sgn * τ 2)) (aq3 := 0) (aq4 := 0)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by have := ctx.hs_le2; nlinarith) zero_le_two zero_le_two ?_
    simp only [abs_mul, abs_pow, hsgn_abs,
      abs_of_pos (by positivity : 0 < estSeamWeight ν x sgn τ ^ 2 / (ν + 1)),
      abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hν, abs_of_pos hs_pos]
    linarith

private lemma estSeamBranch_partialDeriv₁_2_le {ν σ₀ r₀ δ_b x sgn : ℝ}
    {τ : EuclideanSpace ℝ (Fin 3)} (ctx : EstSeamPointCtx ν σ₀ r₀ δ_b x sgn τ) (k : Fin 3) :
    |partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 2) k τ| ≤
      estSeamEntryBound ν σ₀ r₀ δ_b := by
  have hν := ctx.hν
  have hs_pos : 0 < 1 - sgn * τ 2 := lt_of_lt_of_le ctx.hδ_b ctx.hs_ge
  have hσ_pos : 0 < τ 1 := lt_of_lt_of_le ctx.hδ_b ctx.hσ_ge
  have hsgn_abs : |sgn| = 1 := by rcases ctx.hsgn with rfl | rfl <;> norm_num
  have hsgn_sq : sgn ^ 2 = 1 := by rcases ctx.hsgn with rfl | rfl <;> norm_num
  have hw_pos : 0 < estSeamWeight ν x sgn τ := by dsimp [estSeamWeight]; positivity
  have hσ_leB : τ 1 ≤ 2 * (σ₀ + 2 * r₀) := by linarith [hσ_pos, ctx.hσ_le]
  have hσ_sqB : τ 1 ^ 2 ≤ (2 * (σ₀ + 2 * r₀)) ^ 2 := pow_le_pow_left₀ hσ_pos.le hσ_leB 2
  fin_cases k
  · change |partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 2) 0 τ| ≤ _
    rw [(estSeamBranch_partialDeriv₁_eval (x := x) hν ctx.hsgn ctx.hτ_open 2 0).2.2.2.2.2.2.1
      rfl rfl, abs_neg]
    refine estSeam_frac_le ctx (by simpa using estSeam_den_ge ctx 1 4 (by norm_num))
      (a0 := 0) (aw := 0) (aw1 := 2 * τ 1 ^ 2) (aw2 := 0) (aq1 := 0) (aq2 := 0)
      (aq3 := 2) (aq4 := 0)
      (by positivity) (by positivity) (by nlinarith) (by positivity)
      (by positivity) (by positivity) le_rfl zero_le_two ?_
    have ha := abs_sub ((estSeamWeight ν x sgn τ ^ 2 / (ν + 1)) * 2 * (x - τ 0) ^ 3 * sgn)
      (2 * estSeamWeight ν x sgn τ * (x - τ 0) * sgn * τ 1 ^ 2)
    simp only [abs_mul, abs_pow, hsgn_abs,
      abs_of_pos (by positivity : 0 < estSeamWeight ν x sgn τ ^ 2 / (ν + 1)),
      abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hw_pos,
      abs_of_pos (sq_pos_of_pos hσ_pos)] at ha
    linarith
  · change |partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 2) 1 τ| ≤ _
    rw [(estSeamBranch_partialDeriv₁_eval (x := x) hν ctx.hsgn ctx.hτ_open 2 1).2.2.2.2.2.2.2.1
      rfl rfl, abs_neg]
    refine estSeam_frac_le ctx (by simpa using estSeam_den_ge ctx 1 5 (by norm_num))
      (a0 := 0) (aw := 0) (aw1 := 0) (aw2 := 2 * τ 1 ^ 2) (aq1 := 0) (aq2 := 0)
      (aq3 := 0) (aq4 := 2)
      (by positivity) (by positivity) (by positivity) (by nlinarith)
      (by positivity) (by positivity) zero_le_two le_rfl ?_
    have ha := abs_sub ((estSeamWeight ν x sgn τ ^ 2 / (ν + 1)) * 2 * (x - τ 0) ^ 4 * sgn)
      (2 * estSeamWeight ν x sgn τ * (x - τ 0) ^ 2 * sgn * τ 1 ^ 2)
    simp only [abs_mul, abs_pow, hsgn_abs,
      abs_of_pos (by positivity : 0 < estSeamWeight ν x sgn τ ^ 2 / (ν + 1)),
      abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hw_pos,
      abs_of_pos (sq_pos_of_pos hσ_pos)] at ha
    linarith
  · change |partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z 2) 2 τ| ≤ _
    rw [(estSeamBranch_partialDeriv₁_eval (x := x) hν ctx.hsgn ctx.hτ_open 2 2).2.2.2.2.2.2.2.2
      rfl rfl, abs_neg]
    rw [hsgn_sq]
    have hs_sq_le : (1 - sgn * τ 2) ^ 2 ≤ 4 := by have := ctx.hs_le2; nlinarith
    refine estSeam_frac_le_unit_w2 ctx (by simpa using estSeam_den_ge ctx 2 2 (by norm_num))
      (aw2 := 1) (aq2 := 2 * ν * (1 - sgn * τ 2) ^ 2) le_rfl (by nlinarith) ?_
    have ha := abs_add_le
      ((estSeamWeight ν x sgn τ ^ 2 / (ν + 1)) * 2 * ν * 1 * (x - τ 0) ^ 2 * (1 - sgn * τ 2) ^ 2)
      (estSeamWeight ν x sgn τ * (x - τ 0) ^ 2 * 1)
    simp only [abs_mul, abs_one, abs_pow,
      abs_of_pos (by positivity : 0 < estSeamWeight ν x sgn τ ^ 2 / (ν + 1)),
      abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hν, abs_of_pos (sq_pos_of_pos hs_pos),
      abs_of_pos hw_pos] at ha
    linarith

private lemma estSeamBranch_fderiv_norm_le {ν σ₀ r₀ δ_b x sgn : ℝ}
    {τ : EuclideanSpace ℝ (Fin 3)} (ctx : EstSeamPointCtx ν σ₀ r₀ δ_b x sgn τ) :
    ‖fderiv ℝ (estSeamBranch ν x sgn) τ‖ ≤ 9 * estSeamEntryBound ν σ₀ r₀ δ_b := by
  have hν := ctx.hν
  have hδ_b := ctx.hδ_b
  have hσ_pos : 0 < τ 1 := lt_of_lt_of_le hδ_b ctx.hσ_ge
  have hσ₀ : 0 < σ₀ + 2 * r₀ := by linarith [hσ_pos, ctx.hσ_le]
  have hdiff_g : DifferentiableAt ℝ (estSeamBranch ν x sgn) τ :=
    (((estSeamBranch_contDiffOn hν x ctx.hsgn).differentiableOn one_ne_zero).differentiableAt
      (isOpen_estParamSpace.mem_nhds ctx.hτ_open))
  have hentry (j k : Fin 3) :
      |partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z j) k τ| ≤
        estSeamEntryBound ν σ₀ r₀ δ_b := by
    fin_cases j
    · exact estSeamBranch_partialDeriv₁_0_le ctx k
    · exact estSeamBranch_partialDeriv₁_1_le ctx k
    · exact estSeamBranch_partialDeriv₁_2_le ctx k
  refine ContinuousLinearMap.opNorm_le_bound _
    (by dsimp [estSeamEntryBound]; positivity) fun v ↦ ?_
  have hrow (j : Fin 3) :
      |fderiv ℝ (estSeamBranch ν x sgn) τ v j| ≤ 3 * estSeamEntryBound ν σ₀ r₀ δ_b * ‖v‖ := by
    have hv_eq : v = ∑ k : Fin 3, v k • coordBasis k := by
      ext m; simp [coordBasis_apply, Finset.sum_ite_eq]
    have hval : fderiv ℝ (estSeamBranch ν x sgn) τ v j =
        ∑ k : Fin 3, v k * partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z j) k τ := by
      conv_lhs => rw [hv_eq]
      change (EuclideanSpace.proj (𝕜 := ℝ) j)
        ((fderiv ℝ (estSeamBranch ν x sgn) τ) (∑ k : Fin 3, v k • coordBasis k)) = _
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PiLp.proj_apply, map_smul, PiLp.smul_apply, smul_eq_mul]
      have hcomp : partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z j) k τ =
          fderiv ℝ (estSeamBranch ν x sgn) τ (coordBasis k) j := by
        have hproj := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := estSeamBranch ν x sgn τ)
        have hfd := (hproj.comp τ hdiff_g.hasFDerivAt).fderiv
        rw [partialDeriv₁_apply]
        change (fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) j) ∘ estSeamBranch ν x sgn) τ)
          (coordBasis k) = _
        rw [hfd]
        rfl
      rw [hcomp]
    rw [hval]
    calc
      |∑ k : Fin 3, v k * partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z j) k τ|
          ≤ ∑ k : Fin 3, |v k * partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z j) k τ| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin 3, |v k| * |partialDeriv₁ (fun z ↦ estSeamBranch ν x sgn z j) k τ| := by
          simp only [abs_mul]
      _ ≤ ∑ _k : Fin 3, ‖v‖ * estSeamEntryBound ν σ₀ r₀ δ_b :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul (PiLp.norm_apply_le v k) (hentry j k)
            (abs_nonneg _) (norm_nonneg v)
      _ = 3 * estSeamEntryBound ν σ₀ r₀ δ_b * ‖v‖ := by simp [Finset.sum_const]; ring
  have hdecomp : fderiv ℝ (estSeamBranch ν x sgn) τ v =
      ∑ j : Fin 3, (fderiv ℝ (estSeamBranch ν x sgn) τ v) j • coordBasis j := by
    ext m; simp [coordBasis_apply, Finset.sum_ite_eq]
  calc
    ‖fderiv ℝ (estSeamBranch ν x sgn) τ v‖
        = ‖∑ j : Fin 3, (fderiv ℝ (estSeamBranch ν x sgn) τ v) j • coordBasis j‖ := by
          rw [← hdecomp]
    _ ≤ ∑ j : Fin 3, ‖(fderiv ℝ (estSeamBranch ν x sgn) τ v) j • coordBasis j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 3, |fderiv ℝ (estSeamBranch ν x sgn) τ v j| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, coordBasis_def, PiLp.norm_single,
            norm_one, mul_one]
    _ ≤ ∑ _j : Fin 3, 3 * estSeamEntryBound ν σ₀ r₀ δ_b * ‖v‖ :=
          Finset.sum_le_sum fun j _ ↦ hrow j
    _ = 9 * estSeamEntryBound ν σ₀ r₀ δ_b * ‖v‖ := by simp [Finset.sum_const]; ring

/-- Uniform piecewise-smooth Lipschitz bound for `logLikScore (estParamDensity ν) · x` on
`closedBall τ₀ r₀` across the location seam `τ 0 = x`. -/
theorem est_score_seam_lipschitz {ν σ₀ r₀ δ_b : ℝ} (hν : 0 < ν) (hr₀ : 0 < r₀)
    (hδ_b : 0 < δ_b) (hδ_b_le1 : δ_b ≤ 1)
    {τ₀ : EuclideanSpace ℝ (Fin 3)}
    (hK_sub : closedBall τ₀ (2 * r₀) ⊆ estParamSpace)
    (hK_bounds : ∀ τ ∈ closedBall τ₀ (2 * r₀),
      δ_b ≤ τ 1 ∧ τ 1 ≤ σ₀ + 2 * r₀ ∧ δ_b ≤ 1 - τ 2 ∧ δ_b ≤ 1 + τ 2)
    (x : ℝ) {τ₁ τ₂ : EuclideanSpace ℝ (Fin 3)}
    (hτ₁ : τ₁ ∈ closedBall τ₀ r₀) (hτ₂ : τ₂ ∈ closedBall τ₀ r₀) :
    ‖logLikScore (estParamDensity ν) τ₁ x - logLikScore (estParamDensity ν) τ₂ x‖ ≤
      (9 * estSeamEntryBound ν σ₀ r₀ δ_b) * ‖τ₁ - τ₂‖ := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) := closedBall τ₀ (2 * r₀)
  let B : Set (EuclideanSpace ℝ (Fin 3)) := closedBall τ₀ r₀
  have hB_sub_K : B ⊆ K := closedBall_subset_closedBall (by linarith)
  have hB_sub_open : B ⊆ estParamSpace := hB_sub_K.trans hK_sub
  have hle_eq : ∀ τ ∈ B, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) τ ≤ x →
      logLikScore (estParamDensity ν) τ x = estSeamBranch ν x 1 τ := by
    intro τ hτ hle
    obtain ⟨s0, s1, s2⟩ := logLikScore_estParamDensity hν (hB_sub_open hτ) x
    have hx_nn : 0 ≤ x - τ 0 := sub_nonneg.mpr hle
    rcases eq_or_lt_of_le hx_nn with h0 | hpos
    · ext j; fin_cases j
      · change logLikScore (estParamDensity ν) τ x 0 =
          estSeamWeight ν x 1 τ * (x - τ 0) / τ 1 ^ 2
        rw [s0, ← h0]; simp
      · change logLikScore (estParamDensity ν) τ x 1 =
          -1 / τ 1 + estSeamWeight ν x 1 τ * (x - τ 0) ^ 2 / τ 1 ^ 3
        rw [s1, ← h0]; simp
      · change logLikScore (estParamDensity ν) τ x 2 =
          -(estSeamWeight ν x 1 τ * ((x - τ 0) ^ 2 * 1) / (τ 1 ^ 2 * (1 - 1 * τ 2)))
        rw [s2, ← h0]; simp
    · have hw_eq : estWeight ν (τ 0) (τ 1) (τ 2) x = estSeamWeight ν x 1 τ := by
        rw [estWeight_def]; dsimp [estSeamWeight]
        rw [skewScaleFactor_of_pos hpos]; ring
      ext j; fin_cases j
      · change logLikScore (estParamDensity ν) τ x 0 =
          estSeamWeight ν x 1 τ * (x - τ 0) / τ 1 ^ 2
        rw [s0, hw_eq]
      · change logLikScore (estParamDensity ν) τ x 1 =
          -1 / τ 1 + estSeamWeight ν x 1 τ * (x - τ 0) ^ 2 / τ 1 ^ 3
        rw [s1, hw_eq]
      · change logLikScore (estParamDensity ν) τ x 2 =
          -(estSeamWeight ν x 1 τ * ((x - τ 0) ^ 2 * 1) / (τ 1 ^ 2 * (1 - 1 * τ 2)))
        rw [s2, hw_eq, skewScaleFactor_of_pos hpos, Real.sign_of_pos hpos]; ring
  have hge_eq : ∀ τ ∈ B, x ≤ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) τ →
      logLikScore (estParamDensity ν) τ x = estSeamBranch ν x (-1) τ := by
    intro τ hτ hge
    obtain ⟨s0, s1, s2⟩ := logLikScore_estParamDensity hν (hB_sub_open hτ) x
    have hx_np : x - τ 0 ≤ 0 := sub_nonpos.mpr hge
    rcases eq_or_lt_of_le hx_np with h0 | hneg
    · ext j; fin_cases j
      · change logLikScore (estParamDensity ν) τ x 0 =
          estSeamWeight ν x (-1) τ * (x - τ 0) / τ 1 ^ 2
        rw [s0, h0]; simp
      · change logLikScore (estParamDensity ν) τ x 1 =
          -1 / τ 1 + estSeamWeight ν x (-1) τ * (x - τ 0) ^ 2 / τ 1 ^ 3
        rw [s1, h0]; simp
      · change logLikScore (estParamDensity ν) τ x 2 =
          -(estSeamWeight ν x (-1) τ * ((x - τ 0) ^ 2 * (-1)) / (τ 1 ^ 2 * (1 - (-1) * τ 2)))
        rw [s2, h0]; simp
    · have hw_eq : estWeight ν (τ 0) (τ 1) (τ 2) x = estSeamWeight ν x (-1) τ := by
        rw [estWeight_def]; dsimp [estSeamWeight]
        rw [skewScaleFactor_of_neg hneg]; ring
      ext j; fin_cases j
      · change logLikScore (estParamDensity ν) τ x 0 =
          estSeamWeight ν x (-1) τ * (x - τ 0) / τ 1 ^ 2
        rw [s0, hw_eq]
      · change logLikScore (estParamDensity ν) τ x 1 =
          -1 / τ 1 + estSeamWeight ν x (-1) τ * (x - τ 0) ^ 2 / τ 1 ^ 3
        rw [s1, hw_eq]
      · change logLikScore (estParamDensity ν) τ x 2 =
          -(estSeamWeight ν x (-1) τ * ((x - τ 0) ^ 2 * (-1)) / (τ 1 ^ 2 * (1 - (-1) * τ 2)))
        rw [s2, hw_eq, skewScaleFactor_of_neg hneg, Real.sign_of_neg hneg]; ring
  have hbranch_lip (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
      ∀ a ∈ B, ∀ b ∈ B, ‖estSeamBranch ν x sgn a - estSeamBranch ν x sgn b‖ ≤
        (9 * estSeamEntryBound ν σ₀ r₀ δ_b) * ‖a - b‖ := by
    have hcd_g := estSeamBranch_contDiffOn hν x hsgn
    have hfderiv_bound : ∀ τ ∈ B,
        ‖fderiv ℝ (estSeamBranch ν x sgn) τ‖ ≤ 9 * estSeamEntryBound ν σ₀ r₀ δ_b := by
      intro τ hτ
      have hτK : τ ∈ K := hB_sub_K hτ
      have hkb := hK_bounds τ hτK
      have hs_ge : δ_b ≤ 1 - sgn * τ 2 := by
        rcases hsgn with rfl | rfl <;> linarith [hkb.2.2.1, hkb.2.2.2]
      have hs_le2 : 1 - sgn * τ 2 ≤ 2 := by
        rcases hsgn with rfl | rfl <;> linarith [(hK_sub hτK).2.1, (hK_sub hτK).2.2]
      exact estSeamBranch_fderiv_norm_le
        ⟨hν, hδ_b, hδ_b_le1, hsgn, hB_sub_open hτ, hkb.1, hkb.2.1, hs_ge, hs_le2⟩
    intro a ha b hb
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun τ hτ ↦ ((hcd_g.differentiableOn one_ne_zero).differentiableAt
        (isOpen_estParamSpace.mem_nhds (hB_sub_open hτ))))
      hfderiv_bound (convex_closedBall τ₀ r₀) hb ha
  exact norm_sub_le_of_piecewise_linear_split (convex_closedBall τ₀ r₀)
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x (9 * estSeamEntryBound ν σ₀ r₀ δ_b)
    (fun τ ↦ logLikScore (estParamDensity ν) τ x)
    (estSeamBranch ν x 1) (estSeamBranch ν x (-1))
    hle_eq hge_eq (fun a ha b hb _ _ ↦ hbranch_lip 1 (Or.inl rfl) a ha b hb)
    (fun a ha b hb _ _ ↦ hbranch_lip (-1) (Or.inr rfl) a ha b hb) τ₁ hτ₁ τ₂ hτ₂

end Papers.arxiv_1707_05857

