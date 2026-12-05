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

public import Papers.arxiv_1707_07744.FrequencyMonotonicity
public import Papers.arxiv_1707_07744.ParabolicHardy

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Quantitative Unique Continuation on Bounded Convex Domains (Lemma 4, Theorem 1, Remark 2)

Formalizes Subsection 2.3 of Can Zhang's *Quantitative unique continuation for the heat equation
with Coulomb potentials* (`arXiv:1707.07744v1`) on `EuclideanSpace ℝ (Fin n)` (`3 ≤ n`) under
standard Lean axioms:

* **Explicit constants** (`convexConstantK`, `convexConstantC`, `convexConstantN`): explicit
  `k`-dependent and `(n, R_Ω, k, T)`-dependent constants from the `C₁` definition following
  Eq. (2.15) (`main.tex:514`) and Theorem 1.
* **Lemma 4 (`peiweightestimate`, `exists_peiweightestimate`)**: Gaussian ball-complement weighted
  estimate `Eq. (2.15)` via Gronwall comparison on the `C¹((0, T]; W_0^{1,2}(Ω))` trajectory,
  parabolic Hardy inequalities (`Lemma 2` and `Lemma 3`), and the `t → 0⁺` energy limit.
* **Theorem 1 (`g_t_explicit`, `g_t`, `g_t_global`)**: global Hölder-type quantitative unique
  continuation estimate `Eq. (1.3)` with exponent `α(r) = coulombAlpha n R_Ω k r` and constant
  `N = N(k, n) ≥ 1`.
* **Remark 2 consequences**: interior-ball unique continuation
  (`eq_zero_of_isCoulombHeatSolutionOn_integral_ball_eq_zero`,
  `eq_zero_of_isCoulombHeatSolutionOn_ae_zero_ball`), positivity on every interior ball when
  `u 0 ≠ 0` (`setIntegral_ball_pos_of_initial_ne_zero`), and strong unique continuation under
  super-exponential Gaussian decay (`eq_zero_of_isCoulombHeatSolutionOn_superexp_decay`).
-/

public section

noncomputable section

namespace Papers.arxiv_1707_07744

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Explicit Constants and Elementary Domain / `L²` Helpers -/

section ConstantsAndHelpers

/-- Explicit positive `k`-only constant `C(k)` in the `C₁` formula following
`Eq. (2.15)` (`main.tex:514`) of Lemma 4. -/
def convexConstantK (k : ℝ) : ℝ :=
  4 * k ^ 2 + MeasureTheory.improvedHardyConst (2 * |k|) 1 + 1

/-- Definitional unfolding of `convexConstantK`. -/
theorem convexConstantK_def :
    convexConstantK = fun k : ℝ ↦
      4 * k ^ 2 + MeasureTheory.improvedHardyConst (2 * |k|) 1 + 1 := by
  funext k; rw [convexConstantK]

/-- Pointwise evaluation of `convexConstantK`. -/
@[simp]
theorem convexConstantK_apply (k : ℝ) :
    convexConstantK k = 4 * k ^ 2 + MeasureTheory.improvedHardyConst (2 * |k|) 1 + 1 := by
  rw [convexConstantK]

/-- Strict positivity of `convexConstantK`. -/
theorem convexConstantK_pos (k : ℝ) : 0 < convexConstantK k := by
  rw [convexConstantK_apply]
  have hi := MeasureTheory.improvedHardyConst_pos (m := 2 * |k|) (γ := 1)
    (by positivity) ⟨zero_lt_one, one_lt_two⟩
  positivity

/-- Explicit constant `C₁ = R_Ω² / (2T) + C(k) + (n/4)(1 + k²/μ*) + n` following
`Eq. (2.15)` (`main.tex:514`). -/
def convexConstantC (n : ℕ) (RΩ k T : ℝ) : ℝ :=
  RΩ ^ 2 / (2 * T) + convexConstantK k + (n : ℝ) / 4 * (1 + k ^ 2 / hardyMuStar n) + n

/-- Definitional unfolding of `convexConstantC`. -/
theorem convexConstantC_def :
    convexConstantC = fun (n : ℕ) RΩ k T ↦
      RΩ ^ 2 / (2 * T) + convexConstantK k + (n : ℝ) / 4 * (1 + k ^ 2 / hardyMuStar n) + n := by
  funext n RΩ k T; rw [convexConstantC]

/-- Pointwise evaluation of `convexConstantC`. -/
theorem convexConstantC_apply (n : ℕ) (RΩ k T : ℝ) :
    convexConstantC n RΩ k T =
      RΩ ^ 2 / (2 * T) + convexConstantK k + (n : ℝ) / 4 * (1 + k ^ 2 / hardyMuStar n) + n := by
  rw [convexConstantC]

/-- Explicit constant `N = N(k, n) ≥ 1` in Theorem 1 (`Eq. (1.3)`). -/
def convexConstantN (n : ℕ) (k : ℝ) : ℝ :=
  Real.exp (convexConstantK k + (n : ℝ) / 4 * (1 + k ^ 2 / hardyMuStar n) + n)

/-- Definitional unfolding of `convexConstantN`. -/
theorem convexConstantN_def :
    convexConstantN = fun (n : ℕ) k ↦
      Real.exp (convexConstantK k + (n : ℝ) / 4 * (1 + k ^ 2 / hardyMuStar n) + n) := by
  funext n k; rw [convexConstantN]

/-- Pointwise evaluation of `convexConstantN`. -/
theorem convexConstantN_apply (n : ℕ) (k : ℝ) :
    convexConstantN n k =
      Real.exp (convexConstantK k + (n : ℝ) / 4 * (1 + k ^ 2 / hardyMuStar n) + n) := by
  rw [convexConstantN]

/-- Lower bound `1 ≤ convexConstantN n k` for `3 ≤ n`. -/
theorem one_le_convexConstantN {n : ℕ} (hn : 3 ≤ n) (k : ℝ) : 1 ≤ convexConstantN n k := by
  rw [convexConstantN_apply]
  have hk := convexConstantK_pos k
  have hμ := hardyMuStar_pos hn
  exact Real.one_le_exp (by positivity)

/-- For `3 ≤ n`, `1 / hardyMuStar n ≤ 4`. -/
theorem inv_hardyMuStar_le_four {n : ℕ} (hn : 3 ≤ n) : 1 / hardyMuStar n ≤ 4 := by
  rw [hardyMuStar_apply]
  have hn' : (1 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsq : 0 < ((n : ℝ) - 2) ^ 2 := by positivity
  rw [one_div_div, div_le_iff₀ hsq]
  nlinarith

private lemma sq_div_hardyMuStar_le {n : ℕ} (hn : 3 ≤ n) (k : ℝ) :
    k ^ 2 / hardyMuStar n ≤ 4 * k ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_left (inv_hardyMuStar_le_four hn) (sq_nonneg k)
  calc k ^ 2 / hardyMuStar n = k ^ 2 * (1 / hardyMuStar n) := by ring
    _ ≤ k ^ 2 * 4 := h1
    _ = 4 * k ^ 2 := by ring

private lemma norm_sq_eq_setIntegral_sq {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ‖g‖ ^ 2 = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (g x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [sq]

private lemma integrable_sq_on_domain {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    Integrable (fun x ↦ (g x) ^ 2) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  exact h.congr (.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])

private lemma integrable_sq_mul_exp_domain {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (c : ℝ) (hc : 0 ≤ c)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    Integrable (fun x ↦ (g x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * c)))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  refine (integrable_sq_on_domain Ω g).mono'
    (((Lp.aestronglyMeasurable g).pow 2).mul
      (Real.continuous_exp.comp (((continuous_id.sub continuous_const).norm.pow 2).neg.div_const
        (4 * c))).aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

private lemma setIntegral_sq_eq_zero_of_eq_zero {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : s ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} (hg : g = 0) :
    ∫ x in s, (g x) ^ 2 = 0 := by
  have hnn : 0 ≤ ∫ x in s, (g x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hle : ∫ x in s, (g x) ^ 2 ≤ ∫ x in (Ω : Set _), (g x) ^ 2 :=
    setIntegral_mono_set (integrable_sq_on_domain Ω g) (.of_forall fun _ ↦ sq_nonneg _)
      hs.eventuallySubset
  have hdom : ∫ x in (Ω : Set _), (g x) ^ 2 = 0 := by
    rw [← norm_sq_eq_setIntegral_sq Ω g, hg, norm_zero, zero_pow two_ne_zero]
  rw [hdom] at hle
  exact le_antisymm hle hnn

private lemma setIntegral_sq_mul_exp_eq_zero_of_eq_zero {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : s ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam)
    {g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} (hg : g = 0) :
    ∫ x in s, (g x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) = 0 := by
  have hnn : 0 ≤ ∫ x in s, (g x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hle : ∫ x in s, (g x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) ≤
      ∫ x in (Ω : Set _), (g x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) :=
    setIntegral_mono_set (integrable_sq_mul_exp_domain Ω lam hlam x₀ g)
      (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hs.eventuallySubset
  have hdom : ∫ x in (Ω : Set _), (g x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
    rw [hg, hx, Pi.zero_apply, zero_pow two_ne_zero, zero_mul]
  rw [hdom] at hle
  exact le_antisymm hle hnn

/-- Any ball `B_r(x₀) ⊆ Ω` inside a bounded set `Ω ⊂ ℝⁿ` (`3 ≤ n`) satisfies `2 * r ≤ diam Ω`. -/
theorem two_mul_le_diam_of_ball_subset {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hball : ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    2 * r ≤ Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) zero_le_one
  by_contra! hlt
  let t : ℝ := (r + Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) / 2) / 2
  have hdiam_nn : 0 ≤ Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) := Metric.diam_nonneg
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have ht_lt : t < r := by dsimp [t]; linarith
  let x₁ : EuclideanSpace ℝ (Fin n) := x₀ + t • v
  let x₂ : EuclideanSpace ℝ (Fin n) := x₀ - t • v
  have hx₁ : x₁ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := hball (by
    rw [mem_ball, dist_eq_norm]
    simp only [x₁, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hv,
      mul_one]
    exact ht_lt)
  have hx₂ : x₂ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := hball (by
    rw [mem_ball, dist_eq_norm]
    simp only [x₂, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
      hv, mul_one]
    exact ht_lt)
  have hdist : dist x₁ x₂ = 2 * t := by
    rw [dist_eq_norm, show x₁ - x₂ = (2 * t) • v by dsimp [x₁, x₂]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hv, mul_one]
  have hle := hdist ▸ Metric.dist_le_diam_of_mem hΩ hx₁ hx₂
  dsimp [t] at hle
  linarith

end ConstantsAndHelpers

/-! ### Lemma 4 (`Eq. (2.15)`): Weighted Ball-Complement Estimate -/

section Lemma4

private lemma finrank_ge3 {n : ℕ} (hn : 3 ≤ n) :
    3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
  simpa [finrank_euclideanSpace_fin] using hn

private lemma coulomb_forcing_sq_integral_eq {n : ℕ} (hn : 3 ≤ n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k T lam t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (w : TauCeti.W1p0 volume Ω 2) :
    ∫ x in (Ω : Set _),
        (coulombPotentialOp hn Ω k w x) ^ 2 * backwardCaloricAt n T lam x₀ x t =
      k ^ 2 * ∫ x in (Ω : Set _),
        (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x ^ 2 / ‖x‖ ^ 2) *
          backwardCaloricAt n T lam x₀ x t := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_coulombPotentialOp_ae hn Ω k w] with x hx
  rw [hx]; ring

private lemma integrable_sq_div_norm_mul_backwardCaloricAt {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {T lam t : ℝ} (hs : 0 < T - t + lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) (w : TauCeti.W1p0 volume Ω 2) :
    Integrable (fun x ↦
        (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x ^ 2 / ‖x‖) *
          backwardCaloricAt n T lam x₀ x t)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hi := MeasureTheory.integrable_sq_div_rpow_norm_sub_w1p0 (finrank_ge3 hn)
    (γ := 1) ⟨zero_lt_one, one_lt_two⟩ Ω 0 w
  have hi' : Integrable (fun x ↦
      TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x ^ 2 / ‖x‖)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    hi.congr (.of_forall fun x ↦ by dsimp only; rw [sub_zero, Real.rpow_one])
  refine (hi'.const_mul ((T - t + lam) ^ (-(n : ℝ) / 2))).mono'
    (hi'.aestronglyMeasurable.mul
      (contDiff_backwardCaloricAt n T lam x₀ t).continuous.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x ^ 2 / ‖x‖ :=
    div_nonneg (sq_nonneg _) (norm_nonneg _)
  rw [Real.norm_of_nonneg (mul_nonneg hnn (backwardCaloricAt_pos hs x₀ x).le)]
  exact (mul_le_mul_of_nonneg_left (backwardCaloricAt_le hs x₀ x) hnn).trans_eq (mul_comm _ _)

private lemma coulomb_forcing_mul_integral_le {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {k T lam t : ℝ} (hs : 0 < T - t + lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) (w : TauCeti.W1p0 volume Ω 2) :
    ∫ x in (Ω : Set _),
        (TauCeti.W1p0.valueL w x) * (coulombPotentialOp hn Ω k w x) *
          backwardCaloricAt n T lam x₀ x t ≤
      |k| * ∫ x in (Ω : Set _),
        (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x ^ 2 / ‖x‖) *
          backwardCaloricAt n T lam x₀ x t := by
  have hi_l : Integrable (fun x ↦
      (TauCeti.W1p0.valueL w x) * (coulombPotentialOp hn Ω k w x) *
        backwardCaloricAt n T lam x₀ x t)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    integrable_mul_mul_bounded (Lp.memLp (TauCeti.W1p0.valueL w))
      (Lp.memLp (coulombPotentialOp hn Ω k w))
      (contDiff_backwardCaloricAt n T lam x₀ t).continuous.aestronglyMeasurable
      (Real.rpow_nonneg hs.le _)
      fun x _ ↦ (abs_of_pos (backwardCaloricAt_pos hs x₀ x)).symm ▸ backwardCaloricAt_le hs x₀ x
  have hi_r := (integrable_sq_div_norm_mul_backwardCaloricAt hn hs x₀ w).const_mul |k|
  rw [← integral_const_mul]
  refine integral_mono_ae hi_l hi_r ?_
  filter_upwards [coeFn_coulombPotentialOp_ae hn Ω k w] with x hx
  rw [hx, TauCeti.W1p0.valueL_apply]
  have hnn : 0 ≤ TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x ^ 2 / ‖x‖ *
      backwardCaloricAt n T lam x₀ x t :=
    mul_nonneg (div_nonneg (sq_nonneg _) (norm_nonneg _)) (backwardCaloricAt_pos hs x₀ x).le
  calc TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x *
        (k / ‖x‖ * TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) *
        backwardCaloricAt n T lam x₀ x t
      = k * (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x ^ 2 / ‖x‖ *
          backwardCaloricAt n T lam x₀ x t) := by ring
    _ ≤ |k| * (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x ^ 2 / ‖x‖ *
          backwardCaloricAt n T lam x₀ x t) := mul_le_mul_of_nonneg_right (le_abs_self k) hnn

private lemma deriv_weightedFrequency_coulomb_le {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k T lam : ℝ} (hlam : 0 < lam)
    {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hval : ∀ τ ∈ Ioc 0 T, TauCeti.W1p0.valueL (uV τ) = u τ)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 T) (huτ : u τ ≠ 0) (hderiv : HasDerivAt uV (uV' τ) τ)
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' τ), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV τ : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪coulombPotentialOp hn Ω k (uV τ), TauCeti.W1p0.valueL v⟫_ℝ) :
    deriv (weightedFrequency Ω T lam x₀ u) τ ≤
      weightedFrequency Ω T lam x₀ u τ / (T - τ + lam) +
        (k ^ 2 / hardyMuStar n) * weightedFrequency Ω T lam x₀ u τ +
        (n : ℝ) * k ^ 2 / (4 * hardyMuStar n * (T - τ + lam)) := by
  have hs : 0 < T - τ + lam := by linarith [hτ.2]
  have hμ : 0 < hardyMuStar n := hardyMuStar_pos hn
  have hH_pos : 0 < weightedEnergy Ω T lam x₀ u τ :=
    weightedEnergy_pos_of_ne_zero Ω hs x₀ huτ
  have hd := deriv_weightedFrequency_le_of_convex (f := fun τ ↦ coulombPotentialOp hn Ω k (uV τ))
    hΩ hx₀ hconv hlam hval hτ huτ hderiv hpde
  have hh := mul_le_mul_of_nonneg_left (hardy_backwardCaloricAt_le hn hΩ hs x₀ (uV τ))
    (div_nonneg (sq_nonneg k) hμ.le)
  have hlhs : k ^ 2 / hardyMuStar n * (hardyMuStar n *
        ∫ x in (Ω : Set _),
          (TauCeti.W1p.value (uV τ : TauCeti.W1p volume Ω 2) x ^ 2 / ‖x‖ ^ 2) *
            backwardCaloricAt n T lam x₀ x τ) =
      ∫ x in (Ω : Set _),
        (coulombPotentialOp hn Ω k (uV τ) x) ^ 2 * backwardCaloricAt n T lam x₀ x τ := by
    rw [coulomb_forcing_sq_integral_eq hn Ω k T lam τ x₀ (uV τ), ← mul_assoc,
      div_mul_cancel₀ _ hμ.ne']
  have hI_eq : ∫ x in (Ω : Set _),
        ‖TauCeti.W1p.gradient (uV τ : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
          backwardCaloricAt n T lam x₀ x τ =
      weightedDirichlet Ω T lam x₀ u τ :=
    (weightedDirichlet_eq_integral_of_valueL_eq x₀ (hval τ (Ioo_subset_Ioc_self hτ))).symm
  have hH_eq : ∫ x in (Ω : Set _),
        TauCeti.W1p.value (uV τ : TauCeti.W1p volume Ω 2) x ^ 2 *
          backwardCaloricAt n T lam x₀ x τ =
      weightedEnergy Ω T lam x₀ u τ := by
    rw [weightedEnergy_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hv := hval τ (Ioo_subset_Ioc_self hτ)
    rw [← hv, TauCeti.W1p0.valueL_apply]
  rw [hlhs, hI_eq, hH_eq] at hh
  have hdiv : (∫ x in (Ω : Set _),
        (coulombPotentialOp hn Ω k (uV τ) x) ^ 2 * backwardCaloricAt n T lam x₀ x τ) /
        weightedEnergy Ω T lam x₀ u τ ≤
      (k ^ 2 / hardyMuStar n) * weightedFrequency Ω T lam x₀ u τ +
        (n : ℝ) * k ^ 2 / (4 * hardyMuStar n * (T - τ + lam)) := by
    refine (div_le_div_of_nonneg_right hh hH_pos.le).trans_eq ?_
    rw [weightedFrequency_def]
    field_simp [hμ.ne', hH_pos.ne', hs.ne']
  linarith

private lemma exp_mul_weightedFrequency_T_le {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k T lam : ℝ} (hlam : 0 < lam) (hT1 : T ≤ 1)
    {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hval : ∀ τ ∈ Ioc 0 T, TauCeti.W1p0.valueL (uV τ) = u τ)
    (hcont : ContinuousOn uV (Ioc 0 T))
    (hd : ∀ τ ∈ Ioo 0 T, HasDerivAt uV (uV' τ) τ)
    (hpde : ∀ τ ∈ Ioc 0 T, ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' τ), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV τ : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪coulombPotentialOp hn Ω k (uV τ), TauCeti.W1p0.valueL v⟫_ℝ)
    (hne : ∀ τ ∈ Icc 0 T, u τ ≠ 0)
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    Real.exp (-(k ^ 2 / hardyMuStar n) * T) * lam * weightedFrequency Ω T lam x₀ u T ≤
      (T + lam) * weightedFrequency Ω T lam x₀ u t +
        (n : ℝ) * k ^ 2 / (4 * hardyMuStar n) := by
  have hμ : 0 < hardyMuStar n := hardyMuStar_pos hn
  let K : ℝ := k ^ 2 / hardyMuStar n
  let R : ℝ → ℝ := fun τ ↦ (n : ℝ) * k ^ 2 / (4 * hardyMuStar n * (T - τ + lam))
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hsub_Ioc : Icc t T ⊆ Ioc 0 T := fun τ hτ ↦ ⟨lt_of_lt_of_le ht0 hτ.1, hτ.2⟩
  have hsub_Ioo : Ioo t T ⊆ Ioo 0 T := fun τ hτ ↦ ⟨lt_trans ht0 hτ.1, hτ.2⟩
  have hs : ∀ τ ∈ Icc t T, 0 < T - τ + lam := fun τ hτ ↦ by linarith [hτ.2]
  have hN_cont : ContinuousOn (weightedFrequency Ω T lam x₀ u) (Icc t T) :=
    continuousOn_weightedFrequency_of_lift hΩ x₀ (hcont.mono hsub_Ioc)
      (fun τ hτ ↦ hval τ (hsub_Ioc hτ)) (fun τ hτ ↦ hne τ ⟨(hsub_Ioc hτ).1.le, hτ.2⟩) hs
  have hN_diff : ∀ τ ∈ Ioo t T, DifferentiableAt ℝ (weightedFrequency Ω T lam x₀ u) τ :=
    fun τ hτ ↦ differentiableAt_weightedFrequency hΩ hlam x₀ hval (hsub_Ioo hτ)
      (hne τ (Ioo_subset_Icc_self (hsub_Ioo hτ))) (hd τ (hsub_Ioo hτ))
  have hR_cont : ContinuousOn R (Icc t T) := by
    refine continuousOn_const.div (continuousOn_const.mul
      ((continuousOn_const.sub continuousOn_id).add continuousOn_const)) fun τ hτ ↦ ?_
    exact (mul_pos (by positivity) (hs τ hτ)).ne'
  have hgr := exp_mul_sub_weighted_le_of_deriv_le (weightedFrequency Ω T lam x₀ u) R
    T lam t T K htT (by linarith) hN_cont hN_diff hR_cont fun τ hτ ↦
      deriv_weightedFrequency_coulomb_le hn hΩ hx₀ hconv hlam hval (hsub_Ioo hτ)
        (hne τ (Ioo_subset_Icc_self (hsub_Ioo hτ))) (hd τ (hsub_Ioo hτ))
        (hpde τ (Ioo_subset_Ioc_self (hsub_Ioo hτ)))
  rw [sub_self, zero_add] at hgr
  have hterm1 : Real.exp (-K * t) * (T - t + lam) * weightedFrequency Ω T lam x₀ u t ≤
      (T + lam) * weightedFrequency Ω T lam x₀ u t := by
    have hexp : Real.exp (-K * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hlin : T - t + lam ≤ T + lam := by linarith
    have hNn : 0 ≤ weightedFrequency Ω T lam x₀ u t :=
      weightedFrequency_nonneg Ω (by linarith) x₀ u
    calc Real.exp (-K * t) * (T - t + lam) * weightedFrequency Ω T lam x₀ u t
        ≤ 1 * (T + lam) * weightedFrequency Ω T lam x₀ u t := by gcongr
      _ = (T + lam) * weightedFrequency Ω T lam x₀ u t := by ring
  have hint_R : ∫ τ in t..T, Real.exp (-K * τ) * (T - τ + lam) * R τ ≤
      (n : ℝ) * k ^ 2 / (4 * hardyMuStar n) := by
    let g : ℝ → ℝ := fun τ ↦ Real.exp (-K * τ) * (T - τ + lam) * R τ
    have hg_cont : ContinuousOn g (Icc t T) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((continuousOn_const.sub continuousOn_id).add continuousOn_const)).mul hR_cont
    have hle_pt : ∀ τ ∈ Icc t T, g τ ≤ (n : ℝ) * k ^ 2 / (4 * hardyMuStar n) := fun τ hτ ↦ by
      dsimp only [g, R]
      have hst : T - τ + lam ≠ 0 := (hs τ hτ).ne'
      have hexp : Real.exp (-K * τ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK_nn)
          (lt_of_lt_of_le ht0 hτ.1).le)
      calc Real.exp (-K * τ) * (T - τ + lam) *
            ((n : ℝ) * k ^ 2 / (4 * hardyMuStar n * (T - τ + lam)))
          = Real.exp (-K * τ) * ((n : ℝ) * k ^ 2 / (4 * hardyMuStar n)) := by
            field_simp [hst, hμ.ne']
        _ ≤ 1 * ((n : ℝ) * k ^ 2 / (4 * hardyMuStar n)) :=
            mul_le_mul_of_nonneg_right hexp (by positivity)
        _ = (n : ℝ) * k ^ 2 / (4 * hardyMuStar n) := one_mul _
    have hmono := intervalIntegral.integral_mono_on htT (hg_cont.intervalIntegrable_of_Icc htT)
      (intervalIntegrable_const (μ := volume)) hle_pt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono.trans (by
      calc (T - t) * ((n : ℝ) * k ^ 2 / (4 * hardyMuStar n))
          ≤ 1 * ((n : ℝ) * k ^ 2 / (4 * hardyMuStar n)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := one_mul _)
  exact hgr.trans (add_le_add hterm1 hint_R)

private lemma integral_weightedFrequency_le_of_eps {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k T lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hval : ∀ τ ∈ Ioc 0 T, TauCeti.W1p0.valueL (uV τ) = u τ)
    (hcont : ContinuousOn uV (Ioc 0 T))
    (hd : ∀ τ ∈ Ioo 0 T, HasDerivAt uV (uV' τ) τ)
    (hpde : ∀ τ ∈ Ioc 0 T, ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' τ), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV τ : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪coulombPotentialOp hn Ω k (uV τ), TauCeti.W1p0.valueL v⟫_ℝ)
    (hne : ∀ τ ∈ Icc 0 T, u τ ≠ 0)
    {ε : ℝ} (hε : ε ∈ Ioo 0 (T / 2)) :
    ∫ τ in ε..(T / 2), weightedFrequency Ω T lam x₀ u τ ≤
      Real.log (weightedEnergy Ω T lam x₀ u ε / weightedEnergy Ω T lam x₀ u (T / 2)) +
        (T / 2) * MeasureTheory.improvedHardyConst (2 * |k|) 1 + (n : ℝ) / 4 := by
  have hT : 0 < T := by linarith [hε.1, hε.2]
  let f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    fun τ ↦ coulombPotentialOp hn Ω k (uV τ)
  have hsub_Ioc : Icc ε (T / 2) ⊆ Ioc 0 T := fun τ hτ ↦
    ⟨lt_of_lt_of_le hε.1 hτ.1, hτ.2.trans (by linarith)⟩
  have hsub_Ioo : Ioo ε (T / 2) ⊆ Ioo 0 T := fun τ hτ ↦
    ⟨lt_trans hε.1 hτ.1, hτ.2.trans_le (by linarith)⟩
  have hs : ∀ τ ∈ Icc ε (T / 2), 0 < T - τ + lam := fun τ hτ ↦ by linarith [hτ.2]
  have huV_cont_ab : ContinuousOn uV (Icc ε (T / 2)) := hcont.mono hsub_Ioc
  have hf_cont_ab : ContinuousOn f (Icc ε (T / 2)) :=
    (coulombPotentialOp hn Ω k).continuous.comp_continuousOn huV_cont_ab
  have hu_cont_ab : ContinuousOn u (Icc ε (T / 2)) :=
    (TauCeti.W1p0.valueL.continuous.comp_continuousOn huV_cont_ab).congr
      fun τ hτ ↦ (hval τ (hsub_Ioc hτ)).symm
  have hH_cont := continuousOn_weightedEnergy hΩ x₀ hu_cont_ab hs
  have hH_pos : ∀ τ ∈ Icc ε (T / 2), 0 < weightedEnergy Ω T lam x₀ u τ := fun τ hτ ↦
    weightedEnergy_pos_of_ne_zero Ω (hs τ hτ) x₀ (hne τ ⟨(hsub_Ioc hτ).1.le, (hsub_Ioc hτ).2⟩)
  have hN_cont : ContinuousOn (weightedFrequency Ω T lam x₀ u) (Icc ε (T / 2)) :=
    continuousOn_weightedFrequency_of_lift hΩ x₀ huV_cont_ab
      (fun τ hτ ↦ hval τ (hsub_Ioc hτ))
      (fun τ hτ ↦ hne τ ⟨(hsub_Ioc hτ).1.le, (hsub_Ioc hτ).2⟩) hs
  have hlog_eq := half_log_weightedEnergy_div_eq_integral hΩ hlam hε.1 hε.2.le (by linarith) x₀
    hval huV_cont_ab hf_cont_ab (fun τ hτ ↦ hd τ (hsub_Ioo hτ))
    (fun τ hτ v ↦ hpde τ (Ioo_subset_Ioc_self (hsub_Ioo hτ)) v)
    (fun τ hτ ↦ hne τ ⟨(hsub_Ioc hτ).1.le, (hsub_Ioc hτ).2⟩)
  let Ck : ℝ := MeasureTheory.improvedHardyConst (2 * |k|) 1
  have hCk_pos : 0 < Ck := MeasureTheory.improvedHardyConst_pos (by positivity)
    ⟨zero_lt_one, one_lt_two⟩
  let g_log : ℝ → ℝ := fun τ ↦ weightedFrequency Ω T lam x₀ u τ -
    (∫ x in (Ω : Set _), (u τ x) * (f τ x) * backwardCaloricAt n T lam x₀ x τ) /
      weightedEnergy Ω T lam x₀ u τ
  have hg_cont : ContinuousOn g_log (Icc ε (T / 2)) :=
    hN_cont.sub ((continuousOn_integral_mul_backwardCaloricAt hΩ x₀ hu_cont_ab hf_cont_ab hs).div
      hH_cont fun τ hτ ↦ (hH_pos τ hτ).ne')
  have hpt : ∀ τ ∈ Icc ε (T / 2),
      weightedFrequency Ω T lam x₀ u τ ≤ 2 * g_log τ + (Ck + (n : ℝ) / (2 * T)) := fun τ hτ ↦ by
    have hHτ : 0 < weightedEnergy Ω T lam x₀ u τ := hH_pos τ hτ
    have hTτ : T / 2 ≤ T - τ + lam := by linarith [hτ.2]
    have h1 := coulomb_forcing_mul_integral_le hn (hs τ hτ) x₀ (uV τ) (k := k)
    have h2 := coulomb_backwardCaloricAt_le hn hΩ k (hs τ hτ) x₀ (uV τ)
    have hI_eq : ∫ x in (Ω : Set _),
          ‖TauCeti.W1p.gradient (uV τ : TauCeti.W1p volume Ω 2) x‖ ^ 2 *
            backwardCaloricAt n T lam x₀ x τ =
        weightedDirichlet Ω T lam x₀ u τ :=
      (weightedDirichlet_eq_integral_of_valueL_eq x₀ (hval τ (hsub_Ioc hτ))).symm
    have hH_eq : ∫ x in (Ω : Set _),
          TauCeti.W1p.value (uV τ : TauCeti.W1p volume Ω 2) x ^ 2 *
            backwardCaloricAt n T lam x₀ x τ =
        weightedEnergy Ω T lam x₀ u τ := by
      rw [weightedEnergy_def]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      rw [← hval τ (hsub_Ioc hτ), TauCeti.W1p0.valueL_apply]
    have huf_eq : ∫ x in (Ω : Set _),
          (TauCeti.W1p0.valueL (uV τ) x) * (coulombPotentialOp hn Ω k (uV τ) x) *
            backwardCaloricAt n T lam x₀ x τ =
        ∫ x in (Ω : Set _), (u τ x) * (f τ x) * backwardCaloricAt n T lam x₀ x τ := by
      dsimp only [f]; rw [hval τ (hsub_Ioc hτ)]
    rw [huf_eq] at h1
    rw [hI_eq, hH_eq] at h2
    have hcomb : 2 * ∫ x in (Ω : Set _), (u τ x) * (f τ x) * backwardCaloricAt n T lam x₀ x τ ≤
        weightedDirichlet Ω T lam x₀ u τ +
          ((n : ℝ) / (4 * (T - τ + lam)) + Ck) * weightedEnergy Ω T lam x₀ u τ := by
      linarith
    have hdiv : (∫ x in (Ω : Set _), (u τ x) * (f τ x) * backwardCaloricAt n T lam x₀ x τ) /
          weightedEnergy Ω T lam x₀ u τ ≤
        (1 / 2 : ℝ) * weightedFrequency Ω T lam x₀ u τ +
          ((n : ℝ) / (8 * (T - τ + lam)) + Ck / 2) := by
      have hdiv' := div_le_div_of_nonneg_right hcomb (mul_pos two_pos hHτ).le
      rw [weightedFrequency_def]
      calc (∫ x in (Ω : Set _), (u τ x) * (f τ x) * backwardCaloricAt n T lam x₀ x τ) /
            weightedEnergy Ω T lam x₀ u τ
          = (2 * ∫ x in (Ω : Set _), (u τ x) * (f τ x) * backwardCaloricAt n T lam x₀ x τ) /
              (2 * weightedEnergy Ω T lam x₀ u τ) := by field_simp [hHτ.ne']
        _ ≤ (weightedDirichlet Ω T lam x₀ u τ +
              ((n : ℝ) / (4 * (T - τ + lam)) + Ck) * weightedEnergy Ω T lam x₀ u τ) /
              (2 * weightedEnergy Ω T lam x₀ u τ) := hdiv'
        _ = (1 / 2 : ℝ) * (weightedDirichlet Ω T lam x₀ u τ / weightedEnergy Ω T lam x₀ u τ) +
              ((n : ℝ) / (8 * (T - τ + lam)) + Ck / 2) := by
            field_simp [hHτ.ne', (hs τ hτ).ne']; ring
    have hn_le : (n : ℝ) / (8 * (T - τ + lam)) ≤ (n : ℝ) / (4 * T) := by
      have h1' : 4 * T ≤ 8 * (T - τ + lam) := by linarith
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) h1'
    have h2n : 2 * ((n : ℝ) / (4 * T)) = (n : ℝ) / (2 * T) := by ring
    dsimp only [g_log]
    linarith
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hε.2.le
    (hN_cont.intervalIntegrable_of_Icc hε.2.le)
    (((hg_cont.const_mul 2).add continuousOn_const).intervalIntegrable_of_Icc hε.2.le) hpt
  dsimp only [Pi.add_apply] at hmono
  rw [intervalIntegral.integral_add ((hg_cont.const_mul 2).intervalIntegrable_of_Icc hε.2.le)
      (intervalIntegrable_const (μ := volume)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hmain : ∫ τ in ε..(T / 2), weightedFrequency Ω T lam x₀ u τ ≤
      Real.log (weightedEnergy Ω T lam x₀ u ε / weightedEnergy Ω T lam x₀ u (T / 2)) +
        (T / 2 - ε) * (Ck + (n : ℝ) / (2 * T)) := by
    have h2 : 2 * ∫ τ in ε..(T / 2), g_log τ =
        Real.log (weightedEnergy Ω T lam x₀ u ε / weightedEnergy Ω T lam x₀ u (T / 2)) := by
      dsimp only [g_log]; linarith
    linarith
  have hlen : (T / 2 - ε) * (Ck + (n : ℝ) / (2 * T)) ≤
      (T / 2) * MeasureTheory.improvedHardyConst (2 * |k|) 1 + (n : ℝ) / 4 := by
    dsimp only [Ck]
    calc (T / 2 - ε) * (MeasureTheory.improvedHardyConst (2 * |k|) 1 + (n : ℝ) / (2 * T))
        ≤ (T / 2) * (MeasureTheory.improvedHardyConst (2 * |k|) 1 + (n : ℝ) / (2 * T)) :=
          mul_le_mul_of_nonneg_right (by linarith [hε.1]) (by positivity)
      _ = (T / 2) * MeasureTheory.improvedHardyConst (2 * |k|) 1 + (n : ℝ) / 4 := by
          field_simp [hT.ne']; ring
  linarith

private lemma mul_weightedFrequency_T_le_log_energy {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k T lam : ℝ} (hlam : 0 < lam) (hlamT : lam ≤ T) (hT1 : T ≤ 1)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u) (hu0 : u 0 ≠ 0) :
    lam * weightedFrequency Ω T lam x₀ u T ≤
      4 * Real.exp (k ^ 2 / hardyMuStar n) *
        (Real.log (weightedEnergy Ω T lam x₀ u 0 / weightedEnergy Ω T lam x₀ u (T / 2)) +
          (T / 2) * MeasureTheory.improvedHardyConst (2 * |k|) 1 +
          (n : ℝ) / 4 * (1 + k ^ 2 / hardyMuStar n)) := by
  have hw := (MeasureTheory.isWeakDirichletHeatEvolution_iff Ω T _ u).1
    ((MeasureTheory.isPerturbedDirichletHeatOn_iff Ω _ T u).1
      ((isCoulombHeatSolutionOn_iff hn Ω k T u).1 hu))
  rcases hw with ⟨hT, hu_cont, _, _⟩
  have hne : ∀ τ ∈ Icc 0 T, u τ ≠ 0 :=
    fun τ hτ ↦ ne_zero_of_isCoulombHeatSolutionOn_initial_ne_zero hΩ hu hu0 hτ
  obtain ⟨uV', hval, hcont, _, _, hd, hpde, _, _, _⟩ :=
    isCoulombHeatSolutionOn_smoothing_and_bounds hΩ hu
  have hμ : 0 < hardyMuStar n := hardyMuStar_pos hn
  let LHS_val : ℝ :=
    Real.exp (-(k ^ 2 / hardyMuStar n) * T) * lam * weightedFrequency Ω T lam x₀ u T
  let C_rem : ℝ := (n : ℝ) * k ^ 2 / (4 * hardyMuStar n)
  let C_rhs : ℝ :=
    (T / 2) * MeasureTheory.improvedHardyConst (2 * |k|) 1 + (n : ℝ) / 4
  have hIoo_mem : Ioo 0 (T / 2) ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds (half_pos hT))
  have h_eps : ∀ ε ∈ Ioo 0 (T / 2),
      (T / 2 - ε) * LHS_val ≤
        (2 * T) * (Real.log (weightedEnergy Ω T lam x₀ u ε /
            weightedEnergy Ω T lam x₀ u (T / 2)) + C_rhs) +
          (T / 2 - ε) * C_rem := by
    intro ε hε
    have hsub_Ioc : Icc ε (T / 2) ⊆ Ioc 0 T := fun τ hτ ↦
      ⟨lt_of_lt_of_le hε.1 hτ.1, hτ.2.trans (by linarith)⟩
    have hs : ∀ τ ∈ Icc ε (T / 2), 0 < T - τ + lam := fun τ hτ ↦ by linarith [hτ.2]
    have hN_cont : ContinuousOn (weightedFrequency Ω T lam x₀ u) (Icc ε (T / 2)) :=
      continuousOn_weightedFrequency_of_lift hΩ x₀ (hcont.mono hsub_Ioc)
        (fun τ hτ ↦ hval τ (hsub_Ioc hτ))
        (fun τ hτ ↦ hne τ ⟨(hsub_Ioc hτ).1.le, (hsub_Ioc hτ).2⟩) hs
    have hN_int : IntervalIntegrable (weightedFrequency Ω T lam x₀ u) volume ε (T / 2) :=
      hN_cont.intervalIntegrable_of_Icc hε.2.le
    have hmono := intervalIntegral.integral_mono_on hε.2.le intervalIntegrable_const
      ((hN_int.const_mul (T + lam)).add intervalIntegrable_const)
      fun τ hτ ↦ exp_mul_weightedFrequency_T_le hn hΩ hx₀ hconv hlam hT1 hval hcont hd hpde
        hne (lt_of_lt_of_le hε.1 hτ.1) (hτ.2.trans (by linarith))
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add
        (hN_int.const_mul (T + lam)) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      smul_eq_mul] at hmono
    have hN_nn : 0 ≤ ∫ τ in ε..(T / 2), weightedFrequency Ω T lam x₀ u τ :=
      intervalIntegral.integral_nonneg hε.2.le fun τ hτ ↦
        weightedFrequency_nonneg Ω (hs τ hτ) x₀ u
    have hTl : (T + lam) * ∫ τ in ε..(T / 2), weightedFrequency Ω T lam x₀ u τ ≤
        (2 * T) * (Real.log (weightedEnergy Ω T lam x₀ u ε /
            weightedEnergy Ω T lam x₀ u (T / 2)) + C_rhs) :=
      calc (T + lam) * ∫ τ in ε..(T / 2), weightedFrequency Ω T lam x₀ u τ
          ≤ (2 * T) * ∫ τ in ε..(T / 2), weightedFrequency Ω T lam x₀ u τ :=
            mul_le_mul_of_nonneg_right (by linarith) hN_nn
        _ ≤ (2 * T) * (Real.log (weightedEnergy Ω T lam x₀ u ε /
              weightedEnergy Ω T lam x₀ u (T / 2)) + C_rhs) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            simpa only [C_rhs, add_assoc] using
              integral_weightedFrequency_le_of_eps hn hΩ hlam x₀ hval hcont hd hpde hne hε
    exact hmono.trans (add_le_add hTl le_rfl)
  have hH_cont : ContinuousOn (weightedEnergy Ω T lam x₀ u) (Icc 0 T) :=
    continuousOn_weightedEnergy hΩ x₀ hu_cont fun τ hτ ↦ by linarith [hτ.2]
  have hH0_pos : 0 < weightedEnergy Ω T lam x₀ u 0 :=
    weightedEnergy_pos_of_ne_zero Ω (by linarith) x₀ hu0
  have hHhalf_pos : 0 < weightedEnergy Ω T lam x₀ u (T / 2) :=
    weightedEnergy_pos_of_ne_zero Ω (by linarith) x₀ (hne (T / 2) ⟨by linarith, by linarith⟩)
  have hH_tendsto : Tendsto (fun ε ↦ weightedEnergy Ω T lam x₀ u ε) (𝓝[>] (0 : ℝ))
      (𝓝 (weightedEnergy Ω T lam x₀ u 0)) :=
    (hH_cont 0 ⟨le_rfl, hT.le⟩).tendsto.mono_left (nhdsWithin_le_of_mem
      (Filter.mem_of_superset hIoo_mem
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith)))))
  have hlim_l : Tendsto (fun ε ↦ (T / 2 - ε) * LHS_val) (𝓝[>] (0 : ℝ))
      (𝓝 ((T / 2) * LHS_val)) := by
    have hcont_l : Continuous (fun ε : ℝ ↦ (T / 2 - ε) * LHS_val) :=
      (continuous_const.sub continuous_id).mul continuous_const
    simpa only [sub_zero] using (hcont_l.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlog_tendsto : Tendsto (fun ε ↦
        Real.log (weightedEnergy Ω T lam x₀ u ε / weightedEnergy Ω T lam x₀ u (T / 2)) + C_rhs)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.log (weightedEnergy Ω T lam x₀ u 0 /
        weightedEnergy Ω T lam x₀ u (T / 2)) + C_rhs)) :=
    ((hH_tendsto.div_const (weightedEnergy Ω T lam x₀ u (T / 2))).log
      (div_ne_zero hH0_pos.ne' hHhalf_pos.ne')).add_const C_rhs
  have hlim_r : Tendsto (fun ε ↦ (2 * T) * (Real.log (weightedEnergy Ω T lam x₀ u ε /
        weightedEnergy Ω T lam x₀ u (T / 2)) + C_rhs) + (T / 2 - ε) * C_rem)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((2 * T) * (Real.log (weightedEnergy Ω T lam x₀ u 0 /
        weightedEnergy Ω T lam x₀ u (T / 2)) + C_rhs) + (T / 2) * C_rem)) := by
    have hcont_r : Continuous (fun ε : ℝ ↦ (T / 2 - ε) * C_rem) :=
      (continuous_const.sub continuous_id).mul continuous_const
    have h3_t : Tendsto (fun ε ↦ (T / 2 - ε) * C_rem) (𝓝[>] (0 : ℝ))
        (𝓝 ((T / 2) * C_rem)) := by
      simpa only [sub_zero] using (hcont_r.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (hlog_tendsto.const_mul (2 * T)).add h3_t
  have hlog_nn : 0 ≤ Real.log (weightedEnergy Ω T lam x₀ u 0 /
      weightedEnergy Ω T lam x₀ u (T / 2)) + C_rhs := by
    refine ge_of_tendsto hlog_tendsto (eventually_of_mem hIoo_mem fun ε hε ↦ ?_)
    have hs : ∀ τ ∈ Icc ε (T / 2), 0 < T - τ + lam := fun τ hτ ↦ by linarith [hτ.2]
    have hN_nn : 0 ≤ ∫ τ in ε..(T / 2), weightedFrequency Ω T lam x₀ u τ :=
      intervalIntegral.integral_nonneg hε.2.le fun τ hτ ↦
        weightedFrequency_nonneg Ω (hs τ hτ) x₀ u
    exact hN_nn.trans (by
      simpa only [C_rhs, add_assoc] using
        integral_weightedFrequency_le_of_eps hn hΩ hlam x₀ hval hcont hd hpde hne hε)
  have h_lim := le_of_tendsto_of_tendsto hlim_l hlim_r (eventually_of_mem hIoo_mem h_eps)
  have hdiv : LHS_val ≤ 4 * (Real.log (weightedEnergy Ω T lam x₀ u 0 /
      weightedEnergy Ω T lam x₀ u (T / 2)) + C_rhs) + C_rem := by
    have hmul : (T / 2) * LHS_val ≤ (T / 2) * (4 * (Real.log (weightedEnergy Ω T lam x₀ u 0 /
        weightedEnergy Ω T lam x₀ u (T / 2)) + C_rhs) + C_rem) := by
      calc (T / 2) * LHS_val
          ≤ (2 * T) * (Real.log (weightedEnergy Ω T lam x₀ u 0 /
              weightedEnergy Ω T lam x₀ u (T / 2)) + C_rhs) + (T / 2) * C_rem := h_lim
        _ = (T / 2) * (4 * (Real.log (weightedEnergy Ω T lam x₀ u 0 /
              weightedEnergy Ω T lam x₀ u (T / 2)) + C_rhs) + C_rem) := by ring
    exact le_of_mul_le_mul_left hmul (half_pos hT)
  have hexp_mul := mul_le_mul_of_nonneg_left hdiv
    (Real.exp_pos ((k ^ 2 / hardyMuStar n) * T)).le
  have hlhs_eq : Real.exp ((k ^ 2 / hardyMuStar n) * T) * LHS_val =
      lam * weightedFrequency Ω T lam x₀ u T := by
    dsimp only [LHS_val]
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
      one_mul]
  have hexp_le : Real.exp ((k ^ 2 / hardyMuStar n) * T) ≤ Real.exp (k ^ 2 / hardyMuStar n) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hT1)
  have hrhs_le : Real.exp ((k ^ 2 / hardyMuStar n) * T) *
        (4 * (Real.log (weightedEnergy Ω T lam x₀ u 0 /
          weightedEnergy Ω T lam x₀ u (T / 2)) + C_rhs) + C_rem) ≤
      4 * Real.exp (k ^ 2 / hardyMuStar n) *
        (Real.log (weightedEnergy Ω T lam x₀ u 0 / weightedEnergy Ω T lam x₀ u (T / 2)) +
          (T / 2) * MeasureTheory.improvedHardyConst (2 * |k|) 1 +
          (n : ℝ) / 4 * (1 + k ^ 2 / hardyMuStar n)) := by
    have hrem_nn : 0 ≤ C_rem := by dsimp only [C_rem]; positivity
    have h1 := mul_le_mul_of_nonneg_right hexp_le (by
      linarith : 0 ≤ 4 * (Real.log (weightedEnergy Ω T lam x₀ u 0 /
        weightedEnergy Ω T lam x₀ u (T / 2)) + C_rhs) + C_rem)
    calc Real.exp ((k ^ 2 / hardyMuStar n) * T) *
          (4 * (Real.log (weightedEnergy Ω T lam x₀ u 0 /
            weightedEnergy Ω T lam x₀ u (T / 2)) + C_rhs) + C_rem)
        ≤ Real.exp (k ^ 2 / hardyMuStar n) *
            (4 * (Real.log (weightedEnergy Ω T lam x₀ u 0 /
              weightedEnergy Ω T lam x₀ u (T / 2)) + C_rhs) + C_rem) := h1
      _ ≤ Real.exp (k ^ 2 / hardyMuStar n) *
            (4 * (Real.log (weightedEnergy Ω T lam x₀ u 0 /
              weightedEnergy Ω T lam x₀ u (T / 2)) + C_rhs) + 4 * C_rem) := by
          gcongr; linarith
      _ = 4 * Real.exp (k ^ 2 / hardyMuStar n) *
            (Real.log (weightedEnergy Ω T lam x₀ u 0 / weightedEnergy Ω T lam x₀ u (T / 2)) +
              (T / 2) * MeasureTheory.improvedHardyConst (2 * |k|) 1 +
              (n : ℝ) / 4 * (1 + k ^ 2 / hardyMuStar n)) := by
          dsimp only [C_rhs, C_rem]; ring
  exact hlhs_eq.symm.trans_le (hexp_mul.trans hrhs_le)

private lemma log_weightedEnergy_zero_div_half_le {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k T lam : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hT1 : T ≤ 1)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u) (hu0 : u 0 ≠ 0) :
    Real.log (weightedEnergy Ω T lam x₀ u 0 / weightedEnergy Ω T lam x₀ u (T / 2)) ≤
      Real.log (‖u 0‖ ^ 2 / ‖u T‖ ^ 2) +
        Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2 / (2 * T) + 2 * k ^ 2 := by
  let RΩ : ℝ := Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hne_half : u (T / 2) ≠ 0 :=
    ne_zero_of_isCoulombHeatSolutionOn_initial_ne_zero hΩ hu hu0 ⟨by linarith, by linarith⟩
  have hne_T : u T ≠ 0 :=
    ne_zero_of_isCoulombHeatSolutionOn_initial_ne_zero hΩ hu hu0 ⟨hT.le, le_rfl⟩
  have hs0 : 0 < T - 0 + lam := by linarith
  have hsh : 0 < T - (T / 2) + lam := by linarith
  have hH0_pos : 0 < weightedEnergy Ω T lam x₀ u 0 :=
    weightedEnergy_pos_of_ne_zero Ω hs0 x₀ hu0
  have hHh_pos : 0 < weightedEnergy Ω T lam x₀ u (T / 2) :=
    weightedEnergy_pos_of_ne_zero Ω hsh x₀ hne_half
  have hnorm0_pos : 0 < ‖u 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  have hnormh_pos : 0 < ‖u (T / 2)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne_half)
  have hnormT_pos : 0 < ‖u T‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne_T)
  have hH0_le : weightedEnergy Ω T lam x₀ u 0 ≤ (T + lam) ^ (-(n : ℝ) / 2) * ‖u 0‖ ^ 2 := by
    rw [weightedEnergy_def, norm_sq_eq_setIntegral_sq Ω (u 0)]
    have h0 : ∀ x, backwardCaloricAt n T lam x₀ x 0 ≤ (T + lam) ^ (-(n : ℝ) / 2) := fun x ↦ by
      simpa only [sub_zero] using backwardCaloricAt_le hs0 x₀ x
    have hi_r : Integrable (fun x ↦ (u 0 x) ^ 2 * (T + lam) ^ (-(n : ℝ) / 2))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      (integrable_sq_on_domain Ω (u 0)).mul_const _
    have hi_l : Integrable (fun x ↦ (u 0 x) ^ 2 * backwardCaloricAt n T lam x₀ x 0)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      ((integrable_sq_mul_exp_domain Ω (T + lam) (by linarith) x₀ (u 0)).const_mul
        ((T + lam) ^ (-(n : ℝ) / 2))).congr (.of_forall fun x ↦ by
          dsimp only; rw [backwardCaloricAt_apply, sub_zero]; ring)
    calc ∫ x in (Ω : Set _), (u 0 x) ^ 2 * backwardCaloricAt n T lam x₀ x 0
        ≤ ∫ x in (Ω : Set _), (u 0 x) ^ 2 * (T + lam) ^ (-(n : ℝ) / 2) :=
          integral_mono hi_l hi_r fun x ↦ mul_le_mul_of_nonneg_left (h0 x) (sq_nonneg _)
      _ = (T + lam) ^ (-(n : ℝ) / 2) * ∫ x in (Ω : Set _), (u 0 x) ^ 2 := by
          rw [integral_mul_const, mul_comm]
  have hHh_ge : (T / 2 + lam) ^ (-(n : ℝ) / 2) *
        (Real.exp (-RΩ ^ 2 / (2 * T)) * ‖u (T / 2)‖ ^ 2) ≤
      weightedEnergy Ω T lam x₀ u (T / 2) := by
    rw [weightedEnergy_def, norm_sq_eq_setIntegral_sq Ω (u (T / 2))]
    have hs_eq : T - T / 2 + lam = T / 2 + lam := by ring
    have hi_l : Integrable (fun x ↦
          (T / 2 + lam) ^ (-(n : ℝ) / 2) * (Real.exp (-RΩ ^ 2 / (2 * T)) * (u (T / 2) x) ^ 2))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      ((integrable_sq_on_domain Ω (u (T / 2))).const_mul _).const_mul _
    have hi_r : Integrable (fun x ↦ (u (T / 2) x) ^ 2 * backwardCaloricAt n T lam x₀ x (T / 2))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      ((integrable_sq_mul_exp_domain Ω (T / 2 + lam) (by linarith) x₀ (u (T / 2))).const_mul
        ((T / 2 + lam) ^ (-(n : ℝ) / 2))).congr (.of_forall fun x ↦ by
          dsimp only; rw [backwardCaloricAt_apply, hs_eq]; ring)
    calc (T / 2 + lam) ^ (-(n : ℝ) / 2) *
          (Real.exp (-RΩ ^ 2 / (2 * T)) * ∫ x in (Ω : Set _), (u (T / 2) x) ^ 2)
        = ∫ x in (Ω : Set _), (T / 2 + lam) ^ (-(n : ℝ) / 2) *
            (Real.exp (-RΩ ^ 2 / (2 * T)) * (u (T / 2) x) ^ 2) := by
          rw [← integral_const_mul, ← integral_const_mul]
      _ ≤ ∫ x in (Ω : Set _), (u (T / 2) x) ^ 2 * backwardCaloricAt n T lam x₀ x (T / 2) := by
          refine integral_mono_ae hi_l hi_r ?_
          filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
          have hdist : ‖x - x₀‖ ≤ RΩ := dist_eq_norm x x₀ ▸ Metric.dist_le_diam_of_mem hΩ hx hx₀
          have hexp_le : Real.exp (-RΩ ^ 2 / (2 * T)) ≤
              Real.exp (-‖x - x₀‖ ^ 2 / (4 * (T / 2 + lam))) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 : ‖x - x₀‖ ^ 2 / (4 * (T / 2 + lam)) ≤ RΩ ^ 2 / (4 * (T / 2 + lam)) := by
              gcongr
            have h2 : RΩ ^ 2 / (4 * (T / 2 + lam)) ≤ RΩ ^ 2 / (2 * T) := by
              have hden : 2 * T ≤ 4 * (T / 2 + lam) := by linarith
              exact div_le_div_of_nonneg_left (sq_nonneg RΩ) (by positivity) hden
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact h1.trans h2
          rw [backwardCaloricAt_apply, hs_eq]
          calc (T / 2 + lam) ^ (-(n : ℝ) / 2) *
                (Real.exp (-RΩ ^ 2 / (2 * T)) * (u (T / 2) x) ^ 2)
              = (u (T / 2) x) ^ 2 *
                  ((T / 2 + lam) ^ (-(n : ℝ) / 2) * Real.exp (-RΩ ^ 2 / (2 * T))) := by ring
            _ ≤ (u (T / 2) x) ^ 2 * ((T / 2 + lam) ^ (-(n : ℝ) / 2) *
                  Real.exp (-‖x - x₀‖ ^ 2 / (4 * (T / 2 + lam)))) := by gcongr
  have hpow_le : (T + lam) ^ (-(n : ℝ) / 2) ≤ (T / 2 + lam) ^ (-(n : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) two_pos.le)
  have hpow_pos : 0 < (T / 2 + lam) ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
  have hratio1 : weightedEnergy Ω T lam x₀ u 0 / weightedEnergy Ω T lam x₀ u (T / 2) ≤
      Real.exp (RΩ ^ 2 / (2 * T)) * (‖u 0‖ ^ 2 / ‖u (T / 2)‖ ^ 2) := by
    have hnum : weightedEnergy Ω T lam x₀ u 0 ≤ (T / 2 + lam) ^ (-(n : ℝ) / 2) * ‖u 0‖ ^ 2 :=
      hH0_le.trans (mul_le_mul_of_nonneg_right hpow_le hnorm0_pos.le)
    calc weightedEnergy Ω T lam x₀ u 0 / weightedEnergy Ω T lam x₀ u (T / 2)
        ≤ ((T / 2 + lam) ^ (-(n : ℝ) / 2) * ‖u 0‖ ^ 2) /
            ((T / 2 + lam) ^ (-(n : ℝ) / 2) *
              (Real.exp (-RΩ ^ 2 / (2 * T)) * ‖u (T / 2)‖ ^ 2)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hHh_ge
      _ = Real.exp (RΩ ^ 2 / (2 * T)) * (‖u 0‖ ^ 2 / ‖u (T / 2)‖ ^ 2) := by
          rw [show -RΩ ^ 2 / (2 * T) = -(RΩ ^ 2 / (2 * T)) from neg_div _ _, Real.exp_neg]
          field_simp [hpow_pos.ne', hnormh_pos.ne']
  have hfwd := norm_sq_le_exp_mul_of_isCoulombHeatSolutionOn hu (by linarith : 0 ≤ T / 2)
    (by linarith : T / 2 ≤ T) le_rfl
  have hexp_fwd : Real.exp (k ^ 2 / hardyMuStar n * (T - T / 2)) ≤ Real.exp (2 * k ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hk_le := sq_div_hardyMuStar_le hn k
    calc k ^ 2 / hardyMuStar n * (T - T / 2)
        ≤ (4 * k ^ 2) * (1 / 2 : ℝ) :=
          mul_le_mul hk_le (by linarith) (by linarith) (by positivity)
      _ = 2 * k ^ 2 := by ring
  have hinv_norm : 1 / ‖u (T / 2)‖ ^ 2 ≤ Real.exp (2 * k ^ 2) / ‖u T‖ ^ 2 := by
    have h1 : ‖u T‖ ^ 2 ≤ Real.exp (2 * k ^ 2) * ‖u (T / 2)‖ ^ 2 :=
      hfwd.trans (mul_le_mul_of_nonneg_right hexp_fwd hnormh_pos.le)
    rw [div_le_div_iff₀ hnormh_pos hnormT_pos]; linarith
  have hratio2 : weightedEnergy Ω T lam x₀ u 0 / weightedEnergy Ω T lam x₀ u (T / 2) ≤
      Real.exp (RΩ ^ 2 / (2 * T) + 2 * k ^ 2) * (‖u 0‖ ^ 2 / ‖u T‖ ^ 2) := by
    calc weightedEnergy Ω T lam x₀ u 0 / weightedEnergy Ω T lam x₀ u (T / 2)
        ≤ Real.exp (RΩ ^ 2 / (2 * T)) * (‖u 0‖ ^ 2 / ‖u (T / 2)‖ ^ 2) := hratio1
      _ = Real.exp (RΩ ^ 2 / (2 * T)) * (‖u 0‖ ^ 2 * (1 / ‖u (T / 2)‖ ^ 2)) := by ring
      _ ≤ Real.exp (RΩ ^ 2 / (2 * T)) * (‖u 0‖ ^ 2 * (Real.exp (2 * k ^ 2) / ‖u T‖ ^ 2)) := by
          gcongr
      _ = Real.exp (RΩ ^ 2 / (2 * T) + 2 * k ^ 2) * (‖u 0‖ ^ 2 / ‖u T‖ ^ 2) := by
          rw [Real.exp_add]; ring
  have hlog := Real.log_le_log (div_pos hH0_pos hHh_pos) hratio2
  rw [Real.log_mul (Real.exp_pos _).ne' (div_ne_zero hnorm0_pos.ne' hnormT_pos.ne'),
    Real.log_exp] at hlog
  linarith

/-- **Lemma 4 (`Eq. (2.15)` & `main.tex:514` constant `C₁`)**: Gaussian ball-complement
weighted estimate on bounded convex domains `Ω ⊂ ℝⁿ` (`3 ≤ n`) with explicit constant
`convexConstantC`. -/
theorem peiweightestimate {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {lam T : ℝ} (hlam : 0 < lam) (hlamT : lam ≤ T) (hT1 : T ≤ 1)
    {r : ℝ} (hr : 0 < r) (hball : ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k : ℝ} {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u) :
    ∫ x in (Ω : Set _), (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) ≤
      (∫ x in ball x₀ r, (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) +
        (64 * lam / r ^ 2) * Real.exp (k ^ 2 / hardyMuStar n) *
          (Real.log (‖u 0‖ ^ 2 / ‖u T‖ ^ 2) +
            convexConstantC n (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))) k T) *
          ∫ x in (Ω : Set _), (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) := by
  have hT : 0 < T := lt_of_lt_of_le hlam hlamT
  by_cases hu0 : u 0 = 0
  · have hle := norm_sq_le_exp_mul_of_isCoulombHeatSolutionOn hu le_rfl hT.le le_rfl
    rw [hu0, norm_zero, zero_pow two_ne_zero, mul_zero] at hle
    have huT : u T = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    rw [setIntegral_sq_mul_exp_eq_zero_of_eq_zero Subset.rfl x₀ hlam.le huT,
      setIntegral_sq_mul_exp_eq_zero_of_eq_zero hball x₀ hlam.le huT]
    simp
  · have hne_T : u T ≠ 0 :=
      ne_zero_of_isCoulombHeatSolutionOn_initial_ne_zero hΩ hu hu0 ⟨hT.le, le_rfl⟩
    have hpei5 := gaussian_ball_complement_le_weightedFrequency hn hΩ hlam hr hball hu hne_T
    have hfreq := mul_weightedFrequency_T_le_log_energy hn hΩ hx₀ hconv hlam hlamT hT1 hu hu0
    have hlog := log_weightedEnergy_zero_div_half_le hn hΩ hx₀ hlam hT hT1 hu hu0
    have hCk_pos : 0 < MeasureTheory.improvedHardyConst (2 * |k|) 1 :=
      MeasureTheory.improvedHardyConst_pos (by positivity) ⟨zero_lt_one, one_lt_two⟩
    have hμ : 0 < hardyMuStar n := hardyMuStar_pos hn
    have hT_half : (T / 2) * MeasureTheory.improvedHardyConst (2 * |k|) 1 ≤
        1 * MeasureTheory.improvedHardyConst (2 * |k|) 1 :=
      mul_le_mul_of_nonneg_right (by linarith) hCk_pos.le
    have hCk_sum : 2 * k ^ 2 + (T / 2) * MeasureTheory.improvedHardyConst (2 * |k|) 1 ≤
        convexConstantK k := by
      rw [convexConstantK_apply]
      nlinarith [sq_nonneg k]
    have hN_le : lam * weightedFrequency Ω T lam x₀ u T + (n : ℝ) / 4 ≤
        4 * Real.exp (k ^ 2 / hardyMuStar n) *
          (Real.log (‖u 0‖ ^ 2 / ‖u T‖ ^ 2) +
            convexConstantC n (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))) k T) := by
      have hexp_ge : 1 ≤ Real.exp (k ^ 2 / hardyMuStar n) := Real.one_le_exp (by positivity)
      have hn_le : (n : ℝ) / 4 ≤ 4 * Real.exp (k ^ 2 / hardyMuStar n) * (n : ℝ) := by
        calc (n : ℝ) / 4 ≤ 4 * 1 * (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
          _ ≤ 4 * Real.exp (k ^ 2 / hardyMuStar n) * (n : ℝ) := by gcongr
      have h1 : lam * weightedFrequency Ω T lam x₀ u T ≤
          4 * Real.exp (k ^ 2 / hardyMuStar n) *
            (Real.log (‖u 0‖ ^ 2 / ‖u T‖ ^ 2) +
              Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2 / (2 * T) +
              convexConstantK k + (n : ℝ) / 4 * (1 + k ^ 2 / hardyMuStar n)) := by
        refine hfreq.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        linarith
      rw [convexConstantC_apply]
      linarith
    have hJ_nn : 0 ≤ ∫ x in (Ω : Set _), (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) :=
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hcoef_le : (16 * lam / r ^ 2) * (lam * weightedFrequency Ω T lam x₀ u T + (n : ℝ) / 4) ≤
        (64 * lam / r ^ 2) * Real.exp (k ^ 2 / hardyMuStar n) *
          (Real.log (‖u 0‖ ^ 2 / ‖u T‖ ^ 2) +
            convexConstantC n (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))) k T) := by
      calc (16 * lam / r ^ 2) * (lam * weightedFrequency Ω T lam x₀ u T + (n : ℝ) / 4)
          ≤ (16 * lam / r ^ 2) * (4 * Real.exp (k ^ 2 / hardyMuStar n) *
              (Real.log (‖u 0‖ ^ 2 / ‖u T‖ ^ 2) +
                convexConstantC n (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))) k T)) :=
            mul_le_mul_of_nonneg_left hN_le (by positivity)
        _ = (64 * lam / r ^ 2) * Real.exp (k ^ 2 / hardyMuStar n) *
              (Real.log (‖u 0‖ ^ 2 / ‖u T‖ ^ 2) +
                convexConstantC n (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))) k T) := by
            ring
    exact hpei5.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef_le hJ_nn))

/-- Existential form of **Lemma 4 (`Eq. (2.15)` & `main.tex:514` constant `C₁`)**:
there exists a constant `Ck > 0` depending only on `k` such that `Eq. (2.15)` holds on
every bounded convex domain `Ω ⊂ ℝⁿ` (`3 ≤ n`). -/
theorem exists_peiweightestimate {n : ℕ} (hn : 3 ≤ n) (k : ℝ) :
    ∃ Ck : ℝ, 0 < Ck ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin n))},
        IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        ∀ {x₀ : EuclideanSpace ℝ (Fin n)},
          x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
          ∀ {lam T : ℝ}, 0 < lam → lam ≤ T → T ≤ 1 →
            ∀ {r : ℝ}, 0 < r →
              ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
              ∀ {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))},
                IsCoulombHeatSolutionOn hn Ω k T u →
                ∫ x in (Ω : Set _), (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) ≤
                  (∫ x in ball x₀ r,
                    (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) +
                    (64 * lam / r ^ 2) * Real.exp (k ^ 2 / hardyMuStar n) *
                      (Real.log ((∫ x in (Ω : Set _), (u 0 x) ^ 2) /
                          (∫ x in (Ω : Set _), (u T x) ^ 2)) +
                        (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2 / (2 * T) +
                          Ck + (n : ℝ) / 4 * (1 + k ^ 2 / hardyMuStar n) + n)) *
                      ∫ x in (Ω : Set _), (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) := by
  refine ⟨convexConstantK k, convexConstantK_pos k,
    fun {Ω} hΩ hconv {_} hx₀ {_ T} hlam hlamT hT1 {_} hr hball {u} hu ↦ ?_⟩
  have h := peiweightestimate hn hΩ hconv hx₀ hlam hlamT hT1 hr hball hu
  rwa [← norm_sq_eq_setIntegral_sq Ω (u 0), ← norm_sq_eq_setIntegral_sq Ω (u T),
    ← convexConstantC_apply]

end Lemma4

/-! ### Theorem 1 (`Eq. (1.3)`): Global Quantitative Unique Continuation on Convex Domains -/

section Theorem1

private lemma rpow_interpolation_of_le {A C E B : ℝ}
    (hA : 0 < A) (hC : 0 ≤ C) (hE : 0 < E) (hB : 0 < B)
    (hle : A ≤ 2 * (E / A) ^ B * C) :
    A ≤ 2 * C ^ (1 / (1 + B)) * E ^ (1 - 1 / (1 + B)) := by
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · linarith
  have h1B : 0 < 1 + B := by linarith
  let α : ℝ := 1 / (1 + B)
  have hα_pos : 0 < α := one_div_pos.mpr h1B
  have hα_le : α ≤ 1 := (div_le_one h1B).mpr (by linarith)
  have hAB_pos : 0 < A ^ B := Real.rpow_pos_of_pos hA B
  have hpow_le : A ^ (1 + B) ≤ 2 * E ^ B * C := by
    have hmul := mul_le_mul_of_nonneg_right hle hAB_pos.le
    rw [Real.div_rpow hE.le hA.le] at hmul
    calc A ^ (1 + B) = A * A ^ B := by rw [Real.rpow_add hA, Real.rpow_one]
      _ ≤ 2 * (E ^ B / A ^ B) * C * A ^ B := hmul
      _ = 2 * E ^ B * C := by field_simp [hAB_pos.ne']
  have hrpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hA (1 + B)).le hpow_le hα_pos.le
  have hlhs : (A ^ (1 + B)) ^ α = A := by
    rw [← Real.rpow_mul hA.le, show (1 + B) * α = 1 from by dsimp [α]; field_simp [h1B.ne'],
      Real.rpow_one]
  have hrhs_eq : (2 * E ^ B * C) ^ α = 2 ^ α * C ^ α * E ^ (1 - α) := by
    rw [Real.mul_rpow (by positivity) hC_pos.le,
      Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos hE B).le,
      ← Real.rpow_mul hE.le,
      show B * α = 1 - α from by dsimp [α]; field_simp [h1B.ne']; ring]
    ring
  have h2_le : (2 : ℝ) ^ α ≤ 2 := by
    calc (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hα_le
      _ = 2 := Real.rpow_one 2
  rw [hlhs, hrhs_eq] at hrpow
  exact hrpow.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h2_le (Real.rpow_pos_of_pos hC_pos α).le)
    (Real.rpow_pos_of_pos hE (1 - α)).le)

/-- Explicit-constant form of **Theorem 1 (`Eq. (1.3)`)** with
`N = convexConstantN n k ≥ 1` and `α(r) = coulombAlpha n (diam Ω) k r`. -/
theorem g_t_explicit {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {r : ℝ} (hr : 0 < r) (hball : ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u) :
    ∫ x in (Ω : Set _), (u T x) ^ 2 ≤
      2 * (∫ x in ball x₀ r, (u T x) ^ 2) ^
            coulombAlpha n (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))) k r *
        (convexConstantN n k *
          Real.exp (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2 / (2 * T)) *
          ∫ x in (Ω : Set _), (u 0 x) ^ 2) ^
          (1 - coulombAlpha n (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))) k r) := by
  let RΩ : ℝ := Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let α : ℝ := coulombAlpha n RΩ k r
  by_cases hu0 : u 0 = 0
  · have hle := norm_sq_le_exp_mul_of_isCoulombHeatSolutionOn hu le_rfl hT0.le le_rfl
    rw [hu0, norm_zero, zero_pow two_ne_zero, mul_zero] at hle
    have huT : u T = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    rw [setIntegral_sq_eq_zero_of_eq_zero Subset.rfl huT]
    have hN := le_trans zero_le_one (one_le_convexConstantN hn k)
    refine mul_nonneg (mul_nonneg two_pos.le (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ sq_nonneg _) α))
      (Real.rpow_nonneg (mul_nonneg (mul_nonneg hN (Real.exp_pos _).le)
        (integral_nonneg fun _ ↦ sq_nonneg _)) (1 - α))
  · have hne_T : u T ≠ 0 :=
      ne_zero_of_isCoulombHeatSolutionOn_initial_ne_zero hΩ hu hu0 ⟨hT0.le, le_rfl⟩
    have hdiam : 2 * r ≤ RΩ := two_mul_le_diam_of_ball_subset hn hΩ hr hball
    have hRΩ_pos : 0 < RΩ := by linarith
    have h4r_le : 4 * r ^ 2 ≤ RΩ ^ 2 := by nlinarith
    have hμ : 0 < hardyMuStar n := hardyMuStar_pos hn
    have hnorm0_pos : 0 < ‖u 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    have hnormT_pos : 0 < ‖u T‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne_T)
    have hfwd := norm_sq_le_exp_mul_of_isCoulombHeatSolutionOn hu le_rfl hT0.le le_rfl
    have hexp_fwd : Real.exp (k ^ 2 / hardyMuStar n * (T - 0)) ≤ Real.exp (4 * k ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      calc k ^ 2 / hardyMuStar n * (T - 0)
          ≤ (4 * k ^ 2) * 1 :=
            mul_le_mul (sq_div_hardyMuStar_le hn k) (by linarith) (by linarith) (by positivity)
        _ = 4 * k ^ 2 := mul_one _
    have hlog_lb : -(4 * k ^ 2) ≤ Real.log (‖u 0‖ ^ 2 / ‖u T‖ ^ 2) := by
      have h1 : ‖u T‖ ^ 2 ≤ Real.exp (4 * k ^ 2) * ‖u 0‖ ^ 2 :=
        hfwd.trans (mul_le_mul_of_nonneg_right hexp_fwd hnorm0_pos.le)
      have h2 : Real.exp (-(4 * k ^ 2)) ≤ ‖u 0‖ ^ 2 / ‖u T‖ ^ 2 := by
        rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) hnormT_pos]
        linarith
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h2
    let D : ℝ := Real.log (‖u 0‖ ^ 2 / ‖u T‖ ^ 2) + convexConstantC n RΩ k T
    have hCk_pos : 0 < MeasureTheory.improvedHardyConst (2 * |k|) 1 :=
      MeasureTheory.improvedHardyConst_pos (by positivity) ⟨zero_lt_one, one_lt_two⟩
    have hD_lb : RΩ ^ 2 / (2 * T) + 1 ≤ D := by
      dsimp only [D]
      rw [convexConstantC_apply, convexConstantK_apply]
      nlinarith [Nat.cast_nonneg (α := ℝ) n, div_nonneg (sq_nonneg k) hμ.le]
    have hD_pos : 0 < D := by
      have : 0 ≤ RΩ ^ 2 / (2 * T) := by positivity
      linarith
    let lam₀ : ℝ := (r ^ 2 / 128) * Real.exp (-(k ^ 2 / hardyMuStar n)) / D
    have hlam₀_pos : 0 < lam₀ := by positivity
    have hlam₀_le : lam₀ ≤ T := by
      have hexp_le : Real.exp (-(k ^ 2 / hardyMuStar n)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have h2r_le_D : 2 * r ^ 2 / T ≤ D := by
        calc 2 * r ^ 2 / T = (4 * r ^ 2) / (2 * T) := by ring
          _ ≤ RΩ ^ 2 / (2 * T) := div_le_div_of_nonneg_right h4r_le (by positivity)
          _ ≤ D := by linarith
      calc lam₀ ≤ (r ^ 2 / 128) * 1 / (2 * r ^ 2 / T) := by dsimp only [lam₀]; gcongr
        _ = T / 256 := by field_simp [hr.ne', hT0.ne']; ring
        _ ≤ T := by linarith
    have hpei := peiweightestimate hn hΩ hconv hx₀ hlam₀_pos hlam₀_le hT1 hr hball hu
    have hhalf_coef : (64 * lam₀ / r ^ 2) * Real.exp (k ^ 2 / hardyMuStar n) * D = 1 / 2 := by
      dsimp only [lam₀]
      rw [Real.exp_neg]
      field_simp [hr.ne', hD_pos.ne', (Real.exp_pos (k ^ 2 / hardyMuStar n)).ne']
      ring
    rw [hhalf_coef] at hpei
    have hJ_le : ∫ x in (Ω : Set _), (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam₀)) ≤
        2 * ∫ x in ball x₀ r, (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam₀)) := by
      linarith
    have hJ_lb : Real.exp (-RΩ ^ 2 / (4 * lam₀)) * ∫ x in (Ω : Set _), (u T x) ^ 2 ≤
        ∫ x in (Ω : Set _), (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam₀)) := by
      have hi_l := (integrable_sq_on_domain Ω (u T)).const_mul (Real.exp (-RΩ ^ 2 / (4 * lam₀)))
      have hi_r := integrable_sq_mul_exp_domain Ω lam₀ hlam₀_pos.le x₀ (u T)
      rw [← integral_const_mul]
      refine integral_mono_ae hi_l hi_r ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have hdist : ‖x - x₀‖ ≤ RΩ := dist_eq_norm x x₀ ▸ Metric.dist_le_diam_of_mem hΩ hx hx₀
      have hexp : Real.exp (-RΩ ^ 2 / (4 * lam₀)) ≤ Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam₀)) :=
        Real.exp_le_exp.mpr (by gcongr)
      exact (mul_le_mul_of_nonneg_right hexp (sq_nonneg (u T x))).trans_eq (mul_comm _ _)
    have hJr_ub : ∫ x in ball x₀ r, (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam₀)) ≤
        ∫ x in ball x₀ r, (u T x) ^ 2 := by
      have hi_sq : Integrable (fun x ↦ (u T x) ^ 2) (volume.restrict (ball x₀ r)) :=
        (integrable_sq_on_domain Ω (u T)).mono_measure (Measure.restrict_mono hball le_rfl)
      have hi_exp : Integrable (fun x ↦ (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam₀)))
          (volume.restrict (ball x₀ r)) :=
        (integrable_sq_mul_exp_domain Ω lam₀ hlam₀_pos.le x₀ (u T)).mono_measure
          (Measure.restrict_mono hball le_rfl)
      refine integral_mono hi_exp hi_sq fun x ↦ ?_
      have hexp : Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam₀)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity))
      exact mul_le_of_le_one_right (sq_nonneg _) hexp
    have hL2_le : ∫ x in (Ω : Set _), (u T x) ^ 2 ≤
        2 * Real.exp (RΩ ^ 2 / (4 * lam₀)) * ∫ x in ball x₀ r, (u T x) ^ 2 := by
      have h1 : Real.exp (-RΩ ^ 2 / (4 * lam₀)) * ∫ x in (Ω : Set _), (u T x) ^ 2 ≤
          2 * ∫ x in ball x₀ r, (u T x) ^ 2 := hJ_lb.trans (hJ_le.trans (by linarith))
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (RΩ ^ 2 / (4 * lam₀))).le
      calc ∫ x in (Ω : Set _), (u T x) ^ 2
          = (Real.exp (RΩ ^ 2 / (4 * lam₀)) * Real.exp (-RΩ ^ 2 / (4 * lam₀))) *
              ∫ x in (Ω : Set _), (u T x) ^ 2 := by
            rw [neg_div, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (RΩ ^ 2 / (4 * lam₀)) * (2 * ∫ x in ball x₀ r, (u T x) ^ 2) := by
            simpa only [mul_assoc] using h2
        _ = 2 * Real.exp (RΩ ^ 2 / (4 * lam₀)) * ∫ x in ball x₀ r, (u T x) ^ 2 := by ring
    let B : ℝ := (32 * RΩ ^ 2 / r ^ 2) * Real.exp (k ^ 2 / hardyMuStar n)
    let E : ℝ := convexConstantN n k * Real.exp (RΩ ^ 2 / (2 * T)) * ‖u 0‖ ^ 2
    have hB_pos : 0 < B := by positivity
    have hE_pos : 0 < E := mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one
      (one_le_convexConstantN hn k)) (Real.exp_pos _)) hnorm0_pos
    have hED_eq : Real.exp D = E / ‖u T‖ ^ 2 := by
      dsimp only [D, E]
      rw [convexConstantC_apply, convexConstantN_apply, Real.exp_add,
        Real.exp_log (div_pos hnorm0_pos hnormT_pos)]
      have hC_split : RΩ ^ 2 / (2 * T) + convexConstantK k +
            (n : ℝ) / 4 * (1 + k ^ 2 / hardyMuStar n) + n =
          (convexConstantK k + (n : ℝ) / 4 * (1 + k ^ 2 / hardyMuStar n) + n) +
            RΩ ^ 2 / (2 * T) := by ring
      rw [hC_split, Real.exp_add]; ring
    have hexp_pow : Real.exp (RΩ ^ 2 / (4 * lam₀)) = (E / ‖u T‖ ^ 2) ^ B := by
      have harg : RΩ ^ 2 / (4 * lam₀) = D * B := by
        dsimp only [lam₀, B]
        rw [Real.exp_neg]
        field_simp [hr.ne', hD_pos.ne']
        ring
      rw [harg, Real.exp_mul, hED_eq]
    rw [hexp_pow, norm_sq_eq_setIntegral_sq Ω (u T)] at hL2_le
    have hA_pos : 0 < ∫ x in (Ω : Set _), (u T x) ^ 2 := by
      rwa [← norm_sq_eq_setIntegral_sq Ω (u T)]
    have hC_nn : 0 ≤ ∫ x in ball x₀ r, (u T x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hinterp := rpow_interpolation_of_le hA_pos hC_nn hE_pos hB_pos hL2_le
    have hα_eq : α = 1 / (1 + B) := by dsimp only [α, B]; rw [coulombAlpha_apply]
    have hE_eq : E = convexConstantN n k * Real.exp (RΩ ^ 2 / (2 * T)) *
        ∫ x in (Ω : Set _), (u 0 x) ^ 2 := by
      dsimp only [E]; rw [norm_sq_eq_setIntegral_sq Ω (u 0)]
    rw [← hα_eq, hE_eq] at hinterp
    exact hinterp

/-- **Theorem 1 (`Eq. (1.3)`)**: for `3 ≤ n` and `k : ℝ`, there exists
`N = N(k, n) ≥ 1` such that every Coulomb heat solution `u` on any bounded convex domain
`Ω ⊂ ℝⁿ` and `0 < T ≤ 1` satisfies the global interior-ball interpolation estimate `Eq. (1.3)`.
-/
theorem g_t {n : ℕ} (hn : 3 ≤ n) (k : ℝ) :
    ∃ N : ℝ, 1 ≤ N ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin n))},
        IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        ∀ {x₀ : EuclideanSpace ℝ (Fin n)},
          x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
          ∀ {r : ℝ}, 0 < r →
            ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
            ∀ {T : ℝ}, 0 < T → T ≤ 1 →
              ∀ {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))},
                IsCoulombHeatSolutionOn hn Ω k T u →
                ∫ x in (Ω : Set _), (u T x) ^ 2 ≤
                  2 * (∫ x in ball x₀ r, (u T x) ^ 2) ^
                        coulombAlpha n (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))) k r *
                    (N * Real.exp (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2 / (2 * T)) *
                      ∫ x in (Ω : Set _), (u 0 x) ^ 2) ^
                      (1 - coulombAlpha n
                        (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))) k r) :=
  ⟨convexConstantN n k, one_le_convexConstantN hn k,
    fun {_} hΩ hconv {_} hx₀ {_} hr hball {_} hT0 hT1 {_} hu ↦
      g_t_explicit hn hΩ hconv hx₀ hr hball hT0 hT1 hu⟩

/-- Global-solution specialization of **Theorem 1 (`Eq. (1.3)`)** for any
`IsCoulombHeatSolution hn Ω k u` and `0 < T ≤ 1`. -/
theorem g_t_global {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {r : ℝ} (hr : 0 < r) (hball : ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolution hn Ω k u) :
    ∫ x in (Ω : Set _), (u T x) ^ 2 ≤
      2 * (∫ x in ball x₀ r, (u T x) ^ 2) ^
            coulombAlpha n (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))) k r *
        (convexConstantN n k *
          Real.exp (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2 / (2 * T)) *
          ∫ x in (Ω : Set _), (u 0 x) ^ 2) ^
          (1 - coulombAlpha n (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))) k r) :=
  g_t_explicit hn hΩ hconv hx₀ hr hball hT0 hT1 (hu.on hT0)

end Theorem1

/-! ### Remark 2 Consequences: Interior-Ball UCP, Positivity, and Super-Exponential Vanishing -/

section Remark2

private lemma isCoulombHeatSolutionOn_pos_T {n : ℕ} {hn : 3 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {k T : ℝ}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u) : 0 < T :=
  ((MeasureTheory.isWeakDirichletHeatEvolution_iff Ω T _ u).1
    ((MeasureTheory.isPerturbedDirichletHeatOn_iff Ω _ T u).1
      ((isCoulombHeatSolutionOn_iff hn Ω k T u).1 hu))).1

/-- **Remark 2 (interior-ball unique continuation)**: if `u` is a Coulomb heat solution on a
bounded convex domain `Ω ⊂ ℝⁿ` (`3 ≤ n`) for `0 < T ≤ 1` and `∫_{B_r(x₀)} (u T)² = 0` on some
ball `B_r(x₀) ⊆ Ω`, then `u t = 0` for all `t ∈ [0, T]`. -/
theorem eq_zero_of_isCoulombHeatSolutionOn_integral_ball_eq_zero {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {r : ℝ} (hr : 0 < r) (hball : ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k T : ℝ} (hT1 : T ≤ 1)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u)
    (hzero : ∫ x in ball x₀ r, (u T x) ^ 2 = 0) :
    ∀ t ∈ Icc 0 T, u t = 0 := by
  have hT0 : 0 < T := isCoulombHeatSolutionOn_pos_T hu
  have hgt := g_t_explicit hn hΩ hconv hx₀ hr hball hT0 hT1 hu
  have hdiam : 0 < Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    lt_of_lt_of_le (by positivity) (two_mul_le_diam_of_ball_subset hn hΩ hr hball)
  have hα := coulombAlpha_mem_Ioo n hdiam hr k
  rw [hzero, Real.zero_rpow hα.1.ne', mul_zero, zero_mul] at hgt
  rw [← norm_sq_eq_setIntegral_sq Ω (u T)] at hgt
  have huT : u T = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hgt (sq_nonneg _)))
  obtain ⟨_, _, _, _, _, _, _, _, _, hback⟩ := isCoulombHeatSolutionOn_smoothing_and_bounds hΩ hu
  exact hback huT

/-- **Remark 2 (a.e. ball-vanishing unique continuation)**: if `(u T) = 0` almost everywhere on
an interior ball `B_r(x₀) ⊆ Ω`, then `u t = 0` for all `t ∈ [0, T]`. -/
theorem eq_zero_of_isCoulombHeatSolutionOn_ae_zero_ball {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {r : ℝ} (hr : 0 < r) (hball : ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k T : ℝ} (hT1 : T ≤ 1)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u)
    (hzero : u T =ᵐ[volume.restrict (ball x₀ r)] 0) :
    ∀ t ∈ Icc 0 T, u t = 0 := by
  refine eq_zero_of_isCoulombHeatSolutionOn_integral_ball_eq_zero hn hΩ hconv hx₀ hr hball hT1 hu
    (integral_eq_zero_of_ae ?_)
  filter_upwards [hzero] with x hx
  simp [hx]

/-- **Remark 2 (interior-ball positivity)**: if `u 0 ≠ 0`, then `∫_{B_r(x₀)} (u T)² > 0` on
every interior ball `B_r(x₀) ⊆ Ω` at any time `0 < T ≤ 1`. -/
theorem setIntegral_ball_pos_of_initial_ne_zero {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {r : ℝ} (hr : 0 < r) (hball : ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k T : ℝ} (hT1 : T ≤ 1)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u) (hu0 : u 0 ≠ 0) :
    0 < ∫ x in ball x₀ r, (u T x) ^ 2 := by
  have hT0 : 0 < T := isCoulombHeatSolutionOn_pos_T hu
  have hnn : 0 ≤ ∫ x in ball x₀ r, (u T x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnn fun heq ↦ ?_
  exact hu0 (eq_zero_of_isCoulombHeatSolutionOn_integral_ball_eq_zero hn hΩ hconv hx₀ hr hball
    hT1 hu heq.symm 0 ⟨le_rfl, hT0.le⟩)

/-- **Remark 2 (space-like strong unique continuation via super-exponential decay)**: if `u` is a
Coulomb heat solution on a bounded convex domain `Ω ⊂ ℝⁿ` (`3 ≤ n`) for `0 < T ≤ 1` and at
`x₀ ∈ Ω` satisfies `∫_{B_r(x₀)} (u T)² ≤ exp (-M / r²)` for arbitrarily large `M > 0`, then
`u t = 0` for all `t ∈ [0, T]`. -/
theorem eq_zero_of_isCoulombHeatSolutionOn_superexp_decay {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k T : ℝ} (hT1 : T ≤ 1)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u)
    (hdecay : ∀ M : ℝ, 0 < M → ∃ r : ℝ, 0 < r ∧
      ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∫ x in ball x₀ r, (u T x) ^ 2 ≤ Real.exp (-M / r ^ 2)) :
    ∀ t ∈ Icc 0 T, u t = 0 := by
  have hT0 : 0 < T := isCoulombHeatSolutionOn_pos_T hu
  obtain ⟨_, _, _, _, _, _, _, _, _, hback⟩ := isCoulombHeatSolutionOn_smoothing_and_bounds hΩ hu
  by_cases hu0 : u 0 = 0
  · have hle := norm_sq_le_exp_mul_of_isCoulombHeatSolutionOn hu le_rfl hT0.le le_rfl
    rw [hu0, norm_zero, zero_pow two_ne_zero, mul_zero] at hle
    exact hback (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))))
  · exfalso
    have hne_T : u T ≠ 0 :=
      ne_zero_of_isCoulombHeatSolutionOn_initial_ne_zero hΩ hu hu0 ⟨hT0.le, le_rfl⟩
    let RΩ : ℝ := Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))
    let A : ℝ := ∫ x in (Ω : Set _), (u T x) ^ 2
    have hA_pos : 0 < A := by
      dsimp only [A]; rw [← norm_sq_eq_setIntegral_sq Ω (u T)]
      exact sq_pos_of_pos (norm_pos_iff.mpr hne_T)
    let E : ℝ := convexConstantN n k * Real.exp (RΩ ^ 2 / (2 * T)) *
      ∫ x in (Ω : Set _), (u 0 x) ^ 2
    have hE_pos : 0 < E := by
      dsimp only [E]
      rw [← norm_sq_eq_setIntegral_sq Ω (u 0)]
      exact mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one (one_le_convexConstantN hn k))
        (Real.exp_pos _)) (sq_pos_of_pos (norm_pos_iff.mpr hu0))
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
    have hRΩ_pos : 0 < RΩ :=
      lt_of_lt_of_le (by positivity) (two_mul_le_diam_of_ball_subset hn hΩ hδ_pos hδ_sub)
    have hμ : 0 < hardyMuStar n := hardyMuStar_pos hn
    let C₀ : ℝ := 32 * RΩ ^ 2 * Real.exp (k ^ 2 / hardyMuStar n)
    have hC₀_pos : 0 < C₀ := by positivity
    let K : ℝ := max E 1
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right E 1)
    let M : ℝ := max 1 (2 * C₀ * Real.log (4 * K / A))
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨r, hr, hball, hdec⟩ := hdecay M hM_pos
    have hgt := g_t_explicit hn hΩ hconv hx₀ hr hball hT0 hT1 hu
    have h2r : 2 * r ≤ RΩ := two_mul_le_diam_of_ball_subset hn hΩ hr hball
    have hr2_le : r ^ 2 ≤ C₀ := by
      have h1 : r ^ 2 ≤ RΩ ^ 2 := by nlinarith
      have hexp_ge : 1 ≤ Real.exp (k ^ 2 / hardyMuStar n) := Real.one_le_exp (by positivity)
      dsimp only [C₀]; nlinarith
    let α : ℝ := coulombAlpha n RΩ k r
    have hα_mem := coulombAlpha_mem_Ioo n hRΩ_pos hr k
    have hα_lb : r ^ 2 / (2 * C₀) ≤ α := by
      dsimp only [α, C₀]
      rw [coulombAlpha_apply]
      have h1 : 1 + (32 * RΩ ^ 2 / r ^ 2) * Real.exp (k ^ 2 / hardyMuStar n) =
          (r ^ 2 + C₀) / r ^ 2 := by
        dsimp only [C₀]; field_simp [hr.ne']
      rw [h1, one_div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg r]
    have hball_pow : (∫ x in ball x₀ r, (u T x) ^ 2) ^ α ≤ Real.exp (-M / (2 * C₀)) := by
      have h1 : (∫ x in ball x₀ r, (u T x) ^ 2) ^ α ≤ (Real.exp (-M / r ^ 2)) ^ α :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hdec hα_mem.1.le
      rw [← Real.exp_mul] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hneg : (-M / r ^ 2) * α = -(M * (α / r ^ 2)) := by ring
      have h2 : 1 / (2 * C₀) ≤ α / r ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hα_mul : r ^ 2 ≤ α * (2 * C₀) := (div_le_iff₀ (by positivity)).mp hα_lb
        linarith
      have h3 : M * (1 / (2 * C₀)) ≤ M * (α / r ^ 2) := mul_le_mul_of_nonneg_left h2 hM_pos.le
      rw [hneg]
      linarith [show -M / (2 * C₀) = -(M * (1 / (2 * C₀))) by ring]
    have hE_pow : E ^ (1 - α) ≤ K := by
      have h1m : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα_mem.2], by linarith [hα_mem.1]⟩
      calc E ^ (1 - α) ≤ K ^ (1 - α) :=
            Real.rpow_le_rpow hE_pos.le (le_max_left E 1) h1m.1.le
        _ ≤ K ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (le_max_right E 1) h1m.2.le
        _ = K := Real.rpow_one K
    have hexp_M : Real.exp (-M / (2 * C₀)) ≤ A / (4 * K) := by
      have h1 : 2 * C₀ * Real.log (4 * K / A) ≤ M := le_max_right _ _
      have h2 : -M / (2 * C₀) ≤ -Real.log (4 * K / A) := by
        rw [neg_div, neg_le_neg_iff]
        exact (le_div_iff₀' (by positivity)).mpr h1
      calc Real.exp (-M / (2 * C₀)) ≤ Real.exp (-Real.log (4 * K / A)) :=
            Real.exp_le_exp.mpr h2
        _ = (Real.exp (Real.log (4 * K / A)))⁻¹ := Real.exp_neg _
        _ = (4 * K / A)⁻¹ := by rw [Real.exp_log (by positivity)]
        _ = A / (4 * K) := by rw [inv_div]
    have hA_le : A ≤ 2 * (A / (4 * K)) * K := by
      have h1 : A ≤ 2 * (∫ x in ball x₀ r, (u T x) ^ 2) ^ α * E ^ (1 - α) := by
        simpa only [A, RΩ, α, E] using hgt
      have h2 : 2 * (∫ x in ball x₀ r, (u T x) ^ 2) ^ α * E ^ (1 - α) ≤
          2 * Real.exp (-M / (2 * C₀)) * K :=
        mul_le_mul (mul_le_mul_of_nonneg_left hball_pow two_pos.le) hE_pow
          (Real.rpow_nonneg hE_pos.le _) (by positivity)
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_M two_pos.le) hK_pos.le))
    have hA_half : 2 * (A / (4 * K)) * K = A / 2 := by field_simp [hK_pos.ne']; ring
    linarith

end Remark2

end Papers.arxiv_1707_07744

end
