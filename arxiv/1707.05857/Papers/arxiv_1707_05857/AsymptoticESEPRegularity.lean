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
public import Papers.arxiv_1707_05857.AsymptoticESEPSeam

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Seam Regularity for the Epsilon-Skew Normal (`ESN`) Family

This module proves `isSeamRegularFamily_esn`, establishing `IsSeamRegularFamily` across the
location seam `d_seam(x) = |x - θ₀|` for `ESN(θ₀, σ₀, ε₀) = ESEP(θ₀, σ₀, ε₀, 2)`
(`arXiv:1707.05857v1`, Section 4.1, lines 488–491).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators

namespace Papers.arxiv_1707_05857

private lemma partialDeriv₁_sub_open {p : ℕ} {U : Set (EuclideanSpace ℝ (Fin p))} (hU : IsOpen U)
    {f₁ f₂ : EuclideanSpace ℝ (Fin p) → ℝ} (hf₁ : ContDiffOn ℝ 1 f₁ U)
    (hf₂ : ContDiffOn ℝ 1 f₂ U) (m : Fin p) {z : EuclideanSpace ℝ (Fin p)} (hz : z ∈ U) :
    partialDeriv₁ (fun w ↦ f₁ w - f₂ w) m z = partialDeriv₁ f₁ m z - partialDeriv₁ f₂ m z := by
  have h1' := ((hf₁.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  have h2' := ((hf₂.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  rw [partialDeriv₁_apply]
  change (fderiv ℝ (f₁ - f₂) z) (coordBasis m) = _
  rw [(h1'.sub h2').fderiv]
  simp [partialDeriv₁_apply]

private lemma partialDeriv₁_neg_open {p : ℕ} {U : Set (EuclideanSpace ℝ (Fin p))} (hU : IsOpen U)
    {f₁ : EuclideanSpace ℝ (Fin p) → ℝ} (hf₁ : ContDiffOn ℝ 1 f₁ U) (m : Fin p)
    {z : EuclideanSpace ℝ (Fin p)} (hz : z ∈ U) :
    partialDeriv₁ (fun w ↦ -f₁ w) m z = -partialDeriv₁ f₁ m z := by
  have h1' := ((hf₁.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  rw [partialDeriv₁_apply]
  change (fderiv ℝ (-f₁) z) (coordBasis m) = _
  rw [h1'.neg.fderiv]
  simp [partialDeriv₁_apply]

private lemma partialDeriv₃_congr_of_eqOn {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    {g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ} (heq : EqOn g₁ g₂ U) (j k l : Fin 3)
    {τ : EuclideanSpace ℝ (Fin 3)} (hτ : τ ∈ U) :
    partialDeriv₃ g₁ j k l τ = partialDeriv₃ g₂ j k l τ := by
  have hev2 : partialDeriv₂ g₁ j k =ᶠ[𝓝 τ] partialDeriv₂ g₂ j k := by
    filter_upwards [hU.mem_nhds hτ] with z hz
    have hev1 : partialDeriv₁ g₁ j =ᶠ[𝓝 z] partialDeriv₁ g₂ j := by
      filter_upwards [hU.mem_nhds hz] with w hw
      have hev0 : g₁ =ᶠ[𝓝 w] g₂ := Filter.eventuallyEq_of_mem (hU.mem_nhds hw) heq
      rw [partialDeriv₁_apply, partialDeriv₁_apply, hev0.fderiv_eq]
    rw [partialDeriv₂_apply, partialDeriv₂_apply, hev1.fderiv_eq]
  rw [partialDeriv₃_apply, partialDeriv₃_apply, hev2.fderiv_eq]

private lemma partialDeriv₃_mul_left_sq {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (x : ℝ) {H : EuclideanSpace ℝ (Fin 3) → ℝ} (hH : ContDiffOn ℝ 3 H U) (j k l : Fin 3)
    {τ : EuclideanSpace ℝ (Fin 3)} (hτ : τ ∈ U) :
    let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ (x - z 0) ^ 2
    partialDeriv₃ (fun z ↦ ψ z * H z) j k l τ =
      partialDeriv₂ ψ j k τ * partialDeriv₁ H l τ +
        partialDeriv₂ ψ j l τ * partialDeriv₁ H k τ +
        partialDeriv₁ ψ j τ * partialDeriv₂ H k l τ +
        partialDeriv₂ ψ k l τ * partialDeriv₁ H j τ +
        partialDeriv₁ ψ k τ * partialDeriv₂ H j l τ +
        partialDeriv₁ ψ l τ * partialDeriv₂ H j k τ +
        ψ τ * partialDeriv₃ H j k l τ := by
  intro ψ
  have hψ : ContDiffOn ℝ 3 ψ U :=
    ((contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).pow 2).contDiffOn
  have hp1_ψ (m : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :
      partialDeriv₁ ψ m z = if m = 0 then -2 * (x - z 0) else 0 := by
    have hd : HasFDerivAt ψ
        ((-2 * (x - z 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) z := by
      have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ x - w 0)
          (-EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_sub x
      refine (h0.pow 2).congr_fderiv ?_
      ext v; simp
    rw [partialDeriv₁_apply, hd.fderiv]; fin_cases m <;> simp
  have hp2_ψ (m n : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :
      partialDeriv₂ ψ m n z = if m = 0 ∧ n = 0 then 2 else 0 := by
    by_cases hm : m = 0
    · subst hm
      have hp1_fn : partialDeriv₁ ψ 0 = fun w ↦ -2 * (x - w 0) :=
        funext fun w ↦ by simpa using hp1_ψ 0 w
      have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ -2 * (x - w 0))
          ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) z := by
        have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ x - w 0)
            (-EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) z :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_sub x
        refine (h0.const_mul (-2 : ℝ)).congr_fderiv ?_
        ext v; simp
      rw [partialDeriv₂_apply, hp1_fn, hd.fderiv]; fin_cases n <;> simp
    · have hp1_fn : partialDeriv₁ ψ m = fun _ ↦ (0 : ℝ) :=
        funext fun w ↦ by rw [hp1_ψ m w]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hm
      rw [partialDeriv₂_apply, hp1_fn, fderiv_const_apply]; simp [hm]
  have hp3_ψ (z : EuclideanSpace ℝ (Fin 3)) : partialDeriv₃ ψ j k l z = 0 := by
    have hp2_fn : partialDeriv₂ ψ j k = fun _ ↦ if j = 0 ∧ k = 0 then (2 : ℝ) else 0 :=
      funext (hp2_ψ j k)
    rw [partialDeriv₃_apply, hp2_fn, fderiv_const_apply, zero_apply]
  have hp1_prod {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ} (hf₁ : ContDiffOn ℝ 1 f₁ U)
      (hf₂ : ContDiffOn ℝ 1 f₂ U) (m : Fin 3) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ U) :
      partialDeriv₁ (fun w ↦ f₁ w * f₂ w) m z =
        partialDeriv₁ f₁ m z * f₂ z + f₁ z * partialDeriv₁ f₂ m z := by
    have h1 := ((hf₁.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
    have h2 := ((hf₂.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
    have hm : HasFDerivAt (fun w ↦ f₁ w * f₂ w)
        (f₁ z • fderiv ℝ f₂ z + f₂ z • fderiv ℝ f₁ z) z := h1.mul h2
    rw [partialDeriv₁_apply, hm.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ← partialDeriv₁_apply]
    ring
  have hψ1 (m : Fin 3) : ContDiffOn ℝ 2 (partialDeriv₁ ψ m) U :=
    (ContinuousLinearMap.apply ℝ ℝ (coordBasis m)).contDiff.comp_contDiffOn
      (hψ.fderiv_of_isOpen hU (by norm_num))
  have hH1 (m : Fin 3) : ContDiffOn ℝ 2 (partialDeriv₁ H m) U :=
    (ContinuousLinearMap.apply ℝ ℝ (coordBasis m)).contDiff.comp_contDiffOn
      (hH.fderiv_of_isOpen hU (by norm_num))
  have hψ2 (m n : Fin 3) : ContDiffOn ℝ 1 (partialDeriv₂ ψ m n) U :=
    (ContinuousLinearMap.apply ℝ ℝ (coordBasis n)).contDiff.comp_contDiffOn
      ((hψ1 m).fderiv_of_isOpen hU (by norm_num))
  have hH2 (m n : Fin 3) : ContDiffOn ℝ 1 (partialDeriv₂ H m n) U :=
    (ContinuousLinearMap.apply ℝ ℝ (coordBasis n)).contDiff.comp_contDiffOn
      ((hH1 m).fderiv_of_isOpen hU (by norm_num))
  have hp2_prod {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ} (hf₁ : ContDiffOn ℝ 2 f₁ U)
      (hf₂ : ContDiffOn ℝ 2 f₂ U) (m n : Fin 3) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ U) :
      partialDeriv₂ (fun w ↦ f₁ w * f₂ w) m n z =
        partialDeriv₂ f₁ m n z * f₂ z + partialDeriv₁ f₁ m z * partialDeriv₁ f₂ n z +
        partialDeriv₁ f₁ n z * partialDeriv₁ f₂ m z + f₁ z * partialDeriv₂ f₂ m n z := by
    have h1a : ContDiffOn ℝ 1 (partialDeriv₁ f₁ m) U :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis m)).contDiff.comp_contDiffOn
        (hf₁.fderiv_of_isOpen hU (by norm_num))
    have h2a : ContDiffOn ℝ 1 (partialDeriv₁ f₂ m) U :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis m)).contDiff.comp_contDiffOn
        (hf₂.fderiv_of_isOpen hU (by norm_num))
    have hev : partialDeriv₁ (fun w ↦ f₁ w * f₂ w) m =ᶠ[𝓝 z]
        fun w ↦ partialDeriv₁ f₁ m w * f₂ w + f₁ w * partialDeriv₁ f₂ m w :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hz) fun w hw ↦
        hp1_prod (hf₁.of_le (by norm_num)) (hf₂.of_le (by norm_num)) m hw
    have ha := ((h1a.mul (hf₂.of_le (by norm_num))).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hz) |>.hasFDerivAt
    have hb := (((hf₁.of_le (by norm_num)).mul h2a).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hz) |>.hasFDerivAt
    have hab : HasFDerivAt (fun w ↦ partialDeriv₁ f₁ m w * f₂ w + f₁ w * partialDeriv₁ f₂ m w)
        (fderiv ℝ (fun x ↦ partialDeriv₁ f₁ m x * f₂ x) z +
          fderiv ℝ (fun x ↦ f₁ x * partialDeriv₁ f₂ m x) z) z := ha.add hb
    rw [partialDeriv₂_apply, hev.fderiv_eq, hab.fderiv]
    simp only [add_apply, ← partialDeriv₁_apply]
    rw [hp1_prod h1a (hf₂.of_le (by norm_num)) n hz,
      hp1_prod (hf₁.of_le (by norm_num)) h2a n hz]
    change partialDeriv₂ f₁ m n z * f₂ z + partialDeriv₁ f₁ m z * partialDeriv₁ f₂ n z +
      (partialDeriv₁ f₁ n z * partialDeriv₁ f₂ m z + f₁ z * partialDeriv₂ f₂ m n z) = _
    ring
  have hev2 : partialDeriv₂ (fun w ↦ ψ w * H w) j k =ᶠ[𝓝 τ]
      fun z ↦ partialDeriv₂ ψ j k z * H z + partialDeriv₁ ψ j z * partialDeriv₁ H k z +
        partialDeriv₁ ψ k z * partialDeriv₁ H j z + ψ z * partialDeriv₂ H j k z :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hτ) fun z hz ↦
      hp2_prod (hψ.of_le (by norm_num)) (hH.of_le (by norm_num)) j k hz
  have h1 := ((hψ2 j k).mul (hH.of_le (by norm_num))).differentiableOn one_ne_zero
    |>.differentiableAt (hU.mem_nhds hτ) |>.hasFDerivAt
  have h2 := ((hψ1 j).mul (hH1 k)).differentiableOn two_ne_zero |>.differentiableAt
    (hU.mem_nhds hτ) |>.hasFDerivAt
  have h3 := ((hψ1 k).mul (hH1 j)).differentiableOn two_ne_zero |>.differentiableAt
    (hU.mem_nhds hτ) |>.hasFDerivAt
  have h4 := ((hψ.of_le (by norm_num)).mul (hH2 j k)).differentiableOn one_ne_zero
    |>.differentiableAt (hU.mem_nhds hτ) |>.hasFDerivAt
  have h1234 : HasFDerivAt
      (fun z ↦ partialDeriv₂ ψ j k z * H z + partialDeriv₁ ψ j z * partialDeriv₁ H k z +
        partialDeriv₁ ψ k z * partialDeriv₁ H j z + ψ z * partialDeriv₂ H j k z)
      (((fderiv ℝ (fun z ↦ partialDeriv₂ ψ j k z * H z) τ +
          fderiv ℝ (fun z ↦ partialDeriv₁ ψ j z * partialDeriv₁ H k z) τ) +
          fderiv ℝ (fun z ↦ partialDeriv₁ ψ k z * partialDeriv₁ H j z) τ) +
          fderiv ℝ (fun z ↦ ψ z * partialDeriv₂ H j k z) τ) τ :=
    ((h1.add h2).add h3).add h4
  rw [partialDeriv₃_apply, hev2.fderiv_eq, h1234.fderiv]
  simp only [add_apply, ← partialDeriv₁_apply]
  rw [hp1_prod (hψ2 j k) (hH.of_le (by norm_num)) l hτ,
    hp1_prod ((hψ1 j).of_le (by norm_num)) ((hH1 k).of_le (by norm_num)) l hτ,
    hp1_prod ((hψ1 k).of_le (by norm_num)) ((hH1 j).of_le (by norm_num)) l hτ,
    hp1_prod (hψ.of_le (by norm_num)) (hH2 j k) l hτ]
  have hp30 : partialDeriv₁ (partialDeriv₂ ψ j k) l τ = 0 := by
    simpa [partialDeriv₃_apply, partialDeriv₁_apply] using hp3_ψ τ
  rw [hp30]
  change (0 * H τ + partialDeriv₂ ψ j k τ * partialDeriv₁ H l τ) +
    (partialDeriv₂ ψ j l τ * partialDeriv₁ H k τ +
      partialDeriv₁ ψ j τ * partialDeriv₂ H k l τ) +
    (partialDeriv₂ ψ k l τ * partialDeriv₁ H j τ +
      partialDeriv₁ ψ k τ * partialDeriv₂ H j l τ) +
    (partialDeriv₁ ψ l τ * partialDeriv₂ H j k τ + ψ τ * partialDeriv₃ H j k l τ) = _
  ring

private lemma euclidean_norm_le_sum_abs {p : ℕ} (w : EuclideanSpace ℝ (Fin p)) :
    ‖w‖ ≤ ∑ j : Fin p, |w j| := by
  have hw : w = ∑ j : Fin p, w j • coordBasis j := by ext k; simp [Finset.sum_apply]
  calc
    ‖w‖ = ‖∑ j : Fin p, w j • coordBasis j‖ := by conv_lhs => rw [hw]
    _ ≤ ∑ j : Fin p, ‖w j • coordBasis j‖ := norm_sum_le _ _
    _ = ∑ j : Fin p, |w j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, coordBasis_def, PiLp.norm_single, norm_one, mul_one]

private lemma esn_third_deriv_log_le {θ₀ σ₀ ε₀ r₀ Cφ : ℝ} (hr₀ : 0 < r₀) (hCφ_nn : 0 ≤ Cφ)
    (hK_sub : closedBall (toLp 2 ![θ₀, σ₀, ε₀]) (2 * r₀) ⊆ esepParamSpace)
    (hφ_cd : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ContDiffOn ℝ 3 (fun τ : EuclideanSpace ℝ (Fin 3) ↦
        (1 - sgn * τ 2) ^ (-2 : ℤ) * (τ 1) ^ (-2 : ℤ) / 2) esepParamSpace)
    (hlog_cd : ContDiffOn ℝ 3 (fun τ : EuclideanSpace ℝ (Fin 3) ↦ Real.log (τ 1))
      esepParamSpace)
    (hCφ : ∀ sgn ∈ ({1, -1} : Set ℝ),
      ∀ τ ∈ closedBall (toLp 2 ![θ₀, σ₀, ε₀]) (2 * r₀), ∀ j k l : Fin 3,
        |(1 - sgn * τ 2) ^ (-2 : ℤ) * (τ 1) ^ (-2 : ℤ) / 2| ≤ Cφ ∧
        |partialDeriv₁ (fun z : EuclideanSpace ℝ (Fin 3) ↦
          (1 - sgn * z 2) ^ (-2 : ℤ) * (z 1) ^ (-2 : ℤ) / 2) j τ| ≤ Cφ ∧
        |partialDeriv₂ (fun z : EuclideanSpace ℝ (Fin 3) ↦
          (1 - sgn * z 2) ^ (-2 : ℤ) * (z 1) ^ (-2 : ℤ) / 2) j k τ| ≤ Cφ ∧
        |partialDeriv₃ (fun z : EuclideanSpace ℝ (Fin 3) ↦
          (1 - sgn * z 2) ^ (-2 : ℤ) * (z 1) ^ (-2 : ℤ) / 2) j k l τ| ≤ Cφ ∧
        |partialDeriv₃ (fun z ↦ Real.log (z 1)) j k l τ| ≤ Cφ)
    (x : ℝ) {τ : EuclideanSpace ℝ (Fin 3)}
    (hτ : τ ∈ ball (toLp 2 ![θ₀, σ₀, ε₀]) (2 * r₀) ∩ {z | z 0 ≠ x})
    (j k l : Fin 3) :
    |partialDeriv₃ (fun z ↦ Real.log (esepParamDensity 2 z x)) j k l τ| ≤
      (Cφ + Cφ * ((2 + 2 * (2 * r₀) ^ 2) + 3 * (2 + 4 * r₀) + 3 * 2)) * (1 + |x - θ₀| ^ 2) := by
  let τ₀ : EuclideanSpace ℝ (Fin 3) := toLp 2 ![θ₀, σ₀, ε₀]
  let ω : Set (EuclideanSpace ℝ (Fin 3)) := ball τ₀ (2 * r₀)
  let K : Set (EuclideanSpace ℝ (Fin 3)) := closedBall τ₀ (2 * r₀)
  have hω_sub : ω ⊆ esepParamSpace := ball_subset_closedBall.trans hK_sub
  let φ (sgn : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
    (1 - sgn * z 2) ^ (-2 : ℤ) * (z 1) ^ (-2 : ℤ) / 2
  let sgn : ℝ := Real.sign (x - τ 0)
  have hsgn_mem : sgn ∈ ({1, -1} : Set ℝ) := by
    dsimp [sgn]
    rcases (sub_ne_zero.mpr (Ne.symm hτ.2)).lt_or_gt with hneg | hpos
    · right; exact Real.sign_of_neg hneg
    · left; exact Real.sign_of_pos hpos
  have hsgn_lin : sgn = 1 ∨ sgn = -1 := by simpa using hsgn_mem
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    {τ' | 0 < τ' 1 ∧ τ' 2 ∈ Ioo (-1) 1 ∧ 0 < sgn * (x - τ' 0)}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).inter
      ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).inter
        (isOpen_lt continuous_const (continuous_const.mul
          (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous))))
  have hτ_U : τ ∈ U := by
    refine ⟨(hω_sub hτ.1).1, (hω_sub hτ.1).2, ?_⟩
    dsimp [sgn]
    rcases (sub_ne_zero.mpr (Ne.symm hτ.2)).lt_or_gt with hneg | hpos
    · rw [Real.sign_of_neg hneg]; linarith
    · rw [Real.sign_of_pos hpos]; linarith
  have hU_sub : U ⊆ esepParamSpace := fun _ h ↦ ⟨h.1, h.2.1⟩
  let C0 : ℝ := Real.log ((2 : ℝ) / ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma (2 : ℝ)⁻¹))
  let ψ (τ' : EuclideanSpace ℝ (Fin 3)) : ℝ := (x - τ' 0) ^ 2
  let g (τ' : EuclideanSpace ℝ (Fin 3)) : ℝ := C0 - Real.log (τ' 1) - ψ τ' * φ sgn τ'
  have heq_on : EqOn (fun τ' ↦ Real.log (esepParamDensity 2 τ' x)) g U := fun τ' hτ' ↦ by
    dsimp only
    rw [log_esepParamDensity_eq two_pos ⟨hτ'.1, hτ'.2.1⟩, esepSingleLogLik_def]
    have hG_pos : 0 < Real.Gamma (2 : ℝ)⁻¹ := Real.Gamma_pos_of_pos (by norm_num)
    have hc_pos : 0 < (2 : ℝ) / ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma (2 : ℝ)⁻¹) := by positivity
    have hlog_eq : Real.log ((2 : ℝ) / ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma (2 : ℝ)⁻¹ * τ' 1)) =
        C0 - Real.log (τ' 1) := by
      rw [← Real.log_div hc_pos.ne' hτ'.1.ne']; congr 1; dsimp [C0]; rw [div_div]
    have hsgn_eq : Real.sign (x - τ' 0) = sgn := by
      have hpos : 0 < sgn * (x - τ' 0) := hτ'.2.2
      rcases hsgn_lin with h1 | h2
      · rw [h1] at hpos ⊢; exact Real.sign_of_pos (by linarith)
      · rw [h2] at hpos ⊢; exact Real.sign_of_neg (by linarith)
    have hskew : skewScaleFactor (τ' 2) (x - τ' 0) = 1 - sgn * τ' 2 := by
      rw [skewScaleFactor_def, hsgn_eq, mul_comm]
    have hs_pos : 0 < 1 - sgn * τ' 2 := by
      rw [← hskew]; exact skewScaleFactor_pos hτ'.2.1 (x - τ' 0)
    have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    have hpow2 : |x - τ' 0| ^ (2 : ℝ) / (√2 * skewScaleFactor (τ' 2) (x - τ' 0) * τ' 1) ^ (2 : ℝ) =
        ψ τ' * φ sgn τ' := by
      rw [Real.rpow_two, Real.rpow_two, sq_abs, hskew]
      dsimp [ψ, φ]
      rw [_root_.zpow_neg, _root_.zpow_neg, zpow_two, zpow_two, sq, sq]
      field_simp [hs_pos.ne', hτ'.1.ne']; rw [hsq2]
    rw [hlog_eq, hpow2]
  have hp3_eq : partialDeriv₃ (fun τ' ↦ Real.log (esepParamDensity 2 τ' x)) j k l τ =
      partialDeriv₃ g j k l τ :=
    partialDeriv₃_congr_of_eqOn hU_open heq_on j k l hτ_U
  have hψ_cd : ContDiffOn ℝ 3 ψ U :=
    ((contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).pow 2).contDiffOn
  have hlog_U : ContDiffOn ℝ 3 (fun τ' : EuclideanSpace ℝ (Fin 3) ↦ Real.log (τ' 1)) U :=
    hlog_cd.mono hU_sub
  have hprod_cd : ContDiffOn ℝ 3 (fun τ' ↦ ψ τ' * φ sgn τ') U :=
    hψ_cd.mul ((hφ_cd sgn hsgn_lin).mono hU_sub)
  have hg_split : partialDeriv₃ g j k l τ =
      -partialDeriv₃ (fun τ' ↦ Real.log (τ' 1)) j k l τ -
        partialDeriv₃ (fun τ' ↦ ψ τ' * φ sgn τ') j k l τ := by
    have hcdA : ContDiffOn ℝ 3 (fun τ' : EuclideanSpace ℝ (Fin 3) ↦ C0 - Real.log (τ' 1)) U :=
      contDiff_const.contDiffOn.sub hlog_U
    have hp1_l : ContDiffOn ℝ 2 (partialDeriv₁ (fun τ' : EuclideanSpace ℝ (Fin 3) ↦
        Real.log (τ' 1)) j) U :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis j)).contDiff.comp_contDiffOn
        (hlog_U.fderiv_of_isOpen hU_open (by norm_num))
    have hp1_b : ContDiffOn ℝ 2 (partialDeriv₁ (fun τ' ↦ ψ τ' * φ sgn τ') j) U :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis j)).contDiff.comp_contDiffOn
        (hprod_cd.fderiv_of_isOpen hU_open (by norm_num))
    have hev2 : partialDeriv₂ g j k =ᶠ[𝓝 τ]
        fun z ↦ -partialDeriv₂ (fun τ' : EuclideanSpace ℝ (Fin 3) ↦ Real.log (τ' 1)) j k z -
          partialDeriv₂ (fun τ' ↦ ψ τ' * φ sgn τ') j k z := by
      filter_upwards [hU_open.mem_nhds hτ_U] with z hz
      have hev1 : partialDeriv₁ g j =ᶠ[𝓝 z]
          fun w ↦ -partialDeriv₁ (fun τ' : EuclideanSpace ℝ (Fin 3) ↦ Real.log (τ' 1)) j w -
            partialDeriv₁ (fun τ' ↦ ψ τ' * φ sgn τ') j w := by
        filter_upwards [hU_open.mem_nhds hz] with w hw
        change partialDeriv₁ (fun τ' ↦ (C0 - Real.log (τ' 1)) - ψ τ' * φ sgn τ') j w = _
        rw [partialDeriv₁_sub_open hU_open (hcdA.of_le (by norm_num)) (hprod_cd.of_le (by norm_num))
            j hw,
          partialDeriv₁_sub_open hU_open contDiff_const.contDiffOn (hlog_U.of_le (by norm_num))
            j hw]
        simp [partialDeriv₁_apply]
      have h1_neg : ContDiffOn ℝ 2 (fun w ↦ -partialDeriv₁ (fun τ' : EuclideanSpace ℝ (Fin 3) ↦
          Real.log (τ' 1)) j w) U := hp1_l.neg
      rw [partialDeriv₂_apply, hev1.fderiv_eq, ← partialDeriv₁_apply,
        partialDeriv₁_sub_open hU_open (h1_neg.of_le (by norm_num))
          (hp1_b.of_le (by norm_num)) k hz,
        partialDeriv₁_neg_open hU_open (hp1_l.of_le (by norm_num)) k hz]
      rfl
    have hp2_l : ContDiffOn ℝ 1 (partialDeriv₂ (fun τ' : EuclideanSpace ℝ (Fin 3) ↦
        Real.log (τ' 1)) j k) U :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis k)).contDiff.comp_contDiffOn
        (hp1_l.fderiv_of_isOpen hU_open (by norm_num))
    have hp2_b : ContDiffOn ℝ 1 (partialDeriv₂ (fun τ' ↦ ψ τ' * φ sgn τ') j k) U :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis k)).contDiff.comp_contDiffOn
        (hp1_b.fderiv_of_isOpen hU_open (by norm_num))
    rw [partialDeriv₃_apply, hev2.fderiv_eq, ← partialDeriv₁_apply,
      partialDeriv₁_sub_open hU_open hp2_l.neg hp2_b l hτ_U,
      partialDeriv₁_neg_open hU_open hp2_l l hτ_U]
    rfl
  have hτ_K : τ ∈ K := ball_subset_closedBall hτ.1
  have hu_le : |x - τ 0| ≤ |x - θ₀| + 2 * r₀ := by
    have hd0 : |τ 0 - θ₀| ≤ 2 * r₀ := (PiLp.norm_apply_le (τ - τ₀) 0).trans
      (dist_eq_norm τ τ₀ ▸ Metric.mem_closedBall.mp hτ_K)
    calc
      |x - τ 0| = |(x - θ₀) - (τ 0 - θ₀)| := by congr 1; ring
      _ ≤ |x - θ₀| + |τ 0 - θ₀| := abs_sub _ _
      _ ≤ |x - θ₀| + 2 * r₀ := by linarith
  have hq_base : 1 ≤ 1 + |x - θ₀| ^ 2 := by linarith [sq_nonneg |x - θ₀|]
  have hψ_0 : |ψ τ| ≤ (2 + 2 * (2 * r₀) ^ 2) * (1 + |x - θ₀| ^ 2) := by
    dsimp [ψ]; rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (x - τ 0)]
    have hsq : |x - τ 0| ^ 2 ≤ (|x - θ₀| + 2 * r₀) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hu_le 2
    nlinarith [sq_nonneg (|x - θ₀| - 2 * r₀), sq_nonneg |x - θ₀|, sq_nonneg (2 * r₀)]
  have h0_fd (w : EuclideanSpace ℝ (Fin 3)) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ x - y 0)
        (-EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_sub x
  have hψ_1 (m : Fin 3) : |partialDeriv₁ ψ m τ| ≤ (2 + 4 * r₀) * (1 + |x - θ₀| ^ 2) := by
    have hp1 : partialDeriv₁ ψ m τ = if m = 0 then -2 * (x - τ 0) else 0 := by
      rw [partialDeriv₁_apply, ((h0_fd τ).pow 2).fderiv]; fin_cases m <;> simp
    rw [hp1]; split_ifs
    · rw [abs_mul, abs_neg, abs_of_pos two_pos]
      nlinarith [sq_nonneg (|x - θ₀| - 1), abs_nonneg (x - τ 0), hr₀.le, hq_base, hu_le]
    · rw [abs_zero]; positivity
  have hψ_2 (m n : Fin 3) : |partialDeriv₂ ψ m n τ| ≤ 2 * (1 + |x - θ₀| ^ 2) := by
    have hp1_fn : partialDeriv₁ ψ m = fun w ↦ if m = 0 then -2 * (x - w 0) else 0 := by
      ext w; rw [partialDeriv₁_apply, ((h0_fd w).pow 2).fderiv]; fin_cases m <;> simp
    have hp2 : partialDeriv₂ ψ m n τ = if m = 0 ∧ n = 0 then 2 else 0 := by
      by_cases hm : m = 0
      · subst hm
        have hp1_0 : partialDeriv₁ ψ 0 = fun w ↦ -2 * (x - w 0) := by
          ext w; simpa using congrFun hp1_fn w
        have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ -2 * (x - w 0))
            ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) τ := by
          refine ((h0_fd τ).const_mul (-2 : ℝ)).congr_fderiv ?_
          ext v; simp
        rw [partialDeriv₂_apply, hp1_0, hd.fderiv]; fin_cases n <;> simp
      · have hp1_0 : partialDeriv₁ ψ m = fun _ ↦ (0 : ℝ) := by
          ext w; rw [congrFun hp1_fn w]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hm
        rw [partialDeriv₂_apply, hp1_0, fderiv_const_apply]; simp [hm]
    rw [hp2]; split_ifs
    · rw [abs_of_pos two_pos]; linarith
    · rw [abs_zero]; positivity
  have hprod_bound : |partialDeriv₃ (fun τ' ↦ ψ τ' * φ sgn τ') j k l τ| ≤
      Cφ * ((2 + 2 * (2 * r₀) ^ 2) + 3 * (2 + 4 * r₀) + 3 * 2) * (1 + |x - θ₀| ^ 2) := by
    rw [partialDeriv₃_mul_left_sq hU_open x ((hφ_cd sgn hsgn_lin).mono hU_sub) j k l hτ_U]
    have b1 : |partialDeriv₁ (φ sgn) l τ| ≤ Cφ := (hCφ sgn hsgn_mem τ hτ_K l j k).2.1
    have b2 : |partialDeriv₁ (φ sgn) k τ| ≤ Cφ := (hCφ sgn hsgn_mem τ hτ_K k j l).2.1
    have b3 : |partialDeriv₂ (φ sgn) k l τ| ≤ Cφ := (hCφ sgn hsgn_mem τ hτ_K k l j).2.2.1
    have b4 : |partialDeriv₁ (φ sgn) j τ| ≤ Cφ := (hCφ sgn hsgn_mem τ hτ_K j k l).2.1
    have b5 : |partialDeriv₂ (φ sgn) j l τ| ≤ Cφ := (hCφ sgn hsgn_mem τ hτ_K j l k).2.2.1
    have b6 : |partialDeriv₂ (φ sgn) j k τ| ≤ Cφ := (hCφ sgn hsgn_mem τ hτ_K j k l).2.2.1
    have b7 : |partialDeriv₃ (φ sgn) j k l τ| ≤ Cφ := (hCφ sgn hsgn_mem τ hτ_K j k l).2.2.2.1
    have hterm (A B cA cB : ℝ) (hcB : 0 ≤ cB) (hA : |A| ≤ cA) (hB : |B| ≤ cB) :
        |A * B| ≤ cB * cA := by
      rw [abs_mul, mul_comm]; exact mul_le_mul hB hA (abs_nonneg _) hcB
    have t1 := hterm _ _ _ _ hCφ_nn (hψ_2 j k) b1
    have t2 := hterm _ _ _ _ hCφ_nn (hψ_2 j l) b2
    have t3 := hterm _ _ _ _ hCφ_nn (hψ_1 j) b3
    have t4 := hterm _ _ _ _ hCφ_nn (hψ_2 k l) b4
    have t5 := hterm _ _ _ _ hCφ_nn (hψ_1 k) b5
    have t6 := hterm _ _ _ _ hCφ_nn (hψ_1 l) b6
    have t7 := hterm _ _ _ _ hCφ_nn hψ_0 b7
    have a1 := abs_add_le
      (partialDeriv₂ ψ j k τ * partialDeriv₁ (φ sgn) l τ +
        partialDeriv₂ ψ j l τ * partialDeriv₁ (φ sgn) k τ +
        partialDeriv₁ ψ j τ * partialDeriv₂ (φ sgn) k l τ +
        partialDeriv₂ ψ k l τ * partialDeriv₁ (φ sgn) j τ +
        partialDeriv₁ ψ k τ * partialDeriv₂ (φ sgn) j l τ +
        partialDeriv₁ ψ l τ * partialDeriv₂ (φ sgn) j k τ)
      (ψ τ * partialDeriv₃ (φ sgn) j k l τ)
    have a2 := abs_add_le
      (partialDeriv₂ ψ j k τ * partialDeriv₁ (φ sgn) l τ +
        partialDeriv₂ ψ j l τ * partialDeriv₁ (φ sgn) k τ +
        partialDeriv₁ ψ j τ * partialDeriv₂ (φ sgn) k l τ +
        partialDeriv₂ ψ k l τ * partialDeriv₁ (φ sgn) j τ +
        partialDeriv₁ ψ k τ * partialDeriv₂ (φ sgn) j l τ)
      (partialDeriv₁ ψ l τ * partialDeriv₂ (φ sgn) j k τ)
    have a3 := abs_add_le
      (partialDeriv₂ ψ j k τ * partialDeriv₁ (φ sgn) l τ +
        partialDeriv₂ ψ j l τ * partialDeriv₁ (φ sgn) k τ +
        partialDeriv₁ ψ j τ * partialDeriv₂ (φ sgn) k l τ +
        partialDeriv₂ ψ k l τ * partialDeriv₁ (φ sgn) j τ)
      (partialDeriv₁ ψ k τ * partialDeriv₂ (φ sgn) j l τ)
    have a4 := abs_add_le
      (partialDeriv₂ ψ j k τ * partialDeriv₁ (φ sgn) l τ +
        partialDeriv₂ ψ j l τ * partialDeriv₁ (φ sgn) k τ +
        partialDeriv₁ ψ j τ * partialDeriv₂ (φ sgn) k l τ)
      (partialDeriv₂ ψ k l τ * partialDeriv₁ (φ sgn) j τ)
    have a5 := abs_add_le
      (partialDeriv₂ ψ j k τ * partialDeriv₁ (φ sgn) l τ +
        partialDeriv₂ ψ j l τ * partialDeriv₁ (φ sgn) k τ)
      (partialDeriv₁ ψ j τ * partialDeriv₂ (φ sgn) k l τ)
    have a6 := abs_add_le
      (partialDeriv₂ ψ j k τ * partialDeriv₁ (φ sgn) l τ)
      (partialDeriv₂ ψ j l τ * partialDeriv₁ (φ sgn) k τ)
    linarith
  rw [hp3_eq, hg_split]
  have hlog_b := (hCφ sgn hsgn_mem τ hτ_K j k l).2.2.2.2
  calc
    |-partialDeriv₃ (fun τ' ↦ Real.log (τ' 1)) j k l τ -
        partialDeriv₃ (fun τ' ↦ ψ τ' * φ sgn τ') j k l τ|
        ≤ |-partialDeriv₃ (fun τ' ↦ Real.log (τ' 1)) j k l τ| +
          |partialDeriv₃ (fun τ' ↦ ψ τ' * φ sgn τ') j k l τ| := abs_sub _ _
    _ ≤ Cφ * (1 + |x - θ₀| ^ 2) +
          Cφ * ((2 + 2 * (2 * r₀) ^ 2) + 3 * (2 + 4 * r₀) + 3 * 2) * (1 + |x - θ₀| ^ 2) := by
        rw [abs_neg]; nlinarith
    _ = (Cφ + Cφ * ((2 + 2 * (2 * r₀) ^ 2) + 3 * (2 + 4 * r₀) + 3 * 2)) *
          (1 + |x - θ₀| ^ 2) := by ring

private lemma continuousOn_finset_sum_local {ι : Type*} (s : Finset ι)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (F : ι → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hF : ∀ i ∈ s, ContinuousOn (F i) K) : ContinuousOn (fun τ ↦ ∑ i ∈ s, F i τ) K := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma esn_phi_contDiffOn {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    ContDiffOn ℝ 3 (fun τ : EuclideanSpace ℝ (Fin 3) ↦
      (1 - sgn * τ 2) ^ (-2 : ℤ) * (τ 1) ^ (-2 : ℤ) / 2) esepParamSpace := by
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff (n := (3 : WithTop ℕ∞))
  have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff (n := (3 : WithTop ℕ∞))
  have h1 : ContDiffOn ℝ 3 (fun τ : EuclideanSpace ℝ (Fin 3) ↦ (1 - sgn * τ 2) ^ (-2 : ℤ))
      esepParamSpace := by
    simp only [_root_.zpow_neg, zpow_two, ← sq]
    exact (((contDiff_const.sub (contDiff_const.mul hp2)).pow 2).contDiffOn.inv
      (s := esepParamSpace) fun τ hτ ↦
      pow_ne_zero 2 (by
        change 1 - sgn * τ 2 ≠ 0
        rcases hsgn with rfl | rfl <;> linarith [hτ.2.1, hτ.2.2]))
  have h2 : ContDiffOn ℝ 3 (fun τ : EuclideanSpace ℝ (Fin 3) ↦ (τ 1) ^ (-2 : ℤ))
      esepParamSpace := by
    simp only [_root_.zpow_neg, zpow_two, ← sq]
    exact ((hp1.pow 2).contDiffOn.inv (s := esepParamSpace) fun τ hτ ↦ pow_ne_zero 2 hτ.1.ne')
  exact (h1.mul h2).div_const 2

private lemma esn_log_sigma_contDiffOn :
    ContDiffOn ℝ 3 (fun τ : EuclideanSpace ℝ (Fin 3) ↦ Real.log (τ 1)) esepParamSpace :=
  ContDiffOn.log ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    (n := (3 : WithTop ℕ∞))).contDiffOn fun _ hτ ↦ hτ.1.ne'

private lemma esn_phi_bound_on_ball {τ₀ : EuclideanSpace ℝ (Fin 3)} {r₀ : ℝ}
    (hK_sub : closedBall τ₀ (2 * r₀) ⊆ esepParamSpace) :
    ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ sgn ∈ ({1, -1} : Set ℝ), ∀ τ ∈ closedBall τ₀ (2 * r₀),
      ∀ j k l : Fin 3,
        |(1 - sgn * τ 2) ^ (-2 : ℤ) * (τ 1) ^ (-2 : ℤ) / 2| ≤ Cφ ∧
        |partialDeriv₁ (fun z : EuclideanSpace ℝ (Fin 3) ↦
          (1 - sgn * z 2) ^ (-2 : ℤ) * (z 1) ^ (-2 : ℤ) / 2) j τ| ≤ Cφ ∧
        |partialDeriv₂ (fun z : EuclideanSpace ℝ (Fin 3) ↦
          (1 - sgn * z 2) ^ (-2 : ℤ) * (z 1) ^ (-2 : ℤ) / 2) j k τ| ≤ Cφ ∧
        |partialDeriv₃ (fun z : EuclideanSpace ℝ (Fin 3) ↦
          (1 - sgn * z 2) ^ (-2 : ℤ) * (z 1) ^ (-2 : ℤ) / 2) j k l τ| ≤ Cφ ∧
        |partialDeriv₃ (fun z ↦ Real.log (z 1)) j k l τ| ≤ Cφ := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) := closedBall τ₀ (2 * r₀)
  let φ (sgn : ℝ) (τ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
    (1 - sgn * τ 2) ^ (-2 : ℤ) * (τ 1) ^ (-2 : ℤ) / 2
  have hcont_all (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) (j k l : Fin 3) :
      ContinuousOn (fun τ ↦ |φ sgn τ| + |partialDeriv₁ (φ sgn) j τ| +
        |partialDeriv₂ (φ sgn) j k τ| + |partialDeriv₃ (φ sgn) j k l τ| +
        |partialDeriv₃ (fun z ↦ Real.log (z 1)) j k l τ|) K := by
    have hφ_cd := esn_phi_contDiffOn hsgn
    have hcd := hφ_cd.mono hK_sub
    have h1 : ContDiffOn ℝ 2 (partialDeriv₁ (φ sgn) j) esepParamSpace :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis j)).contDiff.comp_contDiffOn
        (hφ_cd.fderiv_of_isOpen isOpen_esepParamSpace (by norm_num))
    have h2 : ContDiffOn ℝ 1 (partialDeriv₂ (φ sgn) j k) esepParamSpace :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis k)).contDiff.comp_contDiffOn
        (h1.fderiv_of_isOpen isOpen_esepParamSpace (by norm_num))
    have h3 : ContinuousOn (partialDeriv₃ (φ sgn) j k l) esepParamSpace :=
      ((ContinuousLinearMap.apply ℝ ℝ (coordBasis l)).contDiff.comp_contDiffOn
        (h2.fderiv_of_isOpen isOpen_esepParamSpace (m := (0 : WithTop ℕ∞)) le_rfl)).continuousOn
    have hl1 : ContDiffOn ℝ 2
        (partialDeriv₁ (fun z : EuclideanSpace ℝ (Fin 3) ↦ Real.log (z 1)) j) esepParamSpace :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis j)).contDiff.comp_contDiffOn
        (esn_log_sigma_contDiffOn.fderiv_of_isOpen isOpen_esepParamSpace (by norm_num))
    have hl2 : ContDiffOn ℝ 1
        (partialDeriv₂ (fun z : EuclideanSpace ℝ (Fin 3) ↦ Real.log (z 1)) j k) esepParamSpace :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis k)).contDiff.comp_contDiffOn
        (hl1.fderiv_of_isOpen isOpen_esepParamSpace (by norm_num))
    have hl3 : ContinuousOn
        (partialDeriv₃ (fun z : EuclideanSpace ℝ (Fin 3) ↦ Real.log (z 1)) j k l)
        esepParamSpace :=
      ((ContinuousLinearMap.apply ℝ ℝ (coordBasis l)).contDiff.comp_contDiffOn
        (hl2.fderiv_of_isOpen isOpen_esepParamSpace (m := (0 : WithTop ℕ∞)) le_rfl)).continuousOn
    exact (((hcd.continuousOn.abs.add ((h1.mono hK_sub).continuousOn.abs)).add
      ((h2.mono hK_sub).continuousOn.abs)).add ((h3.mono hK_sub).abs)).add
        ((hl3.mono hK_sub).abs)
  let G (τ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
    ∑ sgn ∈ ({1, -1} : Finset ℝ), ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      (|φ sgn τ| + |partialDeriv₁ (φ sgn) j τ| +
        |partialDeriv₂ (φ sgn) j k τ| + |partialDeriv₃ (φ sgn) j k l τ| +
        |partialDeriv₃ (fun z ↦ Real.log (z 1)) j k l τ|)
  have hG_cont : ContinuousOn G K := by
    dsimp only [G]
    refine continuousOn_finset_sum_local ({1, -1} : Finset ℝ) _ fun sgn hsgn ↦
      continuousOn_finset_sum_local Finset.univ _ fun j _ ↦
        continuousOn_finset_sum_local Finset.univ _ fun k _ ↦
          continuousOn_finset_sum_local Finset.univ _ fun l _ ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsgn
    exact hcont_all sgn hsgn j k l
  obtain ⟨Cφ, hCφ⟩ :=
    (isCompact_closedBall (x := τ₀) (r := 2 * r₀)).exists_bound_of_continuousOn hG_cont
  refine ⟨max Cφ 0, le_max_right _ _, fun sgn hsgn τ hτ j k l ↦ ?_⟩
  have hG_nonneg : 0 ≤ G τ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hG_le : G τ ≤ max Cφ 0 := by
    have := hCφ τ hτ
    rw [Real.norm_of_nonneg hG_nonneg] at this
    exact this.trans (le_max_left _ _)
  have hsgn' : sgn ∈ ({1, -1} : Finset ℝ) := by simpa using hsgn
  have hterm_le : |φ sgn τ| + |partialDeriv₁ (φ sgn) j τ| +
      |partialDeriv₂ (φ sgn) j k τ| + |partialDeriv₃ (φ sgn) j k l τ| +
      |partialDeriv₃ (fun z ↦ Real.log (z 1)) j k l τ| ≤ G τ := by
    let term (s : ℝ) (j' k' l' : Fin 3) : ℝ :=
      |φ s τ| + |partialDeriv₁ (φ s) j' τ| + |partialDeriv₂ (φ s) j' k' τ| +
        |partialDeriv₃ (φ s) j' k' l' τ| +
        |partialDeriv₃ (fun z ↦ Real.log (z 1)) j' k' l' τ|
    have ht_nn (s : ℝ) (j' k' l' : Fin 3) : 0 ≤ term s j' k' l' := by
      dsimp [term]; positivity
    calc
      term sgn j k l ≤ ∑ l' : Fin 3, term sgn j k l' :=
        Finset.single_le_sum (fun l' _ ↦ ht_nn sgn j k l') (Finset.mem_univ l)
      _ ≤ ∑ k' : Fin 3, ∑ l' : Fin 3, term sgn j k' l' :=
        Finset.single_le_sum (fun k' _ ↦ Finset.sum_nonneg fun l' _ ↦ ht_nn sgn j k' l')
          (Finset.mem_univ k)
      _ ≤ ∑ j' : Fin 3, ∑ k' : Fin 3, ∑ l' : Fin 3, term sgn j' k' l' :=
        Finset.single_le_sum
          (fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦
            Finset.sum_nonneg fun l' _ ↦ ht_nn sgn j' k' l') (Finset.mem_univ j)
      _ ≤ ∑ s' ∈ ({1, -1} : Finset ℝ), ∑ j' : Fin 3, ∑ k' : Fin 3, ∑ l' : Fin 3,
            term s' j' k' l' :=
        Finset.single_le_sum
          (fun s' _ ↦ Finset.sum_nonneg fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦
            Finset.sum_nonneg fun l' _ ↦ ht_nn s' j' k' l') hsgn'
      _ = G τ := rfl
  have hsum_le := hterm_le.trans hG_le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [abs_nonneg (φ sgn τ),
    abs_nonneg (partialDeriv₁ (φ sgn) j τ), abs_nonneg (partialDeriv₂ (φ sgn) j k τ),
    abs_nonneg (partialDeriv₃ (φ sgn) j k l τ),
    abs_nonneg (partialDeriv₃ (fun z ↦ Real.log (z 1)) j k l τ)]

private lemma esn_identifiable :
    ∀ τ ∈ esepParamSpace, ∀ τ' ∈ esepParamSpace,
      esepParamDensity 2 τ = esepParamDensity 2 τ' → τ = τ' := by
  intro τ hτ τ' hτ' heq
  have hpi_pos := Real.pi_pos
  have hGhalf : Real.Gamma (2 : ℝ)⁻¹ = √Real.pi := by
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
  have hconst_pos (σ : ℝ) (hσ : 0 < σ) : 0 < 2 / (2 * √2 * σ * Real.Gamma (2 : ℝ)⁻¹) := by
    rw [hGhalf]; positivity
  have hσ_le {a b : EuclideanSpace ℝ (Fin 3)} (ha : a ∈ esepParamSpace) (hb : b ∈ esepParamSpace)
      (hab : esepParamDensity 2 a (a 0) = esepParamDensity 2 b (a 0)) : b 1 ≤ a 1 := by
    simp only [esepParamDensity_def, esepPDFReal_of_valid ha.1 ha.2 two_pos,
      esepPDFReal_of_valid hb.1 hb.2 two_pos, sub_self, abs_zero, zero_div,
      Real.zero_rpow two_ne_zero, neg_zero, Real.exp_zero, mul_one] at hab
    have hs_pos := skewScaleFactor_pos hb.2 (a 0 - b 0)
    have hexp :
        Real.exp (-((|a 0 - b 0| / (√2 * skewScaleFactor (b 2) (a 0 - b 0) * b 1)) ^ (2 : ℝ))) ≤
          1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (Real.rpow_nonneg (div_nonneg (abs_nonneg _)
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hs_pos.le) hb.1.le)) _))
    have h1 : 2 / (2 * √2 * a 1 * Real.Gamma (2 : ℝ)⁻¹) ≤
        2 / (2 * √2 * b 1 * Real.Gamma (2 : ℝ)⁻¹) := by
      rw [hab]; exact mul_le_of_le_one_right (hconst_pos (b 1) hb.1).le hexp
    rw [hGhalf] at h1
    let c : ℝ := 2 / (2 * √2 * √Real.pi)
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have h1' : c / a 1 ≤ c / b 1 := by
      calc
        c / a 1 = 2 / (2 * √2 * a 1 * √Real.pi) := by dsimp [c]; ring
        _ ≤ 2 / (2 * √2 * b 1 * √Real.pi) := h1
        _ = c / b 1 := by dsimp [c]; ring
    exact (div_le_div_iff_of_pos_left hc_pos ha.1 hb.1).mp h1'
  have h1_eq : τ 1 = τ' 1 :=
    le_antisymm (hσ_le hτ' hτ (congrFun heq (τ' 0)).symm) (hσ_le hτ hτ' (congrFun heq (τ 0)))
  have h0_eq : τ 0 = τ' 0 := by
    have h := congrFun heq (τ 0)
    simp only [esepParamDensity_def, esepPDFReal_of_valid hτ.1 hτ.2 two_pos,
      sub_self, abs_zero, zero_div, Real.zero_rpow two_ne_zero, neg_zero,
      Real.exp_zero, mul_one] at h
    rw [esepPDFReal_of_valid hτ'.1 hτ'.2 two_pos, ← h1_eq] at h
    have hexp1 :
        Real.exp
            (-((|τ 0 - τ' 0| / (√2 * skewScaleFactor (τ' 2) (τ 0 - τ' 0) * τ 1)) ^ (2 : ℝ))) =
          1 :=
      mul_left_cancel₀ (hconst_pos (τ 1) hτ.1).ne' (h.symm.trans (mul_one _).symm)
    have harg0 :
        (|τ 0 - τ' 0| / (√2 * skewScaleFactor (τ' 2) (τ 0 - τ' 0) * τ 1)) ^ (2 : ℝ) = 0 := by
      have := congrArg Real.log hexp1; rw [Real.log_exp, Real.log_one] at this; linarith
    rw [Real.rpow_two, sq_eq_zero_iff, div_eq_zero_iff, abs_eq_zero, sub_eq_zero] at harg0
    exact harg0.resolve_right (mul_ne_zero (mul_ne_zero (by positivity)
      (skewScaleFactor_pos hτ'.2 (τ 0 - τ' 0)).ne') hτ.1.ne')
  have h2_eq : τ 2 = τ' 2 := by
    have h := congrFun heq (τ 0 + 1)
    simp only [esepParamDensity_def] at h
    rw [esepPDFReal_of_valid hτ.1 hτ.2 two_pos, esepPDFReal_of_valid hτ'.1 hτ'.2 two_pos,
      ← h0_eq, ← h1_eq, show τ 0 + 1 - τ 0 = 1 by ring, abs_one,
      skewScaleFactor_of_pos zero_lt_one, skewScaleFactor_of_pos zero_lt_one] at h
    have hexp := mul_left_cancel₀ (hconst_pos (τ 1) hτ.1).ne' h
    have hlog := congrArg Real.log hexp
    have h1m1 : 0 < 1 - τ 2 := by linarith [hτ.2.2]
    have h1m2 : 0 < 1 - τ' 2 := by linarith [hτ'.2.2]
    have hσ1 : 0 < τ 1 := hτ.1
    rw [Real.log_exp, Real.log_exp, neg_inj, Real.rpow_two, Real.rpow_two,
      sq_eq_sq₀ (div_nonneg zero_le_one (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) h1m1.le)
          hσ1.le))
        (div_nonneg zero_le_one (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) h1m2.le)
          hσ1.le))] at hlog
    simp only [one_div, _root_.inv_inj] at hlog
    have hsub : 1 - τ 2 = 1 - τ' 2 :=
      mul_left_cancel₀ (Real.sqrt_pos.mpr two_pos).ne' (mul_right_cancel₀ hσ1.ne' hlog)
    linarith
  ext j; fin_cases j <;> simp [h0_eq, h1_eq, h2_eq]

private lemma esn_continuousOn_score {τ₀ : EuclideanSpace ℝ (Fin 3)} {r₀ δ_b : ℝ}
    (hδ_b : 0 < δ_b) (hδ_b_le1 : δ_b ≤ 1)
    (hK_sub : closedBall τ₀ (2 * r₀) ⊆ esepParamSpace)
    (hK_bounds : ∀ τ ∈ closedBall τ₀ (2 * r₀), δ_b ≤ τ 1 ∧ δ_b ≤ 1 - τ 2 ∧ δ_b ≤ 1 + τ 2)
    (x : ℝ) :
    ContinuousOn (fun τ ↦ logLikScore (esepParamDensity 2) τ x) (ball τ₀ (2 * r₀)) := by
  let ω : Set (EuclideanSpace ℝ (Fin 3)) := ball τ₀ (2 * r₀)
  have hω_sub : ω ⊆ esepParamSpace := ball_subset_closedBall.trans hK_sub
  intro τ hτ
  have hpi : ContinuousWithinAt (fun τ' (j : Fin 3) ↦
      logLikScore (esepParamDensity 2) τ' x j) ω τ := by
    rw [continuousWithinAt_pi]; intro j
    by_cases hx : τ 0 = x
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hK_τ := hK_bounds τ (ball_subset_closedBall hτ)
      let ρ : ℝ := min 1 (ε * δ_b ^ 5 / 3)
      refine ⟨ρ, lt_min zero_lt_one (by positivity), fun τ' hτ' hd ↦ ?_⟩
      have hK_τ' := hK_bounds τ' (ball_subset_closedBall hτ')
      have hs' : δ_b ≤ skewScaleFactor (τ' 2) (x - τ' 0) := by
        rcases lt_trichotomy (x - τ' 0) 0 with h1 | h2 | h3
        · rw [skewScaleFactor_of_neg h1]; exact hK_τ'.2.2
        · rw [h2, skewScaleFactor_zero]; exact hδ_b_le1
        · rw [skewScaleFactor_of_pos h3]; exact hK_τ'.2.1
      have hσ' : δ_b ≤ τ' 1 := hK_τ'.1
      have hs'_pos : 0 < skewScaleFactor (τ' 2) (x - τ' 0) := lt_of_lt_of_le hδ_b hs'
      have hσ'_pos : 0 < τ' 1 := lt_of_lt_of_le hδ_b hσ'
      have hdist : ‖τ' - τ‖ < ρ := by rwa [← dist_eq_norm]
      have hu' : |x - τ' 0| ≤ ‖τ' - τ‖ := by
        rw [← hx, abs_sub_comm]; exact PiLp.norm_apply_le (τ' - τ) 0
      have hu1 : |x - τ' 0| ≤ 1 := hu'.trans (hdist.le.trans (min_le_left _ _))
      have hu2 : |x - τ' 0| ^ 2 ≤ |x - τ' 0| := by nlinarith [abs_nonneg (x - τ' 0)]
      have hδ5_le2 : δ_b ^ 5 ≤ δ_b ^ 2 := by
        have : δ_b ^ 3 ≤ 1 := pow_le_one₀ hδ_b.le hδ_b_le1
        calc
          δ_b ^ 5 = δ_b ^ 2 * δ_b ^ 3 := by ring
          _ ≤ δ_b ^ 2 * 1 := mul_le_mul_of_nonneg_left this (sq_nonneg _)
          _ = δ_b ^ 2 := mul_one _
      have hδ5_le4 : δ_b ^ 5 ≤ δ_b ^ 4 := by
        calc
          δ_b ^ 5 = δ_b ^ 4 * δ_b := by ring
          _ ≤ δ_b ^ 4 * 1 := mul_le_mul_of_nonneg_left hδ_b_le1 (pow_nonneg hδ_b.le 4)
          _ = δ_b ^ 4 := mul_one _
      obtain ⟨s0, s1, s2⟩ := esn_score_eq (hω_sub hτ) x
      obtain ⟨s0', s1', s2'⟩ := esn_score_eq (hω_sub hτ') x
      rw [Real.dist_eq]
      fin_cases j
      · dsimp only
        change |logLikScore (esepParamDensity 2) τ' x 0 -
          logLikScore (esepParamDensity 2) τ x 0| < ε
        rw [s0', s0, hx, sub_self, zero_div, sub_zero, abs_div,
          abs_of_pos (mul_pos (sq_pos_of_pos hs'_pos) (sq_pos_of_pos hσ'_pos))]
        have hden : δ_b ^ 5 ≤ skewScaleFactor (τ' 2) (x - τ' 0) ^ 2 * τ' 1 ^ 2 := by
          refine hδ5_le4.trans ?_
          calc
            δ_b ^ 4 = δ_b ^ 2 * δ_b ^ 2 := by ring
            _ ≤ skewScaleFactor (τ' 2) (x - τ' 0) ^ 2 * τ' 1 ^ 2 :=
              mul_le_mul (pow_le_pow_left₀ hδ_b.le hs' 2) (pow_le_pow_left₀ hδ_b.le hσ' 2)
                (sq_nonneg _) (sq_nonneg _)
        calc
          |x - τ' 0| / (skewScaleFactor (τ' 2) (x - τ' 0) ^ 2 * τ' 1 ^ 2)
              ≤ |x - τ' 0| / δ_b ^ 5 :=
            div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hδ_b 5) hden
          _ ≤ ‖τ' - τ‖ / δ_b ^ 5 := div_le_div_of_nonneg_right hu' (pow_nonneg hδ_b.le 5)
          _ < ρ / δ_b ^ 5 := div_lt_div_of_pos_right hdist (pow_pos hδ_b 5)
          _ ≤ (ε * δ_b ^ 5 / 3) / δ_b ^ 5 :=
            div_le_div_of_nonneg_right (min_le_right _ _) (pow_nonneg hδ_b.le 5)
          _ < ε := by field_simp [(pow_pos hδ_b 5).ne']; linarith
      · dsimp only
        change |logLikScore (esepParamDensity 2) τ' x 1 -
          logLikScore (esepParamDensity 2) τ x 1| < ε
        rw [s1', s1, hx, sub_self, zero_pow two_ne_zero, zero_div, add_zero]
        have hterm1 : |-1 / τ' 1 - -1 / τ 1| ≤ ‖τ' - τ‖ / δ_b ^ 5 := by
          have hσ : δ_b ≤ τ 1 := hK_τ.1
          have hd1 : |τ' 1 - τ 1| ≤ ‖τ' - τ‖ := PiLp.norm_apply_le (τ' - τ) 1
          have heq1 : -1 / τ' 1 - -1 / τ 1 = (τ' 1 - τ 1) / (τ' 1 * τ 1) := by
            field_simp [hσ'_pos.ne', (lt_of_lt_of_le hδ_b hσ).ne']; ring
          rw [heq1, abs_div, abs_of_pos (mul_pos hσ'_pos (lt_of_lt_of_le hδ_b hσ))]
          refine (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hδ_b 5)
            (hδ5_le2.trans (by nlinarith))).trans
            (div_le_div_of_nonneg_right hd1 (pow_nonneg hδ_b.le 5))
        have hterm2 : |(x - τ' 0) ^ 2 / (skewScaleFactor (τ' 2) (x - τ' 0) ^ 2 * τ' 1 ^ 3)| ≤
            ‖τ' - τ‖ / δ_b ^ 5 := by
          rw [abs_div, abs_pow,
            abs_of_pos (mul_pos (sq_pos_of_pos hs'_pos) (pow_pos hσ'_pos 3))]
          have hden : δ_b ^ 5 ≤ skewScaleFactor (τ' 2) (x - τ' 0) ^ 2 * τ' 1 ^ 3 := by
            calc
              δ_b ^ 5 = δ_b ^ 2 * δ_b ^ 3 := by ring
              _ ≤ skewScaleFactor (τ' 2) (x - τ' 0) ^ 2 * τ' 1 ^ 3 :=
                mul_le_mul (pow_le_pow_left₀ hδ_b.le hs' 2) (pow_le_pow_left₀ hδ_b.le hσ' 3)
                  (pow_nonneg hδ_b.le 3) (sq_nonneg _)
          exact (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hδ_b 5) hden).trans
            (div_le_div_of_nonneg_right (hu2.trans hu') (pow_nonneg hδ_b.le 5))
        calc
          |-1 / τ' 1 + (x - τ' 0) ^ 2 / (skewScaleFactor (τ' 2) (x - τ' 0) ^ 2 * τ' 1 ^ 3) -
              -1 / τ 1|
              = |(-1 / τ' 1 - -1 / τ 1) +
                  (x - τ' 0) ^ 2 / (skewScaleFactor (τ' 2) (x - τ' 0) ^ 2 * τ' 1 ^ 3)| := by
                congr 1; ring
          _ ≤ |-1 / τ' 1 - -1 / τ 1| +
                |(x - τ' 0) ^ 2 / (skewScaleFactor (τ' 2) (x - τ' 0) ^ 2 * τ' 1 ^ 3)| :=
              abs_add_le _ _
          _ ≤ ‖τ' - τ‖ / δ_b ^ 5 + ‖τ' - τ‖ / δ_b ^ 5 := add_le_add hterm1 hterm2
          _ = 2 * ‖τ' - τ‖ / δ_b ^ 5 := by ring
          _ < 2 * ρ / δ_b ^ 5 := by
              have := div_lt_div_of_pos_right
                (mul_lt_mul_of_pos_left hdist two_pos) (pow_pos hδ_b 5)
              simpa [mul_div_assoc] using this
          _ ≤ 2 * (ε * δ_b ^ 5 / 3) / δ_b ^ 5 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two)
                (pow_nonneg hδ_b.le 5)
          _ < ε := by field_simp [(pow_pos hδ_b 5).ne']; linarith
      · dsimp only
        change |logLikScore (esepParamDensity 2) τ' x 2 -
          logLikScore (esepParamDensity 2) τ x 2| < ε
        rw [s2', s2, hx, sub_self, zero_pow two_ne_zero, zero_mul, zero_div, neg_zero, sub_zero,
          abs_neg, abs_div, abs_mul, abs_pow,
          abs_of_pos (mul_pos (pow_pos hs'_pos 3) (sq_pos_of_pos hσ'_pos))]
        have hsgn_le : |Real.sign (x - τ' 0)| ≤ 1 := by
          rcases lt_trichotomy (x - τ' 0) 0 with h1 | h2 | h3
          · rw [Real.sign_of_neg h1]; norm_num
          · rw [h2, Real.sign_zero]; norm_num
          · rw [Real.sign_of_pos h3]; norm_num
        have hden : δ_b ^ 5 ≤ skewScaleFactor (τ' 2) (x - τ' 0) ^ 3 * τ' 1 ^ 2 := by
          calc
            δ_b ^ 5 = δ_b ^ 3 * δ_b ^ 2 := by ring
            _ ≤ skewScaleFactor (τ' 2) (x - τ' 0) ^ 3 * τ' 1 ^ 2 :=
              mul_le_mul (pow_le_pow_left₀ hδ_b.le hs' 3) (pow_le_pow_left₀ hδ_b.le hσ' 2)
                (sq_nonneg _) (pow_nonneg hs'_pos.le 3)
        calc
          |x - τ' 0| ^ 2 * |Real.sign (x - τ' 0)| /
              (skewScaleFactor (τ' 2) (x - τ' 0) ^ 3 * τ' 1 ^ 2)
              ≤ |x - τ' 0| ^ 2 * 1 /
                  (skewScaleFactor (τ' 2) (x - τ' 0) ^ 3 * τ' 1 ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsgn_le (sq_nonneg _))
              (mul_nonneg (pow_nonneg hs'_pos.le 3) (sq_nonneg _))
          _ ≤ (|x - τ' 0| ^ 2 * 1) / δ_b ^ 5 :=
            div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) zero_le_one) (pow_pos hδ_b 5) hden
          _ ≤ ‖τ' - τ‖ / δ_b ^ 5 := by
              rw [mul_one]
              exact div_le_div_of_nonneg_right (hu2.trans hu') (pow_nonneg hδ_b.le 5)
          _ < ρ / δ_b ^ 5 := div_lt_div_of_pos_right hdist (pow_pos hδ_b 5)
          _ ≤ (ε * δ_b ^ 5 / 3) / δ_b ^ 5 :=
              div_le_div_of_nonneg_right (min_le_right _ _) (pow_nonneg hδ_b.le 5)
          _ < ε := by field_simp [(pow_pos hδ_b 5).ne']; linarith
    · have hcd := contDiffOn_log_esepParamDensity_off_seam (α := 2) (x := x) two_pos
      have hopen : IsOpen {τ' ∈ esepParamSpace | τ' 0 ≠ x} :=
        isOpen_esepParamSpace.inter
          (isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)
      have hfderiv := (hcd.continuousOn_fderiv_of_isOpen hopen (by norm_num)).continuousAt
        (hopen.mem_nhds ⟨hω_sub hτ, hx⟩)
      have hcomp : ContinuousAt (fun τ' ↦
          partialDeriv₁ (fun z ↦ Real.log (esepParamDensity 2 z x)) j τ') τ :=
        (ContinuousLinearMap.apply ℝ ℝ (coordBasis j)).continuous.continuousAt.comp hfderiv
      exact hcomp.continuousWithinAt
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).continuousAt.comp_continuousWithinAt
    (continuousWithinAt_pi.mpr fun j ↦ by rw [continuousWithinAt_pi] at hpi; exact hpi j)

/-- **Seam-regularity of the ESN (`α = 2`) parametric family** for arbitrary location `θ₀ : ℝ`,
scale `σ₀ > 0`, and skewness `ε₀ ∈ (-1, 1)` (`MCOA3.tex`, lines 488–491). -/
theorem isSeamRegularFamily_esn {θ₀ σ₀ ε₀ : ℝ} (hσ₀ : 0 < σ₀) (hε₀ : ε₀ ∈ Ioo (-1) 1) :
    ∃ (ω : Set (EuclideanSpace ℝ (Fin 3))) (M_smooth L_seam : ℝ → ℝ),
      IsSeamRegularFamily esepParamSpace ω univ (esepParamDensity 2) volume
        (toLp 2 ![θ₀, σ₀, ε₀]) (fun x ↦ |x - θ₀|) M_smooth L_seam := by
  let τ₀ : EuclideanSpace ℝ (Fin 3) := toLp 2 ![θ₀, σ₀, ε₀]
  have hτ₀_0 : τ₀ 0 = θ₀ := rfl
  have hτ₀_1 : τ₀ 1 = σ₀ := rfl
  have hτ₀_2 : τ₀ 2 = ε₀ := rfl
  let δ₁ : ℝ := σ₀ / 3
  let δ₂ : ℝ := min (1 - ε₀) (1 + ε₀) / 3
  have hδ₁ : 0 < δ₁ := div_pos hσ₀ three_pos
  have hδ₂ : 0 < δ₂ := div_pos (lt_min (by linarith [hε₀.2]) (by linarith [hε₀.1])) three_pos
  let r₀ : ℝ := min δ₁ δ₂
  have hr₀ : 0 < r₀ := lt_min hδ₁ hδ₂
  have h3r1 : 3 * r₀ ≤ σ₀ := by
    have : r₀ ≤ δ₁ := min_le_left _ _
    dsimp [δ₁] at this; linarith
  have h3r2 : 3 * r₀ ≤ min (1 - ε₀) (1 + ε₀) := by
    have : r₀ ≤ δ₂ := min_le_right _ _
    dsimp [δ₂] at this; linarith
  let δ_b : ℝ := min 1 r₀
  have hδ_b : 0 < δ_b := lt_min zero_lt_one hr₀
  have hδ_b_le1 : δ_b ≤ 1 := min_le_left _ _
  let ω : Set (EuclideanSpace ℝ (Fin 3)) := ball τ₀ (2 * r₀)
  let K : Set (EuclideanSpace ℝ (Fin 3)) := closedBall τ₀ (2 * r₀)
  have hK_sub : K ⊆ esepParamSpace := by
    intro τ hτ
    have hd : ‖τ - τ₀‖ ≤ 2 * r₀ := by rwa [← dist_eq_norm, ← mem_closedBall]
    have h1 : |τ 1 - σ₀| ≤ 2 * r₀ := (PiLp.norm_apply_le (τ - τ₀) 1).trans hd
    have h2 : |τ 2 - ε₀| ≤ 2 * r₀ := (PiLp.norm_apply_le (τ - τ₀) 2).trans hd
    rw [abs_le] at h1 h2
    refine ⟨by linarith, ⟨?_, ?_⟩⟩
    · linarith [min_le_right (1 - ε₀) (1 + ε₀)]
    · linarith [min_le_left (1 - ε₀) (1 + ε₀)]
  have hK_bounds : ∀ τ ∈ K, δ_b ≤ τ 1 ∧ δ_b ≤ 1 - τ 2 ∧ δ_b ≤ 1 + τ 2 := by
    intro τ hτ
    have hd : ‖τ - τ₀‖ ≤ 2 * r₀ := by rwa [← dist_eq_norm, ← mem_closedBall]
    have h1 : |τ 1 - σ₀| ≤ 2 * r₀ := (PiLp.norm_apply_le (τ - τ₀) 1).trans hd
    have h2 : |τ 2 - ε₀| ≤ 2 * r₀ := (PiLp.norm_apply_le (τ - τ₀) 2).trans hd
    rw [abs_le] at h1 h2
    have hδ_b_ler : δ_b ≤ r₀ := min_le_right _ _
    refine ⟨by linarith, ?_, ?_⟩
    · linarith [min_le_left (1 - ε₀) (1 + ε₀)]
    · linarith [min_le_right (1 - ε₀) (1 + ε₀)]
  have hω_sub : ω ⊆ esepParamSpace := ball_subset_closedBall.trans hK_sub
  obtain ⟨Cφ, hCφ_nn, hCφ⟩ := esn_phi_bound_on_ball hK_sub
  let C_smooth : ℝ := Cφ + Cφ * ((2 + 2 * (2 * r₀) ^ 2) + 3 * (2 + 4 * r₀) + 3 * 2)
  let M_smooth : ℝ → ℝ := fun x ↦ C_smooth * (1 + |x - θ₀| ^ 2)
  let C_lip : ℝ := 9 * (3 / δ_b ^ 6 * (1 + (1 + r₀) + (2 + 2 * r₀ ^ 2)))
  let L_seam : ℝ → ℝ := fun x ↦ C_lip * (1 + |x - θ₀| ^ 2)
  have hint_quad (C : ℝ) : Integrable (fun x ↦ C * (1 + |x - θ₀| ^ 2))
      (paramMeasure (esepParamDensity 2) volume τ₀) := by
    rw [paramMeasure_esepParamDensity, hτ₀_0, hτ₀_1, hτ₀_2]
    have : IsProbabilityMeasure (esepMeasure θ₀ σ₀ ε₀ 2) :=
      isProbabilityMeasure_esepMeasure hσ₀ hε₀ two_pos
    have h2 : Integrable (fun x ↦ |x - θ₀| ^ 2) (esepMeasure θ₀ σ₀ ε₀ 2) := by
      simpa [Real.rpow_two] using
        integrable_abs_sub_rpow_esepMeasure hσ₀ hε₀ two_pos (by norm_num : (-1 : ℝ) < 2)
    exact ((integrable_const (1 : ℝ)).add h2).const_mul C
  refine ⟨ω, M_smooth, L_seam, ?_⟩
  refine {
    measurable_density := fun τ _ ↦ measurable_esepPDFReal _ _ _ _
    integrable_density := fun τ _ ↦ integrable_esepPDFReal _ _ _ _
    integral_density_eq_one := fun τ hτ ↦ integral_esepPDFReal hτ.1 hτ.2 two_pos
    identifiable := esn_identifiable
    measurableSet_support := MeasurableSet.univ
    pos_iff_mem_support := fun τ hτ x ↦ iff_of_true trivial (esepPDFReal_pos hτ.1 hτ.2 two_pos x)
    eq_zero_of_notMem_support := fun _ _ _ h ↦ (h trivial).elim
    subset_param := hω_sub
    isOpen_nhd := isOpen_ball
    mem_nhd := mem_ball_self (by positivity)
    differentiableAt_log := fun x _ τ hτ ↦
      differentiableAt_log_esepParamDensity (by norm_num) (hω_sub hτ) x
    continuousOn_score := fun x _ ↦
      esn_continuousOn_score hδ_b hδ_b_le1 hK_sub hK_bounds x
    measurable_seam := by
      have h : (fun x : ℝ ↦ |x - θ₀|) = (fun x : ℝ ↦ (0 : ℝ) + |x - θ₀|) := by
        ext x; exact (zero_add _).symm
      rw [h]
      exact measurable_const.add (continuous_id.sub continuous_const).abs.measurable
    seam_nonneg := fun x ↦ abs_nonneg _
    ae_seam_pos := by
      rw [paramMeasure_esepParamDensity, hτ₀_0, hτ₀_1, hτ₀_2, esepMeasure_def]
      refine (MeasureTheory.withDensity_absolutelyContinuous _ _) ?_
      have h_eq : {x : ℝ | (fun x ↦ 0 < |x - θ₀|) x}ᶜ = {θ₀} := by ext a; simp [sub_eq_zero]
      change volume {x : ℝ | (fun x ↦ 0 < |x - θ₀|) x}ᶜ = 0
      rw [h_eq, measure_singleton]
    measurable_smooth_bound := by dsimp [M_smooth]; fun_prop
    smooth_bound_nonneg := fun x ↦ by dsimp [M_smooth, C_smooth]; positivity
    integrable_smooth_bound := hint_quad C_smooth
    contDiffOn_off_seam := fun x _ ↦ by
      have hsub : ω ∩ ball τ₀ |x - θ₀| ⊆ {τ ∈ esepParamSpace | τ 0 ≠ x} := by
        intro τ hτ
        refine ⟨hω_sub hτ.1, fun h0 ↦ ?_⟩
        have hτb : τ ∈ ball τ₀ |x - θ₀| := hτ.2
        rw [mem_ball, dist_eq_norm] at hτb
        have hd : |τ 0 - θ₀| < |x - θ₀| := (PiLp.norm_apply_le (τ - τ₀) 0).trans_lt hτb
        rw [h0] at hd; exact lt_irrefl _ hd
      exact (contDiffOn_log_esepParamDensity_off_seam two_pos).mono hsub
    abs_partialDeriv₃_le := fun x _ τ hτ j k l ↦ by
      have hx : τ 0 ≠ x := by
        intro h0
        have hτb : τ ∈ ball τ₀ |x - θ₀| := hτ.2
        rw [mem_ball, dist_eq_norm] at hτb
        have hd : |τ 0 - θ₀| < |x - θ₀| := (PiLp.norm_apply_le (τ - τ₀) 0).trans_lt hτb
        rw [h0] at hd; exact lt_irrefl _ hd
      exact esn_third_deriv_log_le hr₀ hCφ_nn hK_sub (fun _ h ↦ esn_phi_contDiffOn h)
        esn_log_sigma_contDiffOn hCφ x ⟨hτ.1, hx⟩ j k l
    measurable_seam_lip := by dsimp [L_seam]; fun_prop
    seam_lip_nonneg := fun x ↦ by dsimp [L_seam, C_lip]; positivity
    integrable_seam_lip := hint_quad C_lip
    exists_seam_ball := ⟨r₀, hr₀, closedBall_subset_ball (by linarith), fun x _ _ τ₁ hτ₁ τ₂ hτ₂ ↦
      esn_score_seam_lipschitz hr₀ hδ_b hδ_b_le1 hK_sub hK_bounds x hτ₁ hτ₂⟩
    memLp_score_two := (fisherInfoMatrix_esepParamDensity (by norm_num)
      (hω_sub (mem_ball_self (by positivity)))).2.1
    integral_score_eq_zero := (fisherInfoMatrix_esepParamDensity (by norm_num)
      (hω_sub (mem_ball_self (by positivity)))).2.2.1
    integrable_hessian := (fisherInfoMatrix_esepParamDensity (by norm_num)
      (hω_sub (mem_ball_self (by positivity)))).2.2.2.1
    bartlett_identity := fun j k ↦ by
      have hf := fisherInfoMatrix_esepParamDensity (by norm_num : (1 : ℝ) < 2)
        (hω_sub (mem_ball_self (by positivity)))
      rw [hf.1]; exact hf.2.2.2.2 j k
  }

end Papers.arxiv_1707_05857
