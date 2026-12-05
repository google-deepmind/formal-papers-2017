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
public import Papers.arxiv_1707_05857.AsymptoticESGTSeam
public import Papers.arxiv_1707_05857.AsymptoticESGTBartlett

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Seam Regularity for the Exponential Student-t Family

This module proves `isSeamRegularFamily_est`, establishing `IsSeamRegularFamily` across the
location seam `d_seam(x) = |x - θ₀|` for `ESt(θ₀, σ₀, ε₀, ν)` (`arXiv:1707.05857v1`, Section 4.2).
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators

namespace Papers.arxiv_1707_05857

private lemma partialDeriv₁_const_add_open {p : ℕ} {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : IsOpen U) (c : ℝ) {f₁ : EuclideanSpace ℝ (Fin p) → ℝ} (hf₁ : ContDiffOn ℝ 1 f₁ U)
    (m : Fin p) {z : EuclideanSpace ℝ (Fin p)} (hz : z ∈ U) :
    partialDeriv₁ (fun w ↦ c + f₁ w) m z = partialDeriv₁ f₁ m z := by
  have h1' := ((hf₁.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  rw [partialDeriv₁_apply]
  change (fderiv ℝ ((fun _ ↦ c) + f₁) z) (coordBasis m) = _
  rw [((hasFDerivAt_const (x := z) c).add h1').fderiv]
  simp [partialDeriv₁_apply]

private lemma partialDeriv₁_add_open {p : ℕ} {U : Set (EuclideanSpace ℝ (Fin p))} (hU : IsOpen U)
    {f₁ f₂ : EuclideanSpace ℝ (Fin p) → ℝ} (hf₁ : ContDiffOn ℝ 1 f₁ U)
    (hf₂ : ContDiffOn ℝ 1 f₂ U) (m : Fin p) {z : EuclideanSpace ℝ (Fin p)} (hz : z ∈ U) :
    partialDeriv₁ (fun w ↦ f₁ w + f₂ w) m z = partialDeriv₁ f₁ m z + partialDeriv₁ f₂ m z := by
  have h1' := ((hf₁.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  have h2' := ((hf₂.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  rw [partialDeriv₁_apply]
  change (fderiv ℝ (f₁ + f₂) z) (coordBasis m) = _
  rw [(h1'.add h2').fderiv]
  simp [partialDeriv₁_apply]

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

private lemma partialDeriv₁_const_mul_open {p : ℕ} {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : IsOpen U) (c : ℝ) {f₁ : EuclideanSpace ℝ (Fin p) → ℝ} (hf₁ : ContDiffOn ℝ 1 f₁ U)
    (m : Fin p) {z : EuclideanSpace ℝ (Fin p)} (hz : z ∈ U) :
    partialDeriv₁ (fun w ↦ c * f₁ w) m z = c * partialDeriv₁ f₁ m z := by
  have h1' := ((hf₁.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  rw [partialDeriv₁_apply]
  change (fderiv ℝ (c • f₁) z) (coordBasis m) = _
  rw [(h1'.const_smul c).fderiv]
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

private lemma partialDeriv₁_mul_open {p : ℕ} {U : Set (EuclideanSpace ℝ (Fin p))} (hU : IsOpen U)
    {f₁ f₂ : EuclideanSpace ℝ (Fin p) → ℝ} (hf₁ : ContDiffOn ℝ 1 f₁ U)
    (hf₂ : ContDiffOn ℝ 1 f₂ U) (m : Fin p) {z : EuclideanSpace ℝ (Fin p)} (hz : z ∈ U) :
    partialDeriv₁ (fun w ↦ f₁ w * f₂ w) m z =
      partialDeriv₁ f₁ m z * f₂ z + f₁ z * partialDeriv₁ f₂ m z := by
  have h1' := ((hf₁.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  have h2' := ((hf₂.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  rw [partialDeriv₁_apply]
  change (fderiv ℝ (f₁ * f₂) z) (coordBasis m) = _
  rw [(h1'.mul h2').fderiv]
  simp [smul_eq_mul, partialDeriv₁_apply]
  ring

private lemma est_H_contDiffOn {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    ContDiffOn ℝ 3 (fun τ : EuclideanSpace ℝ (Fin 3) ↦
      (1 - sgn * τ 2) ^ (-2 : ℤ) * (τ 1) ^ (-2 : ℤ)) estParamSpace := by
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff (n := (3 : WithTop ℕ∞))
  have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff (n := (3 : WithTop ℕ∞))
  have h1 : ContDiffOn ℝ 3 (fun τ : EuclideanSpace ℝ (Fin 3) ↦ (1 - sgn * τ 2) ^ (-2 : ℤ))
      estParamSpace := by
    simp only [_root_.zpow_neg, zpow_two, ← sq]
    exact (((contDiff_const.sub (contDiff_const.mul hp2)).pow 2).contDiffOn.inv
      (s := estParamSpace) fun τ hτ ↦ pow_ne_zero 2 (by
        change 1 - sgn * τ 2 ≠ 0
        rcases hsgn with rfl | rfl <;> linarith [hτ.2.1, hτ.2.2]))
  have h2 : ContDiffOn ℝ 3 (fun τ : EuclideanSpace ℝ (Fin 3) ↦ (τ 1) ^ (-2 : ℤ))
      estParamSpace := by
    simp only [_root_.zpow_neg, zpow_two, ← sq]
    exact ((hp1.pow 2).contDiffOn.inv (s := estParamSpace) fun _ hτ ↦ pow_ne_zero 2 hτ.1.ne')
  exact h1.mul h2

private lemma est_Q_pos {ν x sgn : ℝ} (hν : 0 < ν) (hsgn : sgn = 1 ∨ sgn = -1)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ estParamSpace) :
    0 < 1 + ν⁻¹ * ((x - z 0) ^ 2 * ((1 - sgn * z 2) ^ (-2 : ℤ) * (z 1) ^ (-2 : ℤ))) := by
  have hs : 0 < 1 - sgn * z 2 := by
    rcases hsgn with rfl | rfl <;> linarith [hz.2.1, hz.2.2]
  have h1 : 0 ≤ (1 - sgn * z 2) ^ (-2 : ℤ) := zpow_nonneg hs.le _
  have h2 : 0 ≤ (z 1) ^ (-2 : ℤ) := zpow_nonneg hz.1.le _
  linarith [show 0 ≤ ν⁻¹ * ((x - z 0) ^ 2 *
    ((1 - sgn * z 2) ^ (-2 : ℤ) * (z 1) ^ (-2 : ℤ))) by positivity]

private lemma est_log_eq_off_seam {ν x sgn : ℝ} (hν : 0 < ν) (hsgn : sgn = 1 ∨ sgn = -1) :
    EqOn (fun z ↦ Real.log (estParamDensity ν z x))
      (fun z ↦ Real.log (estNormalizingConst ν) - Real.log (z 1) -
        ((ν + 1) / 2) * Real.log (1 + ν⁻¹ * ((x - z 0) ^ 2 *
          ((1 - sgn * z 2) ^ (-2 : ℤ) * (z 1) ^ (-2 : ℤ)))))
      {z : EuclideanSpace ℝ (Fin 3) | 0 < z 1 ∧ z 2 ∈ Ioo (-1) 1 ∧ 0 < sgn * (x - z 0)} := by
  intro z hz
  dsimp only
  rw [estParamDensity_def, ← estSingleLogLik_eq_log_pdf hz.1 hz.2.1 hν, estSingleLogLik_def]
  have hlog_c : Real.log (estNormalizingConst ν / z 1) =
      Real.log (estNormalizingConst ν) - Real.log (z 1) :=
    Real.log_div (estNormalizingConst_pos hν).ne' hz.1.ne'
  have hsgn_z : Real.sign (x - z 0) = sgn := by
    have hp : 0 < sgn * (x - z 0) := hz.2.2
    rcases hsgn with h1 | h2
    · rw [h1] at hp ⊢; exact Real.sign_of_pos (by linarith)
    · rw [h2] at hp ⊢; exact Real.sign_of_neg (by linarith)
  have hskew : skewScaleFactor (z 2) (x - z 0) = 1 - sgn * z 2 := by
    rw [skewScaleFactor_def, hsgn_z, mul_comm]
  have hs_pos : 0 < 1 - sgn * z 2 := by rw [← hskew]; exact skewScaleFactor_pos hz.2.1 _
  have hz2_eq : ∀ t : ℝ, t ^ (-2 : ℤ) = (t * t)⁻¹ := fun t ↦ by
    rw [_root_.zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, sq]
  have hq_eq : 1 + (x - z 0) ^ 2 / (ν * skewScaleFactor (z 2) (x - z 0) ^ 2 * z 1 ^ 2) =
      1 + ν⁻¹ * ((x - z 0) ^ 2 * ((1 - sgn * z 2) ^ (-2 : ℤ) * (z 1) ^ (-2 : ℤ))) := by
    rw [hskew, hz2_eq, hz2_eq]
    field_simp [hν.ne', hs_pos.ne', hz.1.ne']
  have hconst_div :
      Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * z 1 * Real.Gamma (ν / 2)) =
        estNormalizingConst ν / z 1 := by
    rw [estNormalizingConst_def]; ring
  rw [hconst_div, hlog_c, hq_eq]

private lemma contDiffOn_log_estParamDensity_off_seam {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    ContDiffOn ℝ 3 (fun τ ↦ Real.log (estParamDensity ν τ x))
      {τ ∈ estParamSpace | τ 0 ≠ x} := by
  intro τ hτ
  let sgn : ℝ := Real.sign (x - τ 0)
  have hsgn_lin : sgn = 1 ∨ sgn = -1 := by
    rcases (sub_ne_zero.mpr (Ne.symm hτ.2)).lt_or_gt with hneg | hpos
    · exact Or.inr (Real.sign_of_neg hneg)
    · exact Or.inl (Real.sign_of_pos hpos)
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    {z | 0 < z 1 ∧ z 2 ∈ Ioo (-1) 1 ∧ 0 < sgn * (x - z 0)}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).inter
      ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).inter
        (isOpen_lt continuous_const (continuous_const.mul
          (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous))))
  have hτ_U : τ ∈ U := by
    refine ⟨hτ.1.1, hτ.1.2, ?_⟩
    dsimp [sgn]
    rcases (sub_ne_zero.mpr (Ne.symm hτ.2)).lt_or_gt with hneg | hpos
    · rw [Real.sign_of_neg hneg]; linarith
    · rw [Real.sign_of_pos hpos]; linarith
  let H (z : EuclideanSpace ℝ (Fin 3)) : ℝ := (1 - sgn * z 2) ^ (-2 : ℤ) * (z 1) ^ (-2 : ℤ)
  let Q (z : EuclideanSpace ℝ (Fin 3)) : ℝ := 1 + ν⁻¹ * ((x - z 0) ^ 2 * H z)
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff (n := (3 : WithTop ℕ∞))
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff (n := (3 : WithTop ℕ∞))
  have hQ_cd : ContDiffOn ℝ 3 Q estParamSpace :=
    contDiff_const.contDiffOn.add (contDiff_const.contDiffOn.mul
      (((contDiff_const.sub hp0).pow 2).contDiffOn.mul (est_H_contDiffOn hsgn_lin)))
  have hlog_cd : ContDiffOn ℝ 3 (fun z : EuclideanSpace ℝ (Fin 3) ↦ Real.log (z 1))
      estParamSpace :=
    ContDiffOn.log hp1.contDiffOn fun _ hz ↦ hz.1.ne'
  have hg_cd : ContDiffOn ℝ 3 (fun z ↦ Real.log (estNormalizingConst ν) - Real.log (z 1) -
      ((ν + 1) / 2) * Real.log (Q z)) estParamSpace :=
    (contDiff_const.contDiffOn.sub hlog_cd).sub
      (contDiff_const.contDiffOn.mul
        (ContDiffOn.log hQ_cd fun z hz ↦ (est_Q_pos hν hsgn_lin hz).ne'))
  have hU_sub : U ⊆ estParamSpace := fun _ h ↦ ⟨h.1, h.2.1⟩
  have heq := est_log_eq_off_seam (ν := ν) (x := x) hν hsgn_lin
  exact ((((hg_cd.mono hU_sub) τ hτ_U).congr heq (heq hτ_U)).contDiffAt
    (hU_open.mem_nhds hτ_U)).contDiffWithinAt

private lemma est_third_deriv_log_le {ν θ₀ σ₀ ε₀ r₀ δ_b CH : ℝ}
    (hν : 0 < ν) (hσ₀ : 0 < σ₀) (hr₀ : 0 < r₀) (hδ_b : 0 < δ_b) (hCH_nn : 0 ≤ CH)
    (hK_sub : closedBall (toLp 2 ![θ₀, σ₀, ε₀]) (2 * r₀) ⊆ estParamSpace)
    (hK_bounds : ∀ τ ∈ closedBall (toLp 2 ![θ₀, σ₀, ε₀]) (2 * r₀),
      δ_b ≤ τ 1 ∧ τ 1 ≤ σ₀ + 2 * r₀ ∧ δ_b ≤ 1 - τ 2 ∧ δ_b ≤ 1 + τ 2)
    (hH_cd : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ContDiffOn ℝ 3 (fun τ : EuclideanSpace ℝ (Fin 3) ↦
        (1 - sgn * τ 2) ^ (-2 : ℤ) * (τ 1) ^ (-2 : ℤ)) estParamSpace)
    (hlog_cd : ContDiffOn ℝ 3 (fun τ : EuclideanSpace ℝ (Fin 3) ↦ Real.log (τ 1))
      estParamSpace)
    (hCH : ∀ sgn ∈ ({1, -1} : Set ℝ),
      ∀ τ ∈ closedBall (toLp 2 ![θ₀, σ₀, ε₀]) (2 * r₀), ∀ j k l : Fin 3,
        |(1 - sgn * τ 2) ^ (-2 : ℤ) * (τ 1) ^ (-2 : ℤ)| ≤ CH ∧
        |partialDeriv₁ (fun z : EuclideanSpace ℝ (Fin 3) ↦
          (1 - sgn * z 2) ^ (-2 : ℤ) * (z 1) ^ (-2 : ℤ)) j τ| ≤ CH ∧
        |partialDeriv₂ (fun z : EuclideanSpace ℝ (Fin 3) ↦
          (1 - sgn * z 2) ^ (-2 : ℤ) * (z 1) ^ (-2 : ℤ)) j k τ| ≤ CH ∧
        |partialDeriv₃ (fun z : EuclideanSpace ℝ (Fin 3) ↦
          (1 - sgn * z 2) ^ (-2 : ℤ) * (z 1) ^ (-2 : ℤ)) j k l τ| ≤ CH ∧
        |partialDeriv₃ (fun z ↦ Real.log (z 1)) j k l τ| ≤ CH)
    (x : ℝ) {τ : EuclideanSpace ℝ (Fin 3)}
    (hτ : τ ∈ ball (toLp 2 ![θ₀, σ₀, ε₀]) (2 * r₀) ∩ {z | z 0 ≠ x})
    (j k l : Fin 3) :
    |partialDeriv₃ (fun z ↦ Real.log (estParamDensity ν z x)) j k l τ| ≤
      CH + ((ν + 1) / 2) *
        (ν⁻¹ * CH * (6 + 6 * (2 * (σ₀ + 2 * r₀)) + (2 * (σ₀ + 2 * r₀)) ^ 2) * max 1 ν +
          3 * ((ν⁻¹ * CH) ^ 2 * (4 * (2 * (σ₀ + 2 * r₀)) + 10 * (2 * (σ₀ + 2 * r₀)) ^ 2 +
            6 * (2 * (σ₀ + 2 * r₀)) ^ 3 + (2 * (σ₀ + 2 * r₀)) ^ 4) * max 1 (ν ^ 2)) +
          2 * ((ν⁻¹ * CH) ^ 3 * (8 * (2 * (σ₀ + 2 * r₀)) ^ 3 + 12 * (2 * (σ₀ + 2 * r₀)) ^ 4 +
            6 * (2 * (σ₀ + 2 * r₀)) ^ 5 + (2 * (σ₀ + 2 * r₀)) ^ 6) * max 1 (ν ^ 3))) := by
  let τ₀ : EuclideanSpace ℝ (Fin 3) := toLp 2 ![θ₀, σ₀, ε₀]
  let ω : Set (EuclideanSpace ℝ (Fin 3)) := ball τ₀ (2 * r₀)
  let K : Set (EuclideanSpace ℝ (Fin 3)) := closedBall τ₀ (2 * r₀)
  have hω_sub : ω ⊆ estParamSpace := ball_subset_closedBall.trans hK_sub
  let H (sgn : ℝ) (τ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
    (1 - sgn * τ 2) ^ (-2 : ℤ) * (τ 1) ^ (-2 : ℤ)
  let B_scale : ℝ := 2 * (σ₀ + 2 * r₀)
  have hB_scale : 0 < B_scale := by dsimp [B_scale]; positivity
  let R1 : ℝ := max 1 ν
  let R2 : ℝ := max 1 (ν ^ 2)
  let R3 : ℝ := max 1 (ν ^ 3)
  let C_Q3 : ℝ := ν⁻¹ * CH * (6 + 6 * B_scale + B_scale ^ 2) * R1
  let C_Q21 : ℝ :=
    (ν⁻¹ * CH) ^ 2 * (4 * B_scale + 10 * B_scale ^ 2 + 6 * B_scale ^ 3 + B_scale ^ 4) * R2
  let C_Q111 : ℝ :=
    (ν⁻¹ * CH) ^ 3 * (8 * B_scale ^ 3 + 12 * B_scale ^ 4 + 6 * B_scale ^ 5 + B_scale ^ 6) * R3
  let C_smooth : ℝ := CH + ((ν + 1) / 2) * (C_Q3 + 3 * C_Q21 + 2 * C_Q111)
  let M_smooth : ℝ → ℝ := fun _ ↦ C_smooth
  have hK_τ : τ ∈ K := ball_subset_closedBall hτ.1
  let sgn : ℝ := Real.sign (x - τ 0)
  have hsgn_lin : sgn = 1 ∨ sgn = -1 := by
    rcases (sub_ne_zero.mpr (Ne.symm hτ.2)).lt_or_gt with hneg | hpos
    · exact Or.inr (Real.sign_of_neg hneg)
    · exact Or.inl (Real.sign_of_pos hpos)
  have hsgn_mem : sgn ∈ ({1, -1} : Set ℝ) := by simpa using hsgn_lin
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    {z | 0 < z 1 ∧ z 2 ∈ Ioo (-1) 1 ∧ 0 < sgn * (x - z 0)}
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
  have hU_sub : U ⊆ estParamSpace := fun _ h ↦ ⟨h.1, h.2.1⟩
  let Q (z : EuclideanSpace ℝ (Fin 3)) : ℝ := 1 + ν⁻¹ * ((x - z 0) ^ 2 * H sgn z)
  have hQ_cd : ContDiffOn ℝ 3 Q U :=
    (contDiff_const.contDiffOn.add (contDiff_const.contDiffOn.mul
      ((((contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).pow
        2).contDiffOn).mul (hH_cd sgn hsgn_lin)))).mono hU_sub
  have hQ_pos : ∀ z ∈ U, 0 < Q z := fun _ hz ↦ est_Q_pos hν hsgn_lin (hU_sub hz)
  have heq : EqOn (fun z ↦ Real.log (estParamDensity ν z x))
      (fun z ↦ Real.log (estNormalizingConst ν) - Real.log (z 1) -
        ((ν + 1) / 2) * Real.log (Q z)) U :=
    est_log_eq_off_seam (ν := ν) (x := x) hν hsgn_lin
  have hp3_split : partialDeriv₃ (fun z ↦ Real.log (estParamDensity ν z x)) j k l τ =
      -partialDeriv₃ (fun z ↦ Real.log (z 1)) j k l τ -
        ((ν + 1) / 2) * partialDeriv₃ (fun z ↦ Real.log (Q z)) j k l τ := by
    rw [partialDeriv₃_congr_of_eqOn hU_open heq j k l hτ_U]
    have hlog_U : ContDiffOn ℝ 3 (fun z : EuclideanSpace ℝ (Fin 3) ↦ Real.log (z 1)) U :=
      hlog_cd.mono hU_sub
    have hlogQ_U : ContDiffOn ℝ 3 (fun z ↦ Real.log (Q z)) U :=
      ContDiffOn.log hQ_cd fun z hz ↦ (hQ_pos z hz).ne'
    have hcdA : ContDiffOn ℝ 3 (fun z : EuclideanSpace ℝ (Fin 3) ↦
        Real.log (estNormalizingConst ν) - Real.log (z 1)) U :=
      contDiff_const.contDiffOn.sub hlog_U
    have hcdB : ContDiffOn ℝ 3 (fun z ↦ ((ν + 1) / 2) * Real.log (Q z)) U :=
      contDiff_const.contDiffOn.mul hlogQ_U
    have hp1_l : ContDiffOn ℝ 2 (partialDeriv₁ (fun z : EuclideanSpace ℝ (Fin 3) ↦
        Real.log (z 1)) j) U :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis j)).contDiff.comp_contDiffOn
        (hlog_U.fderiv_of_isOpen hU_open (by norm_num))
    have hp1_lQ : ContDiffOn ℝ 2 (partialDeriv₁ (fun z ↦ Real.log (Q z)) j) U :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis j)).contDiff.comp_contDiffOn
        (hlogQ_U.fderiv_of_isOpen hU_open (by norm_num))
    have hev2 : partialDeriv₂ (fun z ↦ Real.log (estNormalizingConst ν) - Real.log (z 1) -
        ((ν + 1) / 2) * Real.log (Q z)) j k =ᶠ[𝓝 τ]
        fun z ↦ -partialDeriv₂ (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.log (w 1)) j k z -
          ((ν + 1) / 2) * partialDeriv₂ (fun w ↦ Real.log (Q w)) j k z := by
      filter_upwards [hU_open.mem_nhds hτ_U] with z hz
      have hev1 : partialDeriv₁ (fun w ↦ Real.log (estNormalizingConst ν) - Real.log (w 1) -
          ((ν + 1) / 2) * Real.log (Q w)) j =ᶠ[𝓝 z]
          fun w ↦ -partialDeriv₁ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.log (y 1)) j w -
            ((ν + 1) / 2) * partialDeriv₁ (fun y ↦ Real.log (Q y)) j w := by
        filter_upwards [hU_open.mem_nhds hz] with w hw
        rw [partialDeriv₁_sub_open hU_open (hcdA.of_le (by norm_num))
            (hcdB.of_le (by norm_num)) j hw,
          partialDeriv₁_sub_open hU_open contDiff_const.contDiffOn
            (hlog_U.of_le (by norm_num)) j hw,
          partialDeriv₁_const_mul_open hU_open ((ν + 1) / 2) (hlogQ_U.of_le (by norm_num)) j hw]
        simp [partialDeriv₁_apply]
      have h1_neg : ContDiffOn ℝ 2 (fun w ↦ -partialDeriv₁ (fun y : EuclideanSpace ℝ (Fin 3) ↦
          Real.log (y 1)) j w) U := hp1_l.neg
      have h1_cm : ContDiffOn ℝ 2 (fun w ↦ ((ν + 1) / 2) *
          partialDeriv₁ (fun y ↦ Real.log (Q y)) j w) U := contDiff_const.contDiffOn.mul hp1_lQ
      rw [partialDeriv₂_apply, hev1.fderiv_eq, ← partialDeriv₁_apply,
        partialDeriv₁_sub_open hU_open (h1_neg.of_le (by norm_num))
          (h1_cm.of_le (by norm_num)) k hz,
        partialDeriv₁_neg_open hU_open (hp1_l.of_le (by norm_num)) k hz,
        partialDeriv₁_const_mul_open hU_open ((ν + 1) / 2) (hp1_lQ.of_le (by norm_num)) k hz]
      rfl
    have hp2_l : ContDiffOn ℝ 1 (partialDeriv₂ (fun z : EuclideanSpace ℝ (Fin 3) ↦
        Real.log (z 1)) j k) U :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis k)).contDiff.comp_contDiffOn
        (hp1_l.fderiv_of_isOpen hU_open (by norm_num))
    have hp2_lQ : ContDiffOn ℝ 1 (partialDeriv₂ (fun z ↦ Real.log (Q z)) j k) U :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis k)).contDiff.comp_contDiffOn
        (hp1_lQ.fderiv_of_isOpen hU_open (by norm_num))
    have hp2_neg : ContDiffOn ℝ 1 (fun z ↦ -partialDeriv₂ (fun w : EuclideanSpace ℝ (Fin 3) ↦
        Real.log (w 1)) j k z) U := hp2_l.neg
    have hp2_cm : ContDiffOn ℝ 1 (fun z ↦ ((ν + 1) / 2) *
        partialDeriv₂ (fun w ↦ Real.log (Q w)) j k z) U := contDiff_const.contDiffOn.mul hp2_lQ
    rw [partialDeriv₃_apply, hev2.fderiv_eq, ← partialDeriv₁_apply,
      partialDeriv₁_sub_open hU_open hp2_neg hp2_cm l hτ_U,
      partialDeriv₁_neg_open hU_open hp2_l l hτ_U,
      partialDeriv₁_const_mul_open hU_open ((ν + 1) / 2) hp2_lQ l hτ_U]
    rfl
  let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ (x - z 0) ^ 2
  have h0_fd (w : EuclideanSpace ℝ (Fin 3)) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ x - y 0)
        (-EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_sub x
  have hψ_cd : ContDiffOn ℝ 2 ψ U :=
    ((contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).pow 2).contDiffOn
  have hH_U : ContDiffOn ℝ 2 (H sgn) U := ((hH_cd sgn hsgn_lin).mono hU_sub).of_le (by norm_num)
  have hQ_p1 (m : Fin 3) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ U) :
      partialDeriv₁ Q m z =
        ν⁻¹ * (partialDeriv₁ ψ m z * H sgn z + ψ z * partialDeriv₁ (H sgn) m z) := by
    have hψ1 : ContDiffOn ℝ 1 ψ U := hψ_cd.of_le (by norm_num)
    have hH1 : ContDiffOn ℝ 1 (H sgn) U := hH_U.of_le (by norm_num)
    have hmul_cd : ContDiffOn ℝ 1 (fun w ↦ ψ w * H sgn w) U := hψ1.mul hH1
    have hcm_cd : ContDiffOn ℝ 1 (fun w ↦ ν⁻¹ * (ψ w * H sgn w)) U :=
      contDiff_const.contDiffOn.mul hmul_cd
    change partialDeriv₁ (fun w ↦ 1 + ν⁻¹ * (ψ w * H sgn w)) m z = _
    rw [partialDeriv₁_const_add_open hU_open 1 hcm_cd m hz,
      partialDeriv₁_const_mul_open hU_open ν⁻¹ hmul_cd m hz,
      partialDeriv₁_mul_open hU_open hψ1 hH1 m hz]
  have hp1_Q (m : Fin 3) : |partialDeriv₁ Q m τ| ≤
      ν⁻¹ * CH * (2 * |x - τ 0| + |x - τ 0| ^ 2) := by
    have hp1_ψ : |partialDeriv₁ ψ m τ| ≤ 2 * |x - τ 0| := by
      rw [partialDeriv₁_apply, ((h0_fd τ).pow 2).fderiv]
      fin_cases m <;> simp [abs_mul]
    rw [hQ_p1 m hτ_U, abs_mul, abs_of_pos (inv_pos.mpr hν)]
    have bH0 := (hCH sgn hsgn_mem τ hK_τ j k l).1
    have bH1 := (hCH sgn hsgn_mem τ hK_τ m k l).2.1
    have hsum : |partialDeriv₁ ψ m τ * H sgn τ + ψ τ * partialDeriv₁ (H sgn) m τ| ≤
        CH * (2 * |x - τ 0| + |x - τ 0| ^ 2) := by
      have ha : |partialDeriv₁ ψ m τ * H sgn τ + ψ τ * partialDeriv₁ (H sgn) m τ| ≤
          |partialDeriv₁ ψ m τ| * |H sgn τ| + |x - τ 0| ^ 2 * |partialDeriv₁ (H sgn) m τ| := by
        calc
          |partialDeriv₁ ψ m τ * H sgn τ + ψ τ * partialDeriv₁ (H sgn) m τ|
              ≤ |partialDeriv₁ ψ m τ * H sgn τ| + |ψ τ * partialDeriv₁ (H sgn) m τ| :=
            abs_add_le _ _
          _ = |partialDeriv₁ ψ m τ| * |H sgn τ| + |x - τ 0| ^ 2 * |partialDeriv₁ (H sgn) m τ| := by
            rw [abs_mul (partialDeriv₁ ψ m τ), abs_mul (ψ τ)]; dsimp [ψ]; rw [abs_pow]
      have q1 : |partialDeriv₁ ψ m τ| * |H sgn τ| ≤ (2 * |x - τ 0|) * CH :=
        mul_le_mul hp1_ψ bH0 (abs_nonneg _) (by positivity)
      have q2 : |x - τ 0| ^ 2 * |partialDeriv₁ (H sgn) m τ| ≤ |x - τ 0| ^ 2 * CH :=
        mul_le_mul_of_nonneg_left bH1 (sq_nonneg _)
      linarith
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hν.le)).trans_eq (by ring)
  have hp2_Q (m n : Fin 3) : |partialDeriv₂ Q m n τ| ≤
      ν⁻¹ * CH * (2 + 4 * |x - τ 0| + |x - τ 0| ^ 2) := by
    have hψ1 : ContDiffOn ℝ 1 (partialDeriv₁ ψ m) U :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis m)).contDiff.comp_contDiffOn
        (hψ_cd.fderiv_of_isOpen hU_open (by norm_num))
    have hH1 : ContDiffOn ℝ 1 (partialDeriv₁ (H sgn) m) U :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis m)).contDiff.comp_contDiffOn
        (hH_U.fderiv_of_isOpen hU_open (by norm_num))
    have hev1 : partialDeriv₁ Q m =ᶠ[𝓝 τ]
        fun z ↦ ν⁻¹ * (partialDeriv₁ ψ m z * H sgn z + ψ z * partialDeriv₁ (H sgn) m z) :=
      Filter.eventuallyEq_of_mem (hU_open.mem_nhds hτ_U) fun z hz ↦ hQ_p1 m hz
    have h1_cd := hψ1.mul (hH_U.of_le (by norm_num))
    have h2_cd := (hψ_cd.of_le (by norm_num)).mul hH1
    have hsum_cd := h1_cd.add h2_cd
    rw [partialDeriv₂_apply, hev1.fderiv_eq, ← partialDeriv₁_apply,
      partialDeriv₁_const_mul_open hU_open ν⁻¹ hsum_cd n hτ_U,
      partialDeriv₁_add_open hU_open h1_cd h2_cd n hτ_U,
      partialDeriv₁_mul_open hU_open hψ1 (hH_U.of_le (by norm_num)) n hτ_U,
      partialDeriv₁_mul_open hU_open (hψ_cd.of_le (by norm_num)) hH1 n hτ_U,
      abs_mul, abs_of_pos (inv_pos.mpr hν)]
    have hp1_ψ_m : |partialDeriv₁ ψ m τ| ≤ 2 * |x - τ 0| := by
      rw [partialDeriv₁_apply, ((h0_fd τ).pow 2).fderiv]; fin_cases m <;> simp [abs_mul]
    have hp1_ψ_n : |partialDeriv₁ ψ n τ| ≤ 2 * |x - τ 0| := by
      rw [partialDeriv₁_apply, ((h0_fd τ).pow 2).fderiv]; fin_cases n <;> simp [abs_mul]
    have hp2_ψ_mn : |partialDeriv₂ ψ m n τ| ≤ 2 := by
      have hp1_fn : partialDeriv₁ ψ m = fun w ↦ if m = 0 then -2 * (x - w 0) else 0 := by
        ext w
        rw [partialDeriv₁_apply, ((h0_fd w).pow 2).fderiv]; fin_cases m <;> simp
      rw [partialDeriv₂_apply, hp1_fn]
      split_ifs with hm
      · subst hm
        have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ -2 * (x - w 0))
            ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) τ := by
          refine ((h0_fd τ).const_mul (-2 : ℝ)).congr_fderiv ?_
          ext v; simp
        rw [hd.fderiv]; fin_cases n <;> simp
      · simp
    have bH0 := (hCH sgn hsgn_mem τ hK_τ j k l).1
    have bH1m := (hCH sgn hsgn_mem τ hK_τ m k l).2.1
    have bH1n := (hCH sgn hsgn_mem τ hK_τ n k l).2.1
    have bH2 := (hCH sgn hsgn_mem τ hK_τ m n l).2.2.1
    have ha1 := abs_add_le
      (partialDeriv₂ ψ m n τ * H sgn τ + partialDeriv₁ ψ m τ * partialDeriv₁ (H sgn) n τ)
      (partialDeriv₁ ψ n τ * partialDeriv₁ (H sgn) m τ + ψ τ * partialDeriv₂ (H sgn) m n τ)
    have ha2 := abs_add_le (partialDeriv₂ ψ m n τ * H sgn τ)
      (partialDeriv₁ ψ m τ * partialDeriv₁ (H sgn) n τ)
    have ha3 := abs_add_le (partialDeriv₁ ψ n τ * partialDeriv₁ (H sgn) m τ)
      (ψ τ * partialDeriv₂ (H sgn) m n τ)
    have m1 : |partialDeriv₂ ψ m n τ * H sgn τ| ≤ 2 * CH :=
      (abs_mul _ _).trans_le (mul_le_mul hp2_ψ_mn bH0 (abs_nonneg _) zero_le_two)
    have m2 : |partialDeriv₁ ψ m τ * partialDeriv₁ (H sgn) n τ| ≤ (2 * |x - τ 0|) * CH :=
      (abs_mul _ _).trans_le (mul_le_mul hp1_ψ_m bH1n (abs_nonneg _) (by positivity))
    have m3 : |partialDeriv₁ ψ n τ * partialDeriv₁ (H sgn) m τ| ≤ (2 * |x - τ 0|) * CH :=
      (abs_mul _ _).trans_le (mul_le_mul hp1_ψ_n bH1m (abs_nonneg _) (by positivity))
    have m4 : |ψ τ * partialDeriv₂ (H sgn) m n τ| ≤ |x - τ 0| ^ 2 * CH := by
      rw [abs_mul]; dsimp [ψ]; rw [abs_pow]
      exact mul_le_mul_of_nonneg_left bH2 (sq_nonneg _)
    have hcomm : partialDeriv₁ (partialDeriv₁ ψ m) n τ * H sgn τ +
          partialDeriv₁ ψ m τ * partialDeriv₁ (H sgn) n τ +
          (partialDeriv₁ ψ n τ * partialDeriv₁ (H sgn) m τ +
            ψ τ * partialDeriv₁ (partialDeriv₁ (H sgn) m) n τ) =
        (partialDeriv₂ ψ m n τ * H sgn τ + partialDeriv₁ ψ m τ * partialDeriv₁ (H sgn) n τ) +
          (partialDeriv₁ ψ n τ * partialDeriv₁ (H sgn) m τ +
            ψ τ * partialDeriv₂ (H sgn) m n τ) := by
      simp only [partialDeriv₂_apply, partialDeriv₁_apply]
    rw [hcomm, mul_assoc (ν⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hν.le)
    linarith
  have hp3_Q : |partialDeriv₃ Q j k l τ| ≤
      ν⁻¹ * CH * (6 + 6 * |x - τ 0| + |x - τ 0| ^ 2) := by
    have hp2_Q_eq : partialDeriv₂ Q j k =ᶠ[𝓝 τ]
        fun z ↦ ν⁻¹ * partialDeriv₂ (fun w ↦ ψ w * H sgn w) j k z := by
      filter_upwards [hU_open.mem_nhds hτ_U] with z hz
      have h1_eq : partialDeriv₁ Q j =ᶠ[𝓝 z]
          fun w ↦ ν⁻¹ * partialDeriv₁ (fun y ↦ ψ y * H sgn y) j w := by
        filter_upwards [hU_open.mem_nhds hz] with w hw
        have hcd_p : ContDiffOn ℝ 1 (fun y ↦ ψ y * H sgn y) U :=
          (((contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).pow
            2).contDiffOn.mul ((hH_cd sgn hsgn_lin).mono hU_sub)).of_le (by norm_num)
        rw [hQ_p1 j hw, partialDeriv₁_mul_open hU_open (hψ_cd.of_le (by norm_num))
          (hH_U.of_le (by norm_num)) j hw]
      have hcd_p2 : ContDiffOn ℝ 2 (fun y ↦ ψ y * H sgn y) U :=
        (((contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).pow
          2).contDiffOn.mul ((hH_cd sgn hsgn_lin).mono hU_sub)).of_le (by norm_num)
      have hcd_p1 : ContDiffOn ℝ 1 (partialDeriv₁ (fun y ↦ ψ y * H sgn y) j) U :=
        (ContinuousLinearMap.apply ℝ ℝ (coordBasis j)).contDiff.comp_contDiffOn
          (hcd_p2.fderiv_of_isOpen hU_open (by norm_num))
      rw [partialDeriv₂_apply, h1_eq.fderiv_eq, ← partialDeriv₁_apply,
        partialDeriv₁_const_mul_open hU_open ν⁻¹ hcd_p1 k hz]
      rfl
    have hcd_p3 : ContDiffOn ℝ 3 (fun y ↦ ψ y * H sgn y) U :=
      ((contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).pow
        2).contDiffOn.mul ((hH_cd sgn hsgn_lin).mono hU_sub)
    have hcd_p1 : ContDiffOn ℝ 2 (partialDeriv₁ (fun y ↦ ψ y * H sgn y) j) U :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis j)).contDiff.comp_contDiffOn
        (hcd_p3.fderiv_of_isOpen hU_open (by norm_num))
    have hcd_p2 : ContDiffOn ℝ 1 (partialDeriv₂ (fun y ↦ ψ y * H sgn y) j k) U :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis k)).contDiff.comp_contDiffOn
        (hcd_p1.fderiv_of_isOpen hU_open (by norm_num))
    rw [partialDeriv₃_apply, hp2_Q_eq.fderiv_eq, ← partialDeriv₁_apply,
      partialDeriv₁_const_mul_open hU_open ν⁻¹ hcd_p2 l hτ_U]
    change |ν⁻¹ * partialDeriv₃ (fun y ↦ ψ y * H sgn y) j k l τ| ≤ _
    rw [partialDeriv₃_mul_left_sq hU_open x ((hH_cd sgn hsgn_lin).mono hU_sub) j k l hτ_U,
      abs_mul, abs_of_pos (inv_pos.mpr hν)]
    have hp1_ψ_b (m : Fin 3) : |partialDeriv₁ ψ m τ| ≤ 2 * |x - τ 0| := by
      rw [partialDeriv₁_apply, ((h0_fd τ).pow 2).fderiv]; fin_cases m <;> simp [abs_mul]
    have hp2_ψ_b (m n : Fin 3) : |partialDeriv₂ ψ m n τ| ≤ 2 := by
      have hp1_fn : partialDeriv₁ ψ m = fun w ↦ if m = 0 then -2 * (x - w 0) else 0 := by
        ext w
        rw [partialDeriv₁_apply, ((h0_fd w).pow 2).fderiv]; fin_cases m <;> simp
      rw [partialDeriv₂_apply, hp1_fn]
      split_ifs with hm
      · subst hm
        have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ -2 * (x - w 0))
            ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) τ := by
          refine ((h0_fd τ).const_mul (-2 : ℝ)).congr_fderiv ?_
          ext v; simp
        rw [hd.fderiv]; fin_cases n <;> simp
      · simp
    have b1 := (hCH sgn hsgn_mem τ hK_τ j k l).2.1
    have b2 := (hCH sgn hsgn_mem τ hK_τ k k l).2.1
    have b3 := (hCH sgn hsgn_mem τ hK_τ l k l).2.1
    have b4 := (hCH sgn hsgn_mem τ hK_τ k l l).2.2.1
    have b5 := (hCH sgn hsgn_mem τ hK_τ j l l).2.2.1
    have b6 := (hCH sgn hsgn_mem τ hK_τ j k l).2.2.1
    have b7 := (hCH sgn hsgn_mem τ hK_τ j k l).2.2.2.1
    have ha1 := abs_add_le
      (partialDeriv₂ ψ j k τ * partialDeriv₁ (H sgn) l τ +
        partialDeriv₂ ψ j l τ * partialDeriv₁ (H sgn) k τ +
        partialDeriv₁ ψ j τ * partialDeriv₂ (H sgn) k l τ +
        partialDeriv₂ ψ k l τ * partialDeriv₁ (H sgn) j τ +
        partialDeriv₁ ψ k τ * partialDeriv₂ (H sgn) j l τ +
        partialDeriv₁ ψ l τ * partialDeriv₂ (H sgn) j k τ)
      (ψ τ * partialDeriv₃ (H sgn) j k l τ)
    have ha2 := abs_add_le
      (partialDeriv₂ ψ j k τ * partialDeriv₁ (H sgn) l τ +
        partialDeriv₂ ψ j l τ * partialDeriv₁ (H sgn) k τ +
        partialDeriv₁ ψ j τ * partialDeriv₂ (H sgn) k l τ +
        partialDeriv₂ ψ k l τ * partialDeriv₁ (H sgn) j τ +
        partialDeriv₁ ψ k τ * partialDeriv₂ (H sgn) j l τ)
      (partialDeriv₁ ψ l τ * partialDeriv₂ (H sgn) j k τ)
    have ha3 := abs_add_le
      (partialDeriv₂ ψ j k τ * partialDeriv₁ (H sgn) l τ +
        partialDeriv₂ ψ j l τ * partialDeriv₁ (H sgn) k τ +
        partialDeriv₁ ψ j τ * partialDeriv₂ (H sgn) k l τ +
        partialDeriv₂ ψ k l τ * partialDeriv₁ (H sgn) j τ)
      (partialDeriv₁ ψ k τ * partialDeriv₂ (H sgn) j l τ)
    have ha4 := abs_add_le
      (partialDeriv₂ ψ j k τ * partialDeriv₁ (H sgn) l τ +
        partialDeriv₂ ψ j l τ * partialDeriv₁ (H sgn) k τ +
        partialDeriv₁ ψ j τ * partialDeriv₂ (H sgn) k l τ)
      (partialDeriv₂ ψ k l τ * partialDeriv₁ (H sgn) j τ)
    have ha5 := abs_add_le
      (partialDeriv₂ ψ j k τ * partialDeriv₁ (H sgn) l τ +
        partialDeriv₂ ψ j l τ * partialDeriv₁ (H sgn) k τ)
      (partialDeriv₁ ψ j τ * partialDeriv₂ (H sgn) k l τ)
    have ha6 := abs_add_le
      (partialDeriv₂ ψ j k τ * partialDeriv₁ (H sgn) l τ)
      (partialDeriv₂ ψ j l τ * partialDeriv₁ (H sgn) k τ)
    have hp1j := hp1_ψ_b j; have hp1k := hp1_ψ_b k; have hp1l := hp1_ψ_b l
    have hp2jk := hp2_ψ_b j k; have hp2jl := hp2_ψ_b j l; have hp2kl := hp2_ψ_b k l
    have m1 : |partialDeriv₂ ψ j k τ * partialDeriv₁ (H sgn) l τ| ≤ 2 * CH :=
      (abs_mul _ _).trans_le (mul_le_mul hp2jk b3 (abs_nonneg _) zero_le_two)
    have m2 : |partialDeriv₂ ψ j l τ * partialDeriv₁ (H sgn) k τ| ≤ 2 * CH :=
      (abs_mul _ _).trans_le (mul_le_mul hp2jl b2 (abs_nonneg _) zero_le_two)
    have m3 : |partialDeriv₁ ψ j τ * partialDeriv₂ (H sgn) k l τ| ≤ (2 * |x - τ 0|) * CH :=
      (abs_mul _ _).trans_le (mul_le_mul hp1j b4 (abs_nonneg _) (by positivity))
    have m4 : |partialDeriv₂ ψ k l τ * partialDeriv₁ (H sgn) j τ| ≤ 2 * CH :=
      (abs_mul _ _).trans_le (mul_le_mul hp2kl b1 (abs_nonneg _) zero_le_two)
    have m5 : |partialDeriv₁ ψ k τ * partialDeriv₂ (H sgn) j l τ| ≤ (2 * |x - τ 0|) * CH :=
      (abs_mul _ _).trans_le (mul_le_mul hp1k b5 (abs_nonneg _) (by positivity))
    have m6 : |partialDeriv₁ ψ l τ * partialDeriv₂ (H sgn) j k τ| ≤ (2 * |x - τ 0|) * CH :=
      (abs_mul _ _).trans_le (mul_le_mul hp1l b6 (abs_nonneg _) (by positivity))
    have m7 : |ψ τ * partialDeriv₃ (H sgn) j k l τ| ≤ |x - τ 0| ^ 2 * CH := by
      rw [abs_mul]; dsimp [ψ]; rw [abs_pow]
      exact mul_le_mul_of_nonneg_left b7 (sq_nonneg _)
    rw [mul_assoc (ν⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hν.le)
    linarith
  have hs_pos : 0 < 1 - sgn * τ 2 := by
    rcases hsgn_lin with h1 | h2
    · rw [h1]; linarith [(hK_bounds τ hK_τ).2.2.1]
    · rw [h2]; linarith [(hK_bounds τ hK_τ).2.2.2]
  have hσ_pos : 0 < τ 1 := lt_of_lt_of_le hδ_b (hK_bounds τ hK_τ).1
  let u : ℝ := |x - τ 0| / ((1 - sgn * τ 2) * τ 1)
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  have hQ_eq_u : Q τ = 1 + u ^ 2 / ν := by
    dsimp [Q, H, u]
    rw [div_pow, sq_abs, _root_.zpow_neg, _root_.zpow_neg,
      show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, zpow_natCast, sq, sq]
    field_simp [hν.ne', hs_pos.ne', hσ_pos.ne']
  have hu_abs : |x - τ 0| ≤ B_scale * u := by
    have hs_le2 : 1 - sgn * τ 2 ≤ 2 := by
      rcases hsgn_lin with h1 | h2
      · rw [h1]; linarith [(hω_sub hτ.1).2.1]
      · rw [h2]; linarith [(hω_sub hτ.1).2.2]
    have hσ_le := (hK_bounds τ hK_τ).2.1
    have hprod_le : (1 - sgn * τ 2) * τ 1 ≤ B_scale := by
      dsimp [B_scale]; nlinarith
    have heq_u : |x - τ 0| = ((1 - sgn * τ 2) * τ 1) * u := by
      dsimp [u]; field_simp [hs_pos.ne', hσ_pos.ne']
    rw [heq_u]; exact mul_le_mul_of_nonneg_right hprod_le hu_nn
  have hpow_Q (a m : ℕ) (ham : a ≤ 2 * m) :
      |x - τ 0| ^ a / Q τ ^ m ≤ B_scale ^ a * max 1 (ν ^ m) := by
    rw [hQ_eq_u]
    have h1 : |x - τ 0| ^ a ≤ B_scale ^ a * u ^ a := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu_abs a
    calc
      |x - τ 0| ^ a / (1 + u ^ 2 / ν) ^ m
          ≤ (B_scale ^ a * u ^ a) / (1 + u ^ 2 / ν) ^ m :=
        div_le_div_of_nonneg_right h1 (by positivity)
      _ = B_scale ^ a * (u ^ a / (1 + u ^ 2 / ν) ^ m) := by ring
      _ ≤ B_scale ^ a * max 1 (ν ^ m) :=
        mul_le_mul_of_nonneg_left (rpow_div_one_add_sq_div_le hν hu_nn ham) (by positivity)
  have hQτ_pos : 0 < Q τ := hQ_pos τ hτ_U
  have ht1 : |partialDeriv₃ Q j k l τ / Q τ| ≤ C_Q3 := by
    rw [abs_div, abs_of_pos hQτ_pos]
    have b0 := hpow_Q 0 1 (by norm_num)
    have b1 := hpow_Q 1 1 (by norm_num)
    have b2 := hpow_Q 2 1 (by norm_num)
    simp only [pow_zero, pow_one] at b0 b1 b2
    have hlin1 : 6 * (1 / Q τ) + 6 * (|x - τ 0| / Q τ) + (|x - τ 0| ^ 2 / Q τ) ≤
        6 * (1 * R1) + 6 * (B_scale * R1) + (B_scale ^ 2 * R1) := by
      linarith [b0, b1, b2]
    calc
      |partialDeriv₃ Q j k l τ| / Q τ
          ≤ (ν⁻¹ * CH * (6 + 6 * |x - τ 0| + |x - τ 0| ^ 2)) / Q τ :=
        div_le_div_of_nonneg_right hp3_Q hQτ_pos.le
      _ = ν⁻¹ * CH * (6 * (1 / Q τ) + 6 * (|x - τ 0| / Q τ) + (|x - τ 0| ^ 2 / Q τ)) := by
        ring
      _ ≤ ν⁻¹ * CH * (6 * (1 * R1) + 6 * (B_scale * R1) + (B_scale ^ 2 * R1)) :=
        mul_le_mul_of_nonneg_left hlin1 (by positivity)
      _ = C_Q3 := by dsimp [C_Q3]; ring
  have hp21_term (m n p : Fin 3) :
      |partialDeriv₂ Q m n τ * partialDeriv₁ Q p τ| / Q τ ^ 2 ≤ C_Q21 := by
    rw [abs_mul]
    have b1 := hpow_Q 1 2 (by norm_num)
    have b2 := hpow_Q 2 2 (by norm_num)
    have b3 := hpow_Q 3 2 (by norm_num)
    have b4 := hpow_Q 4 2 (by norm_num)
    simp only [pow_one] at b1
    have hmul : |partialDeriv₂ Q m n τ| * |partialDeriv₁ Q p τ| ≤
        (ν⁻¹ * CH) ^ 2 * (4 * |x - τ 0| + 10 * |x - τ 0| ^ 2 +
          6 * |x - τ 0| ^ 3 + |x - τ 0| ^ 4) := by
      have h_eq : (ν⁻¹ * CH * (2 + 4 * |x - τ 0| + |x - τ 0| ^ 2)) *
          (ν⁻¹ * CH * (2 * |x - τ 0| + |x - τ 0| ^ 2)) =
          (ν⁻¹ * CH) ^ 2 * (4 * |x - τ 0| + 10 * |x - τ 0| ^ 2 +
            6 * |x - τ 0| ^ 3 + |x - τ 0| ^ 4) := by ring
      rw [← h_eq]
      exact mul_le_mul (hp2_Q m n) (hp1_Q p) (abs_nonneg _) (by positivity)
    have hlin2 : 4 * (|x - τ 0| / Q τ ^ 2) + 10 * (|x - τ 0| ^ 2 / Q τ ^ 2) +
        6 * (|x - τ 0| ^ 3 / Q τ ^ 2) + (|x - τ 0| ^ 4 / Q τ ^ 2) ≤
        4 * (B_scale * R2) + 10 * (B_scale ^ 2 * R2) +
        6 * (B_scale ^ 3 * R2) + (B_scale ^ 4 * R2) := by
      linarith [b1, b2, b3, b4]
    calc
      |partialDeriv₂ Q m n τ| * |partialDeriv₁ Q p τ| / Q τ ^ 2
          ≤ ((ν⁻¹ * CH) ^ 2 * (4 * |x - τ 0| + 10 * |x - τ 0| ^ 2 +
            6 * |x - τ 0| ^ 3 + |x - τ 0| ^ 4)) / Q τ ^ 2 :=
        div_le_div_of_nonneg_right hmul (sq_nonneg _)
      _ = (ν⁻¹ * CH) ^ 2 * (4 * (|x - τ 0| / Q τ ^ 2) + 10 * (|x - τ 0| ^ 2 / Q τ ^ 2) +
            6 * (|x - τ 0| ^ 3 / Q τ ^ 2) + (|x - τ 0| ^ 4 / Q τ ^ 2)) := by ring
      _ ≤ (ν⁻¹ * CH) ^ 2 * (4 * (B_scale * R2) + 10 * (B_scale ^ 2 * R2) +
            6 * (B_scale ^ 3 * R2) + (B_scale ^ 4 * R2)) :=
        mul_le_mul_of_nonneg_left hlin2 (by positivity)
      _ = C_Q21 := by dsimp [C_Q21]; ring
  have ht3 : |2 * (partialDeriv₁ Q j τ * partialDeriv₁ Q k τ * partialDeriv₁ Q l τ) / Q τ ^ 3| ≤
      2 * C_Q111 := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_pos (pow_pos hQτ_pos 3)]
    have b3 := hpow_Q 3 3 (by norm_num)
    have b4 := hpow_Q 4 3 (by norm_num)
    have b5 := hpow_Q 5 3 (by norm_num)
    have b6 := hpow_Q 6 3 (by norm_num)
    have hmul : |partialDeriv₁ Q j τ| * |partialDeriv₁ Q k τ| * |partialDeriv₁ Q l τ| ≤
        (ν⁻¹ * CH) ^ 3 * (8 * |x - τ 0| ^ 3 + 12 * |x - τ 0| ^ 4 +
          6 * |x - τ 0| ^ 5 + |x - τ 0| ^ 6) := by
      have h_eq : (ν⁻¹ * CH * (2 * |x - τ 0| + |x - τ 0| ^ 2)) *
          (ν⁻¹ * CH * (2 * |x - τ 0| + |x - τ 0| ^ 2)) *
          (ν⁻¹ * CH * (2 * |x - τ 0| + |x - τ 0| ^ 2)) =
          (ν⁻¹ * CH) ^ 3 * (8 * |x - τ 0| ^ 3 + 12 * |x - τ 0| ^ 4 +
            6 * |x - τ 0| ^ 5 + |x - τ 0| ^ 6) := by ring
      rw [← h_eq]
      exact mul_le_mul (mul_le_mul (hp1_Q j) (hp1_Q k) (abs_nonneg _) (by positivity))
        (hp1_Q l) (abs_nonneg _) (by positivity)
    have hlin3 : 8 * (|x - τ 0| ^ 3 / Q τ ^ 3) + 12 * (|x - τ 0| ^ 4 / Q τ ^ 3) +
        6 * (|x - τ 0| ^ 5 / Q τ ^ 3) + (|x - τ 0| ^ 6 / Q τ ^ 3) ≤
        8 * (B_scale ^ 3 * R3) + 12 * (B_scale ^ 4 * R3) +
        6 * (B_scale ^ 5 * R3) + (B_scale ^ 6 * R3) := by
      linarith [b3, b4, b5, b6]
    calc
      2 * (|partialDeriv₁ Q j τ| * |partialDeriv₁ Q k τ| * |partialDeriv₁ Q l τ|) / Q τ ^ 3
          ≤ 2 * ((ν⁻¹ * CH) ^ 3 * (8 * |x - τ 0| ^ 3 + 12 * |x - τ 0| ^ 4 +
            6 * |x - τ 0| ^ 5 + |x - τ 0| ^ 6)) / Q τ ^ 3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmul zero_le_two) (by positivity)
      _ = 2 * ((ν⁻¹ * CH) ^ 3 * (8 * (|x - τ 0| ^ 3 / Q τ ^ 3) + 12 * (|x - τ 0| ^ 4 / Q τ ^ 3) +
            6 * (|x - τ 0| ^ 5 / Q τ ^ 3) + (|x - τ 0| ^ 6 / Q τ ^ 3))) := by ring
      _ ≤ 2 * ((ν⁻¹ * CH) ^ 3 * (8 * (B_scale ^ 3 * R3) + 12 * (B_scale ^ 4 * R3) +
            6 * (B_scale ^ 5 * R3) + (B_scale ^ 6 * R3))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlin3 (by positivity)) zero_le_two
      _ = 2 * C_Q111 := by dsimp [C_Q111]; ring
  have hlogQ_b : |partialDeriv₃ (fun z ↦ Real.log (Q z)) j k l τ| ≤
      C_Q3 + 3 * C_Q21 + 2 * C_Q111 := by
    rw [partialDeriv₃_log_of_pos hU_open hQ_cd hQ_pos j k l hτ_U]
    have ha1 := abs_add_le
      (partialDeriv₃ Q j k l τ / Q τ -
        (partialDeriv₂ Q j k τ * partialDeriv₁ Q l τ +
          partialDeriv₂ Q j l τ * partialDeriv₁ Q k τ +
          partialDeriv₁ Q j τ * partialDeriv₂ Q k l τ) / Q τ ^ 2)
      (2 * (partialDeriv₁ Q j τ * partialDeriv₁ Q k τ * partialDeriv₁ Q l τ) / Q τ ^ 3)
    have ha2 := abs_sub (partialDeriv₃ Q j k l τ / Q τ)
      ((partialDeriv₂ Q j k τ * partialDeriv₁ Q l τ +
        partialDeriv₂ Q j l τ * partialDeriv₁ Q k τ +
        partialDeriv₁ Q j τ * partialDeriv₂ Q k l τ) / Q τ ^ 2)
    rw [abs_div, abs_div, abs_of_pos hQτ_pos, abs_of_pos (sq_pos_of_pos hQτ_pos)] at ha2
    have ha3 := abs_add_le
      (partialDeriv₂ Q j k τ * partialDeriv₁ Q l τ +
        partialDeriv₂ Q j l τ * partialDeriv₁ Q k τ)
      (partialDeriv₁ Q j τ * partialDeriv₂ Q k l τ)
    have ha4 := abs_add_le (partialDeriv₂ Q j k τ * partialDeriv₁ Q l τ)
      (partialDeriv₂ Q j l τ * partialDeriv₁ Q k τ)
    have b1 := hp21_term j k l; have b2 := hp21_term j l k; have b3 := hp21_term k l j
    rw [mul_comm (partialDeriv₂ Q k l τ)] at b3
    have hmid : (|partialDeriv₂ Q j k τ * partialDeriv₁ Q l τ| +
        |partialDeriv₂ Q j l τ * partialDeriv₁ Q k τ| +
        |partialDeriv₁ Q j τ * partialDeriv₂ Q k l τ|) / Q τ ^ 2 ≤ 3 * C_Q21 := by
      calc
        (|partialDeriv₂ Q j k τ * partialDeriv₁ Q l τ| +
            |partialDeriv₂ Q j l τ * partialDeriv₁ Q k τ| +
            |partialDeriv₁ Q j τ * partialDeriv₂ Q k l τ|) / Q τ ^ 2
            = |partialDeriv₂ Q j k τ * partialDeriv₁ Q l τ| / Q τ ^ 2 +
              |partialDeriv₂ Q j l τ * partialDeriv₁ Q k τ| / Q τ ^ 2 +
              |partialDeriv₁ Q j τ * partialDeriv₂ Q k l τ| / Q τ ^ 2 := by ring
        _ ≤ C_Q21 + C_Q21 + C_Q21 := add_le_add (add_le_add b1 b2) b3
        _ = 3 * C_Q21 := by ring
    have hdiv_le : |(partialDeriv₂ Q j k τ * partialDeriv₁ Q l τ +
        partialDeriv₂ Q j l τ * partialDeriv₁ Q k τ +
        partialDeriv₁ Q j τ * partialDeriv₂ Q k l τ)| / Q τ ^ 2 ≤ 3 * C_Q21 :=
      (div_le_div_of_nonneg_right (ha3.trans (add_le_add ha4 le_rfl)) (sq_nonneg _)).trans hmid
    rw [abs_div, abs_of_pos hQτ_pos] at ht1
    linarith
  rw [hp3_split]
  have hlog1_b := (hCH sgn hsgn_mem τ hK_τ j k l).2.2.2.2
  calc
    |-partialDeriv₃ (fun z ↦ Real.log (z 1)) j k l τ -
        ((ν + 1) / 2) * partialDeriv₃ (fun z ↦ Real.log (Q z)) j k l τ|
        ≤ |-partialDeriv₃ (fun z ↦ Real.log (z 1)) j k l τ| +
          |((ν + 1) / 2) * partialDeriv₃ (fun z ↦ Real.log (Q z)) j k l τ| := abs_sub _ _
    _ = |partialDeriv₃ (fun z ↦ Real.log (z 1)) j k l τ| +
          ((ν + 1) / 2) * |partialDeriv₃ (fun z ↦ Real.log (Q z)) j k l τ| := by
        rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < (ν + 1) / 2)]
    _ ≤ CH + ((ν + 1) / 2) * (C_Q3 + 3 * C_Q21 + 2 * C_Q111) :=
        add_le_add hlog1_b (mul_le_mul_of_nonneg_left hlogQ_b (by positivity))
    _ = M_smooth x := rfl

private lemma euclidean_norm_le_sum_abs {p : ℕ} (w : EuclideanSpace ℝ (Fin p)) :
    ‖w‖ ≤ ∑ j : Fin p, |w j| := by
  have hw : w = ∑ j : Fin p, w j • coordBasis j := by ext k; simp [Finset.sum_apply]
  calc
    ‖w‖ = ‖∑ j : Fin p, w j • coordBasis j‖ := by conv_lhs => rw [hw]
    _ ≤ ∑ j : Fin p, ‖w j • coordBasis j‖ := norm_sum_le _ _
    _ = ∑ j : Fin p, |w j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, coordBasis_def, PiLp.norm_single, norm_one, mul_one]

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

private lemma est_log_sigma_contDiffOn :
    ContDiffOn ℝ 3 (fun τ : EuclideanSpace ℝ (Fin 3) ↦ Real.log (τ 1)) estParamSpace :=
  ContDiffOn.log ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    (n := (3 : WithTop ℕ∞))).contDiffOn fun _ hτ ↦ hτ.1.ne'

private lemma est_H_bound_on_ball {τ₀ : EuclideanSpace ℝ (Fin 3)} {r₀ : ℝ}
    (hK_sub : closedBall τ₀ (2 * r₀) ⊆ estParamSpace) :
    ∃ CH : ℝ, 0 ≤ CH ∧ ∀ sgn ∈ ({1, -1} : Set ℝ), ∀ τ ∈ closedBall τ₀ (2 * r₀),
      ∀ j k l : Fin 3,
        |(1 - sgn * τ 2) ^ (-2 : ℤ) * (τ 1) ^ (-2 : ℤ)| ≤ CH ∧
        |partialDeriv₁ (fun z : EuclideanSpace ℝ (Fin 3) ↦
          (1 - sgn * z 2) ^ (-2 : ℤ) * (z 1) ^ (-2 : ℤ)) j τ| ≤ CH ∧
        |partialDeriv₂ (fun z : EuclideanSpace ℝ (Fin 3) ↦
          (1 - sgn * z 2) ^ (-2 : ℤ) * (z 1) ^ (-2 : ℤ)) j k τ| ≤ CH ∧
        |partialDeriv₃ (fun z : EuclideanSpace ℝ (Fin 3) ↦
          (1 - sgn * z 2) ^ (-2 : ℤ) * (z 1) ^ (-2 : ℤ)) j k l τ| ≤ CH ∧
        |partialDeriv₃ (fun z ↦ Real.log (z 1)) j k l τ| ≤ CH := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) := closedBall τ₀ (2 * r₀)
  let H (sgn : ℝ) (τ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
    (1 - sgn * τ 2) ^ (-2 : ℤ) * (τ 1) ^ (-2 : ℤ)
  have hcont_all (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) (j k l : Fin 3) :
      ContinuousOn (fun τ ↦ |H sgn τ| + |partialDeriv₁ (H sgn) j τ| +
        |partialDeriv₂ (H sgn) j k τ| + |partialDeriv₃ (H sgn) j k l τ| +
        |partialDeriv₃ (fun z ↦ Real.log (z 1)) j k l τ|) K := by
    have hH_cd := est_H_contDiffOn hsgn
    have hcd := hH_cd.mono hK_sub
    have h1 : ContDiffOn ℝ 2 (partialDeriv₁ (H sgn) j) estParamSpace :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis j)).contDiff.comp_contDiffOn
        (hH_cd.fderiv_of_isOpen isOpen_estParamSpace (by norm_num))
    have h2 : ContDiffOn ℝ 1 (partialDeriv₂ (H sgn) j k) estParamSpace :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis k)).contDiff.comp_contDiffOn
        (h1.fderiv_of_isOpen isOpen_estParamSpace (by norm_num))
    have h3 : ContinuousOn (partialDeriv₃ (H sgn) j k l) estParamSpace :=
      ((ContinuousLinearMap.apply ℝ ℝ (coordBasis l)).contDiff.comp_contDiffOn
        (h2.fderiv_of_isOpen isOpen_estParamSpace (m := (0 : WithTop ℕ∞)) le_rfl)).continuousOn
    have hl1 : ContDiffOn ℝ 2
        (partialDeriv₁ (fun z : EuclideanSpace ℝ (Fin 3) ↦ Real.log (z 1)) j) estParamSpace :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis j)).contDiff.comp_contDiffOn
        (est_log_sigma_contDiffOn.fderiv_of_isOpen isOpen_estParamSpace (by norm_num))
    have hl2 : ContDiffOn ℝ 1
        (partialDeriv₂ (fun z : EuclideanSpace ℝ (Fin 3) ↦ Real.log (z 1)) j k) estParamSpace :=
      (ContinuousLinearMap.apply ℝ ℝ (coordBasis k)).contDiff.comp_contDiffOn
        (hl1.fderiv_of_isOpen isOpen_estParamSpace (by norm_num))
    have hl3 : ContinuousOn
        (partialDeriv₃ (fun z : EuclideanSpace ℝ (Fin 3) ↦ Real.log (z 1)) j k l)
        estParamSpace :=
      ((ContinuousLinearMap.apply ℝ ℝ (coordBasis l)).contDiff.comp_contDiffOn
        (hl2.fderiv_of_isOpen isOpen_estParamSpace (m := (0 : WithTop ℕ∞)) le_rfl)).continuousOn
    exact (((hcd.continuousOn.abs.add ((h1.mono hK_sub).continuousOn.abs)).add
      ((h2.mono hK_sub).continuousOn.abs)).add ((h3.mono hK_sub).abs)).add
        ((hl3.mono hK_sub).abs)
  let G (τ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
    ∑ sgn ∈ ({1, -1} : Finset ℝ), ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      (|H sgn τ| + |partialDeriv₁ (H sgn) j τ| +
        |partialDeriv₂ (H sgn) j k τ| + |partialDeriv₃ (H sgn) j k l τ| +
        |partialDeriv₃ (fun z ↦ Real.log (z 1)) j k l τ|)
  have hG_cont : ContinuousOn G K := by
    dsimp only [G]
    refine continuousOn_finset_sum_local ({1, -1} : Finset ℝ) _ fun sgn hsgn ↦
      continuousOn_finset_sum_local Finset.univ _ fun j _ ↦
        continuousOn_finset_sum_local Finset.univ _ fun k _ ↦
          continuousOn_finset_sum_local Finset.univ _ fun l _ ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsgn
    exact hcont_all sgn hsgn j k l
  obtain ⟨CH, hCH⟩ :=
    (isCompact_closedBall (x := τ₀) (r := 2 * r₀)).exists_bound_of_continuousOn hG_cont
  refine ⟨max CH 0, le_max_right _ _, fun sgn hsgn τ hτ j k l ↦ ?_⟩
  have hG_nonneg : 0 ≤ G τ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hG_le : G τ ≤ max CH 0 := by
    have := hCH τ hτ
    rw [Real.norm_of_nonneg hG_nonneg] at this
    exact this.trans (le_max_left _ _)
  have hsgn' : sgn ∈ ({1, -1} : Finset ℝ) := by simpa using hsgn
  have hterm_le : |H sgn τ| + |partialDeriv₁ (H sgn) j τ| +
      |partialDeriv₂ (H sgn) j k τ| + |partialDeriv₃ (H sgn) j k l τ| +
      |partialDeriv₃ (fun z ↦ Real.log (z 1)) j k l τ| ≤ G τ := by
    let term (s : ℝ) (j' k' l' : Fin 3) : ℝ :=
      |H s τ| + |partialDeriv₁ (H s) j' τ| + |partialDeriv₂ (H s) j' k' τ| +
        |partialDeriv₃ (H s) j' k' l' τ| +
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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [abs_nonneg (H sgn τ),
    abs_nonneg (partialDeriv₁ (H sgn) j τ), abs_nonneg (partialDeriv₂ (H sgn) j k τ),
    abs_nonneg (partialDeriv₃ (H sgn) j k l τ),
    abs_nonneg (partialDeriv₃ (fun z ↦ Real.log (z 1)) j k l τ)]

private lemma est_identifiable {ν : ℝ} (hν : 0 < ν) :
    ∀ τ ∈ estParamSpace, ∀ τ' ∈ estParamSpace,
      estParamDensity ν τ = estParamDensity ν τ' → τ = τ' := by
  intro τ hτ τ' hτ' heq
  have hnc (σ : ℝ) :
      Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * σ * Real.Gamma (ν / 2)) =
        estNormalizingConst ν / σ := by
    rw [estNormalizingConst_def]; ring
  have hσ_le {a b : EuclideanSpace ℝ (Fin 3)} (ha : a ∈ estParamSpace) (hb : b ∈ estParamSpace)
      (hab : estParamDensity ν a (a 0) = estParamDensity ν b (a 0)) : b 1 ≤ a 1 := by
    simp only [estParamDensity_def, estPDFReal_of_valid ha.1 ha.2 hν,
      estPDFReal_of_valid hb.1 hb.2 hν, sub_self, zero_pow two_ne_zero, zero_div,
      add_zero, Real.one_rpow, mul_one, hnc] at hab
    let q : ℝ := 1 + (a 0 - b 0) ^ 2 / (ν * skewScaleFactor (b 2) (a 0 - b 0) ^ 2 * b 1 ^ 2)
    have hs := skewScaleFactor_pos hb.2 (a 0 - b 0)
    have hq_ge : 1 ≤ q := by
      have hterm_nn :
          0 ≤ (a 0 - b 0) ^ 2 / (ν * skewScaleFactor (b 2) (a 0 - b 0) ^ 2 * b 1 ^ 2) :=
        div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hν.le (sq_nonneg _)) (sq_nonneg _))
      dsimp [q]; linarith [hterm_nn]
    have hpow_le : q ^ (-((ν + 1) / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hq_ge (by linarith)
    have hcb : 0 < estNormalizingConst ν / b 1 := div_pos (estNormalizingConst_pos hν) hb.1
    have hle : estNormalizingConst ν / a 1 ≤ estNormalizingConst ν / b 1 := by
      rw [hab]; exact mul_le_of_le_one_right hcb.le hpow_le
    exact (div_le_div_iff_of_pos_left (estNormalizingConst_pos hν) ha.1 hb.1).mp hle
  have h1_eq : τ 1 = τ' 1 :=
    le_antisymm (hσ_le hτ' hτ (congrFun heq (τ' 0)).symm) (hσ_le hτ hτ' (congrFun heq (τ 0)))
  have h0_eq : τ 0 = τ' 0 := by
    have h := congrFun heq (τ 0)
    rw [estParamDensity_def, estParamDensity_def, estPDFReal_of_valid hτ.1 hτ.2 hν,
      estPDFReal_of_valid hτ'.1 hτ'.2 hν] at h
    simp only [sub_self, zero_pow two_ne_zero, zero_div, add_zero, Real.one_rpow,
      mul_one, hnc, ← h1_eq] at h
    have hc_ne : estNormalizingConst ν / τ 1 ≠ 0 :=
      div_ne_zero (estNormalizingConst_pos hν).ne' hτ.1.ne'
    have hq_pow : (1 + (τ 0 - τ' 0) ^ 2 /
        (ν * skewScaleFactor (τ' 2) (τ 0 - τ' 0) ^ 2 * τ 1 ^ 2)) ^ (-((ν + 1) / 2)) = 1 :=
      mul_left_cancel₀ hc_ne (by simpa using h.symm)
    by_contra hne
    have hs := skewScaleFactor_pos hτ'.2 (τ 0 - τ' 0)
    have hnum_pos : 0 < (τ 0 - τ' 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hq_gt : 1 < 1 + (τ 0 - τ' 0) ^ 2 /
        (ν * skewScaleFactor (τ' 2) (τ 0 - τ' 0) ^ 2 * τ 1 ^ 2) := by
      linarith [div_pos hnum_pos (mul_pos (mul_pos hν (sq_pos_of_pos hs)) (sq_pos_of_pos hτ.1))]
    exact (Real.rpow_lt_one_of_one_lt_of_neg hq_gt (by linarith)).ne hq_pow
  have h2_eq : τ 2 = τ' 2 := by
    have h := congrFun heq (τ 0 + 1)
    rw [estParamDensity_def, estParamDensity_def, estPDFReal_of_valid hτ.1 hτ.2 hν,
      estPDFReal_of_valid hτ'.1 hτ'.2 hν] at h
    simp only [← h0_eq, ← h1_eq, add_sub_cancel_left, one_pow,
      skewScaleFactor_of_pos zero_lt_one, hnc] at h
    have hc_ne : estNormalizingConst ν / τ 1 ≠ 0 :=
      div_ne_zero (estNormalizingConst_pos hν).ne' hτ.1.ne'
    have hq_pow : (1 + 1 / (ν * (1 - τ 2) ^ 2 * τ 1 ^ 2)) ^ (-((ν + 1) / 2)) =
        (1 + 1 / (ν * (1 - τ' 2) ^ 2 * τ 1 ^ 2)) ^ (-((ν + 1) / 2)) :=
      mul_left_cancel₀ hc_ne h
    have hs1 : 0 < 1 - τ 2 := by linarith [hτ.2.2]
    have hs2 : 0 < 1 - τ' 2 := by linarith [hτ'.2.2]
    have hσ_pos : 0 < τ 1 := hτ.1
    rcases lt_trichotomy (τ 2) (τ' 2) with hlt | heq2 | hgt
    · have hsq : (1 - τ' 2) ^ 2 < (1 - τ 2) ^ 2 := by nlinarith
      have hq1 : 1 < 1 + 1 / (ν * (1 - τ 2) ^ 2 * τ 1 ^ 2) := by
        linarith [show 0 < 1 / (ν * (1 - τ 2) ^ 2 * τ 1 ^ 2) by positivity]
      have hq12 : 1 + 1 / (ν * (1 - τ 2) ^ 2 * τ 1 ^ 2) <
          1 + 1 / (ν * (1 - τ' 2) ^ 2 * τ 1 ^ 2) := by
        gcongr
      exact False.elim (((Real.rpow_lt_rpow_of_neg (zero_lt_one.trans hq1) hq12
        (by linarith)).ne.symm) hq_pow)
    · exact heq2
    · have hsq : (1 - τ 2) ^ 2 < (1 - τ' 2) ^ 2 := by nlinarith
      have hq2 : 1 < 1 + 1 / (ν * (1 - τ' 2) ^ 2 * τ 1 ^ 2) := by
        linarith [show 0 < 1 / (ν * (1 - τ' 2) ^ 2 * τ 1 ^ 2) by positivity]
      have hq21 : 1 + 1 / (ν * (1 - τ' 2) ^ 2 * τ 1 ^ 2) <
          1 + 1 / (ν * (1 - τ 2) ^ 2 * τ 1 ^ 2) := by
        gcongr
      exact False.elim ((Real.rpow_lt_rpow_of_neg (zero_lt_one.trans hq2) hq21
        (by linarith)).ne hq_pow)
  ext j; fin_cases j <;> assumption

private lemma est_continuousOn_score {ν σ₀ r₀ δ_b : ℝ} (hν : 0 < ν)
    (hδ_b : 0 < δ_b) (hδ_b_le1 : δ_b ≤ 1) {τ₀ : EuclideanSpace ℝ (Fin 3)}
    (hK_sub : closedBall τ₀ (2 * r₀) ⊆ estParamSpace)
    (hK_bounds : ∀ τ ∈ closedBall τ₀ (2 * r₀),
      δ_b ≤ τ 1 ∧ τ 1 ≤ σ₀ + 2 * r₀ ∧ δ_b ≤ 1 - τ 2 ∧ δ_b ≤ 1 + τ 2)
    (x : ℝ) :
    ContinuousOn (fun τ ↦ logLikScore (estParamDensity ν) τ x) (ball τ₀ (2 * r₀)) := by
  let ω : Set (EuclideanSpace ℝ (Fin 3)) := ball τ₀ (2 * r₀)
  let K : Set (EuclideanSpace ℝ (Fin 3)) := closedBall τ₀ (2 * r₀)
  have hω_sub : ω ⊆ estParamSpace := ball_subset_closedBall.trans hK_sub
  let W_max : ℝ := (ν + 1) / (ν * δ_b ^ 2)
  have hW_max_nn : 0 ≤ W_max := by dsimp [W_max]; positivity
  intro τ hτ
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hx : τ 0 = x
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hK_τ : τ ∈ K := ball_subset_closedBall hτ
    have hw_le {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ K) :
        estWeight ν (z 0) (z 1) (z 2) x ≤ W_max := by
      have hb := hK_bounds z hz
      have hs : δ_b ≤ skewScaleFactor (z 2) (x - z 0) := by
        rcases lt_trichotomy (x - z 0) 0 with hneg | h0 | hp
        · rw [skewScaleFactor_of_neg hneg]; exact hb.2.2.2
        · rw [h0, skewScaleFactor_zero]; exact hδ_b_le1
        · rw [skewScaleFactor_of_pos hp]; exact hb.2.2.1
      rw [estWeight_def]
      have hden : ν * δ_b ^ 2 ≤
          ν * skewScaleFactor (z 2) (x - z 0) ^ 2 + ((x - z 0) / z 1) ^ 2 := by
        have : δ_b ^ 2 ≤ skewScaleFactor (z 2) (x - z 0) ^ 2 :=
          pow_le_pow_left₀ hδ_b.le hs 2
        linarith [mul_le_mul_of_nonneg_left this hν.le,
          sq_nonneg ((x - z 0) / z 1)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    let C_sc : ℝ := 3 * (1 / δ_b ^ 2 + W_max / δ_b ^ 4 + W_max / δ_b ^ 5)
    have hC_sc : 0 < C_sc := by dsimp [C_sc, W_max]; positivity
    obtain ⟨r_b, hr_b, hsub_b⟩ := Metric.isOpen_iff.mp isOpen_ball τ hτ
    refine ⟨min (min 1 r_b) (ε / (2 * C_sc)), by positivity, fun τ' hdist ↦ ?_⟩
    have hdist1 : ‖τ' - τ‖ < 1 := (dist_eq_norm τ' τ ▸ hdist).trans_le
      ((min_le_left _ _).trans (min_le_left _ _))
    have hdist_rb : dist τ' τ < r_b := hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hdist_eps : ‖τ' - τ‖ < ε / (2 * C_sc) := (dist_eq_norm τ' τ ▸ hdist).trans_le
      (min_le_right _ _)
    have hω' : τ' ∈ ω := hsub_b hdist_rb
    have hK' : τ' ∈ K := ball_subset_closedBall hω'
    have hu' : |x - τ' 0| ≤ ‖τ' - τ‖ := by
      rw [← hx, abs_sub_comm]; exact PiLp.norm_apply_le (τ' - τ) 0
    have hu2 : |x - τ' 0| ^ 2 ≤ |x - τ' 0| := by
      nlinarith [abs_nonneg (x - τ' 0), hu'.trans hdist1.le]
    obtain ⟨s0', s1', s2'⟩ := logLikScore_estParamDensity hν (hω_sub hω') x
    obtain ⟨s0, s1, s2⟩ := logLikScore_estParamDensity hν (hω_sub hτ) x
    have hcoord (j : Fin 3) :
        |logLikScore (estParamDensity ν) τ' x j - logLikScore (estParamDensity ν) τ x j| ≤
          (C_sc / 3) * ‖τ' - τ‖ := by
      have hσ' := (hK_bounds τ' hK').1
      have hw' := estWeight_pos (θ := τ' 0) hν (hω_sub hω').1 (hω_sub hω').2 x
      have hw'_le := hw_le hK'
      fin_cases j
      · change |logLikScore (estParamDensity ν) τ' x 0 -
          logLikScore (estParamDensity ν) τ x 0| ≤ _
        rw [s0', s0, hx, sub_self, mul_zero, zero_div, sub_zero, abs_div, abs_mul,
          abs_of_pos hw', abs_of_pos (pow_pos (lt_of_lt_of_le hδ_b hσ') 2)]
        have hden : δ_b ^ 4 ≤ τ' 1 ^ 2 :=
          (pow_le_pow_of_le_one hδ_b.le hδ_b_le1 (show 2 ≤ 4 by norm_num)).trans
            (pow_le_pow_left₀ hδ_b.le hσ' 2)
        have hb1 : estWeight ν (τ' 0) (τ' 1) (τ' 2) x * |x - τ' 0| / τ' 1 ^ 2 ≤
            (W_max / δ_b ^ 4) * ‖τ' - τ‖ := by
          calc
            estWeight ν (τ' 0) (τ' 1) (τ' 2) x * |x - τ' 0| / τ' 1 ^ 2
                ≤ (W_max * ‖τ' - τ‖) / τ' 1 ^ 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul hw'_le hu' (abs_nonneg _) hW_max_nn) (sq_nonneg _)
            _ ≤ (W_max * ‖τ' - τ‖) / δ_b ^ 4 :=
              div_le_div_of_nonneg_left (mul_nonneg hW_max_nn (norm_nonneg _))
                (pow_pos hδ_b 4) hden
            _ = (W_max / δ_b ^ 4) * ‖τ' - τ‖ := by ring
        have : 0 ≤ (1 / δ_b ^ 2 + W_max / δ_b ^ 5) * ‖τ' - τ‖ := by positivity
        dsimp [C_sc]; linarith
      · change |logLikScore (estParamDensity ν) τ' x 1 -
          logLikScore (estParamDensity ν) τ x 1| ≤ _
        rw [s1', s1, hx, sub_self, zero_pow two_ne_zero, mul_zero, zero_div, add_zero]
        have hσ := (hK_bounds τ hK_τ).1
        have hd1 : |τ' 1 - τ 1| ≤ ‖τ' - τ‖ := PiLp.norm_apply_le (τ' - τ) 1
        have ht1 : |-1 / τ' 1 - -1 / τ 1| ≤ (1 / δ_b ^ 2) * ‖τ' - τ‖ := by
          have heq1 : -1 / τ' 1 - -1 / τ 1 = (τ' 1 - τ 1) / (τ' 1 * τ 1) := by
            field_simp [(lt_of_lt_of_le hδ_b hσ').ne', (lt_of_lt_of_le hδ_b hσ).ne']; ring
          rw [heq1, abs_div, abs_of_pos (mul_pos (lt_of_lt_of_le hδ_b hσ')
            (lt_of_lt_of_le hδ_b hσ))]
          have hden : δ_b ^ 2 ≤ τ' 1 * τ 1 := by nlinarith
          calc
            |τ' 1 - τ 1| / (τ' 1 * τ 1) ≤ ‖τ' - τ‖ / (τ' 1 * τ 1) :=
              div_le_div_of_nonneg_right hd1
                (mul_nonneg (lt_of_lt_of_le hδ_b hσ').le (lt_of_lt_of_le hδ_b hσ).le)
            _ ≤ ‖τ' - τ‖ / δ_b ^ 2 :=
              div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hδ_b) hden
            _ = (1 / δ_b ^ 2) * ‖τ' - τ‖ := by ring
        have ht2 : |estWeight ν (τ' 0) (τ' 1) (τ' 2) x * (x - τ' 0) ^ 2 / τ' 1 ^ 3| ≤
            (W_max / δ_b ^ 5) * ‖τ' - τ‖ := by
          rw [abs_div, abs_mul, abs_pow, abs_of_pos hw',
            abs_of_pos (pow_pos (lt_of_lt_of_le hδ_b hσ') 3)]
          have hden : δ_b ^ 5 ≤ τ' 1 ^ 3 :=
            (pow_le_pow_of_le_one hδ_b.le hδ_b_le1 (show 3 ≤ 5 by norm_num)).trans
              (pow_le_pow_left₀ hδ_b.le hσ' 3)
          calc
            estWeight ν (τ' 0) (τ' 1) (τ' 2) x * |x - τ' 0| ^ 2 / τ' 1 ^ 3
                ≤ (W_max * ‖τ' - τ‖) / τ' 1 ^ 3 :=
              div_le_div_of_nonneg_right
                (mul_le_mul hw'_le (hu2.trans hu') (sq_nonneg _) hW_max_nn)
                (pow_nonneg (lt_of_lt_of_le hδ_b hσ').le 3)
            _ ≤ (W_max * ‖τ' - τ‖) / δ_b ^ 5 :=
              div_le_div_of_nonneg_left (mul_nonneg hW_max_nn (norm_nonneg _))
                (pow_pos hδ_b 5) hden
            _ = (W_max / δ_b ^ 5) * ‖τ' - τ‖ := by ring
        have : 0 ≤ (W_max / δ_b ^ 4) * ‖τ' - τ‖ := by positivity
        have habs : |-1 / τ' 1 +
              estWeight ν (τ' 0) (τ' 1) (τ' 2) x * (x - τ' 0) ^ 2 / τ' 1 ^ 3 - -1 / τ 1| ≤
            |-1 / τ' 1 - -1 / τ 1| +
            |estWeight ν (τ' 0) (τ' 1) (τ' 2) x * (x - τ' 0) ^ 2 / τ' 1 ^ 3| := by
          calc
            |-1 / τ' 1 +
                  estWeight ν (τ' 0) (τ' 1) (τ' 2) x * (x - τ' 0) ^ 2 / τ' 1 ^ 3 - -1 / τ 1|
                = |(-1 / τ' 1 - -1 / τ 1) +
                    estWeight ν (τ' 0) (τ' 1) (τ' 2) x * (x - τ' 0) ^ 2 / τ' 1 ^ 3| := by
                  congr 1; ring
            _ ≤ |-1 / τ' 1 - -1 / τ 1| +
                  |estWeight ν (τ' 0) (τ' 1) (τ' 2) x * (x - τ' 0) ^ 2 / τ' 1 ^ 3| :=
                abs_add_le _ _
        dsimp [C_sc]; linarith
      · change |logLikScore (estParamDensity ν) τ' x 2 -
          logLikScore (estParamDensity ν) τ x 2| ≤ _
        rw [s2', s2, hx, sub_self, zero_pow two_ne_zero, mul_zero, zero_mul, zero_div, neg_zero,
          sub_zero, abs_neg, abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos hw',
          abs_of_pos (mul_pos (pow_pos (lt_of_lt_of_le hδ_b hσ') 2)
            (skewScaleFactor_pos (hω_sub hω').2 _))]
        have hs_ge : δ_b ≤ skewScaleFactor (τ' 2) (x - τ' 0) := by
          rw [skewScaleFactor_def]
          rcases lt_trichotomy (x - τ' 0) 0 with h1 | h2 | h3
          · simp [Real.sign_of_neg h1]; linarith [(hK_bounds τ' hK').2.2.2]
          · simp [h2]; linarith [hδ_b_le1]
          · simp [Real.sign_of_pos h3]; linarith [(hK_bounds τ' hK').2.2.1]
        have hsgn_le : |Real.sign (x - τ' 0)| ≤ 1 := by
          rcases lt_trichotomy (x - τ' 0) 0 with h1 | h2 | h3
          · rw [Real.sign_of_neg h1]; norm_num
          · rw [h2, Real.sign_zero]; norm_num
          · rw [Real.sign_of_pos h3]; norm_num
        have hden : δ_b ^ 5 ≤ τ' 1 ^ 2 * skewScaleFactor (τ' 2) (x - τ' 0) := by
          have h1 : δ_b ^ 5 ≤ δ_b ^ 2 * δ_b := by
            rw [← pow_succ]; exact pow_le_pow_of_le_one hδ_b.le hδ_b_le1 (by norm_num)
          exact h1.trans (mul_le_mul (pow_le_pow_left₀ hδ_b.le hσ' 2) hs_ge hδ_b.le (sq_nonneg _))
        have hb2 : estWeight ν (τ' 0) (τ' 1) (τ' 2) x * |x - τ' 0| ^ 2 *
            |Real.sign (x - τ' 0)| / (τ' 1 ^ 2 * skewScaleFactor (τ' 2) (x - τ' 0)) ≤
            (W_max / δ_b ^ 5) * ‖τ' - τ‖ := by
          have hs_pos' : 0 ≤ skewScaleFactor (τ' 2) (x - τ' 0) :=
            (skewScaleFactor_pos (hω_sub hω').2 _).le
          calc
            estWeight ν (τ' 0) (τ' 1) (τ' 2) x * |x - τ' 0| ^ 2 * |Real.sign (x - τ' 0)| /
                (τ' 1 ^ 2 * skewScaleFactor (τ' 2) (x - τ' 0))
                ≤ (W_max * ‖τ' - τ‖ * 1) / (τ' 1 ^ 2 * skewScaleFactor (τ' 2) (x - τ' 0)) :=
              div_le_div_of_nonneg_right
                (mul_le_mul (mul_le_mul hw'_le (hu2.trans hu') (sq_nonneg _) hW_max_nn)
                  hsgn_le (abs_nonneg _) (mul_nonneg hW_max_nn (norm_nonneg _)))
                (mul_nonneg (sq_nonneg _) hs_pos')
            _ ≤ (W_max * ‖τ' - τ‖ * 1) / δ_b ^ 5 :=
              div_le_div_of_nonneg_left
                (mul_nonneg (mul_nonneg hW_max_nn (norm_nonneg _)) zero_le_one)
                (pow_pos hδ_b 5) hden
            _ = (W_max / δ_b ^ 5) * ‖τ' - τ‖ := by ring
        have : 0 ≤ (1 / δ_b ^ 2 + W_max / δ_b ^ 4) * ‖τ' - τ‖ := by positivity
        dsimp [C_sc]; linarith
    rw [dist_eq_norm]
    calc
      ‖logLikScore (estParamDensity ν) τ' x - logLikScore (estParamDensity ν) τ x‖
          ≤ ∑ j : Fin 3,
            |logLikScore (estParamDensity ν) τ' x j - logLikScore (estParamDensity ν) τ x j| := by
            simpa using euclidean_norm_le_sum_abs
              (logLikScore (estParamDensity ν) τ' x - logLikScore (estParamDensity ν) τ x)
      _ ≤ ∑ _j : Fin 3, (C_sc / 3) * ‖τ' - τ‖ := Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = C_sc * ‖τ' - τ‖ := by simp [Finset.sum_const]; ring
      _ < C_sc * (ε / (2 * C_sc)) := mul_lt_mul_of_pos_left hdist_eps hC_sc
      _ = ε / 2 := by field_simp [hC_sc.ne']
      _ < ε := half_lt_self hε
  · have hopen : IsOpen {τ' ∈ estParamSpace | τ' 0 ≠ x} :=
      isOpen_estParamSpace.inter
        (isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)
    have hcd := contDiffOn_log_estParamDensity_off_seam hν x
    have hpi : ContinuousAt (fun τ' (j : Fin 3) ↦
        partialDeriv₁ (fun z ↦ Real.log (estParamDensity ν z x)) j τ') τ :=
      continuousAt_pi.mpr fun j ↦ by
        have hfd := (hcd.continuousOn_fderiv_of_isOpen hopen (by norm_num)).continuousAt
          (hopen.mem_nhds ⟨hω_sub hτ, hx⟩)
        exact (ContinuousLinearMap.apply ℝ ℝ (coordBasis j)).continuous.continuousAt.comp hfd
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.continuousAt.comp
      hpi

/-- **Seam regularity of the exponential Student-t family `ESt(θ, σ, ε, ν)`** (`MCOA3.tex`,
Section 4.2): for every `0 < ν` and every interior parameter vector `τ₀ = (θ₀, σ₀, ε₀)`
(`0 < σ₀`, `ε₀ ∈ (-1, 1)`), there exists an open neighborhood `ω ⊆ estParamSpace` of `τ₀` and
integrable (in fact constant) envelope functions `M_smooth, L_seam : ℝ → ℝ` witnessing
`IsSeamRegularFamily` across the seam `d_seam(x) = |x - θ₀|`. -/
theorem isSeamRegularFamily_est {ν θ₀ σ₀ ε₀ : ℝ} (hν : 0 < ν) (hσ₀ : 0 < σ₀)
    (hε₀ : ε₀ ∈ Ioo (-1) 1) :
    ∃ (ω : Set (EuclideanSpace ℝ (Fin 3))) (M_smooth L_seam : ℝ → ℝ),
      IsSeamRegularFamily estParamSpace ω univ (estParamDensity ν) volume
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
  have hδ_b_ler : δ_b ≤ r₀ := min_le_right _ _
  let ω : Set (EuclideanSpace ℝ (Fin 3)) := ball τ₀ (2 * r₀)
  let K : Set (EuclideanSpace ℝ (Fin 3)) := closedBall τ₀ (2 * r₀)
  have hK_sub : K ⊆ estParamSpace := by
    intro τ hτ
    have hd : ‖τ - τ₀‖ ≤ 2 * r₀ := by rwa [← dist_eq_norm, ← mem_closedBall]
    have h1 : |τ 1 - σ₀| ≤ 2 * r₀ := (PiLp.norm_apply_le (τ - τ₀) 1).trans hd
    have h2 : |τ 2 - ε₀| ≤ 2 * r₀ := (PiLp.norm_apply_le (τ - τ₀) 2).trans hd
    rw [abs_le] at h1 h2
    refine ⟨by linarith, ⟨?_, ?_⟩⟩
    · linarith [min_le_right (1 - ε₀) (1 + ε₀)]
    · linarith [min_le_left (1 - ε₀) (1 + ε₀)]
  have hK_bounds : ∀ τ ∈ K, δ_b ≤ τ 1 ∧ τ 1 ≤ σ₀ + 2 * r₀ ∧ δ_b ≤ 1 - τ 2 ∧ δ_b ≤ 1 + τ 2 := by
    intro τ hτ
    have hd : ‖τ - τ₀‖ ≤ 2 * r₀ := by rwa [← dist_eq_norm, ← mem_closedBall]
    have h1 : |τ 1 - σ₀| ≤ 2 * r₀ := (PiLp.norm_apply_le (τ - τ₀) 1).trans hd
    have h2 : |τ 2 - ε₀| ≤ 2 * r₀ := (PiLp.norm_apply_le (τ - τ₀) 2).trans hd
    rw [abs_le] at h1 h2
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · linarith [min_le_left (1 - ε₀) (1 + ε₀)]
    · linarith [min_le_right (1 - ε₀) (1 + ε₀)]
  have hω_sub : ω ⊆ estParamSpace := ball_subset_closedBall.trans hK_sub
  obtain ⟨CH, hCH_nn, hCH⟩ := est_H_bound_on_ball hK_sub
  let B_scale : ℝ := 2 * (σ₀ + 2 * r₀)
  have hB_scale : 0 < B_scale := by dsimp [B_scale]; positivity
  let R1 : ℝ := max 1 ν
  let R2 : ℝ := max 1 (ν ^ 2)
  let R3 : ℝ := max 1 (ν ^ 3)
  let C_Q3 : ℝ := ν⁻¹ * CH * (6 + 6 * B_scale + B_scale ^ 2) * R1
  let C_Q21 : ℝ :=
    (ν⁻¹ * CH) ^ 2 * (4 * B_scale + 10 * B_scale ^ 2 + 6 * B_scale ^ 3 + B_scale ^ 4) * R2
  let C_Q111 : ℝ :=
    (ν⁻¹ * CH) ^ 3 * (8 * B_scale ^ 3 + 12 * B_scale ^ 4 + 6 * B_scale ^ 5 + B_scale ^ 6) * R3
  let C_smooth : ℝ := CH + ((ν + 1) / 2) * (C_Q3 + 3 * C_Q21 + 2 * C_Q111)
  let M_smooth : ℝ → ℝ := fun _ ↦ C_smooth
  let C_lip : ℝ := 9 * estSeamEntryBound ν σ₀ r₀ δ_b
  let L_seam : ℝ → ℝ := fun _ ↦ C_lip
  have : IsProbabilityMeasure (paramMeasure (estParamDensity ν) volume τ₀) := by
    rw [paramMeasure_estParamDensity, hτ₀_0, hτ₀_1, hτ₀_2]
    exact isProbabilityMeasure_estMeasure hσ₀ hε₀ hν
  refine ⟨ω, M_smooth, L_seam, ?_⟩
  refine {
    measurable_density := fun τ _ ↦ measurable_estPDFReal _ _ _ _
    integrable_density := fun τ _ ↦ by
      have heq_fn : estParamDensity ν τ = fun x ↦ esgtPDFReal (τ 0) (τ 1) (τ 2) 2 (ν / 2) x := by
        ext x; simp only [estParamDensity_def, estPDFReal_eq_esgtPDFReal]
      rw [heq_fn]
      exact integrable_esgtPDFReal (τ 0) (τ 1) (τ 2) 2 (ν / 2)
    integral_density_eq_one := fun τ hτ ↦ by
      simp only [estParamDensity_def, estPDFReal_eq_esgtPDFReal]
      exact integral_esgtPDFReal hτ.1 hτ.2 two_pos (half_pos hν)
    identifiable := est_identifiable hν
    measurableSet_support := MeasurableSet.univ
    pos_iff_mem_support := fun τ hτ x ↦ iff_of_true trivial (estPDFReal_pos hτ.1 hτ.2 hν x)
    eq_zero_of_notMem_support := fun _ _ _ h ↦ (h trivial).elim
    subset_param := hω_sub
    isOpen_nhd := isOpen_ball
    mem_nhd := mem_ball_self (by positivity)
    differentiableAt_log := fun x _ τ hτ ↦
      differentiableAt_log_estParamDensity hν (hω_sub hτ) x
    continuousOn_score := fun x _ ↦
      est_continuousOn_score hν hδ_b hδ_b_le1 hK_sub hK_bounds x
    measurable_seam := by
      have h : (fun x : ℝ ↦ |x - θ₀|) = fun x ↦ (0 : ℝ) + |x - θ₀| := by
        ext x; exact (zero_add _).symm
      rw [h]
      exact measurable_const.add (continuous_id.sub continuous_const).abs.measurable
    seam_nonneg := fun x ↦ abs_nonneg _
    ae_seam_pos := by
      rw [paramMeasure_estParamDensity, hτ₀_0, hτ₀_1, hτ₀_2, estMeasure_def]
      refine (MeasureTheory.withDensity_absolutelyContinuous _ _) ?_
      have h_eq : {x : ℝ | (fun x ↦ 0 < |x - θ₀|) x}ᶜ = {θ₀} := by ext a; simp [sub_eq_zero]
      change volume {x : ℝ | (fun x ↦ 0 < |x - θ₀|) x}ᶜ = 0
      rw [h_eq, measure_singleton]
    measurable_smooth_bound := by dsimp [M_smooth]; fun_prop
    smooth_bound_nonneg := fun _ ↦ by
      dsimp [M_smooth, C_smooth, C_Q3, C_Q21, C_Q111, R1, R2, R3]; positivity
    integrable_smooth_bound := integrable_const _
    contDiffOn_off_seam := fun x _ ↦ by
      have hsub : ω ∩ ball τ₀ |x - θ₀| ⊆ {τ ∈ estParamSpace | τ 0 ≠ x} := by
        intro τ hτ
        refine ⟨hω_sub hτ.1, fun h0 ↦ ?_⟩
        have hτb : τ ∈ ball τ₀ |x - θ₀| := hτ.2
        rw [mem_ball, dist_eq_norm] at hτb
        have hd : |τ 0 - θ₀| < |x - θ₀| := (PiLp.norm_apply_le (τ - τ₀) 0).trans_lt hτb
        rw [h0] at hd; exact lt_irrefl _ hd
      exact (contDiffOn_log_estParamDensity_off_seam hν x).mono hsub
    abs_partialDeriv₃_le := fun x _ τ hτ j k l ↦ by
      have hx : τ 0 ≠ x := by
        intro h0
        have hτb : τ ∈ ball τ₀ |x - θ₀| := hτ.2
        rw [mem_ball, dist_eq_norm] at hτb
        have hd : |τ 0 - θ₀| < |x - θ₀| := (PiLp.norm_apply_le (τ - τ₀) 0).trans_lt hτb
        rw [h0] at hd; exact lt_irrefl _ hd
      exact est_third_deriv_log_le hν hσ₀ hr₀ hδ_b hCH_nn hK_sub hK_bounds
        (fun _ hsgn ↦ est_H_contDiffOn hsgn) est_log_sigma_contDiffOn hCH x ⟨hτ.1, hx⟩ j k l
    measurable_seam_lip := by dsimp [L_seam]; fun_prop
    seam_lip_nonneg := fun _ ↦
      mul_nonneg (by norm_num) (estSeamEntryBound_nonneg hν (by positivity) hδ_b.le)
    integrable_seam_lip := integrable_const _
    exists_seam_ball := ⟨r₀, hr₀, closedBall_subset_ball (by linarith), fun x _ _ τ₁ hτ₁ τ₂ hτ₂ ↦
      est_score_seam_lipschitz hν hr₀ hδ_b hδ_b_le1 hK_sub hK_bounds x hτ₁ hτ₂⟩
    memLp_score_two := (fisherInfoMatrix_estParamDensity hν
      (hω_sub (mem_ball_self (by positivity)))).2.1
    integral_score_eq_zero := (fisherInfoMatrix_estParamDensity hν
      (hω_sub (mem_ball_self (by positivity)))).2.2.1
    integrable_hessian := (fisherInfoMatrix_estParamDensity hν
      (hω_sub (mem_ball_self (by positivity)))).2.2.2.1
    bartlett_identity := (fisherInfoMatrix_estParamDensity hν
      (hω_sub (mem_ball_self (by positivity)))).2.2.2.2
  }

end Papers.arxiv_1707_05857
