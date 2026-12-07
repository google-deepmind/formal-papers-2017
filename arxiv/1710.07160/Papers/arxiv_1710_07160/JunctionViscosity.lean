module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo and Rosario Maggistro,
"Hybrid thermostatic approximations of junctions for some optimal control problems on networks",
arXiv:1710.07160 (v1), https://arxiv.org/abs/1710.07160. Original paper copyright (c) 2017 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1710_07160.ViscosityComparison

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Twofold and Threefold Junction HJB Viscosity Theory on Star Networks

This module develops the 1D junction Hamilton–Jacobi–Bellman (HJB) viscosity theory on `ℝ` and on
the three-branch star network `ThreeStar` (`TR`) for Sections 3–4 of Bagagiolo and Maggistro
(`arXiv:1710.07160v3`), proved under standard Lean axioms.

## Main declarations

* `IsViscositySubsolOn.sup`, `IsViscositySupersolOn.inf`,
  `antitoneOn_Icc_of_visc_deriv_nonpos`,
  `monotoneOn_Icc_of_visc_deriv_nonneg`: lattice closure and 1D viscosity
  superdifferential monotonicity on `[a, b]`.
* `IsTwofoldJunctionSubsol`, `IsTwofoldJunctionSupersol`,
  `IsTwofoldJunctionSol`, `isTwofoldJunctionSol_of_coupled_limit`:
  twofold junction HJB viscosity problem and coupled thermostatic exit-time limit theorem.
* `ThreeStar`, `junctionPt`, `branchPt`,
  `coord`, `mkThreeStarFun`, `IsBoundedThreeStar`,
  `twoBranchSet`, `twoBranchEmbed`: metric three-branch star network.
* `branchRightDeriv`, `IsThreefoldTestFun`,
  `IsKirchhoffTestFun`, `IsThreefoldJunctionSol`,
  `IsKirchhoffJunctionSol`, `IsPairwiseJunctionSol`,
  `IsPairwiseKirchhoffSubsol`, `IsPairwiseKirchhoffSupersolOnPair`,
  `IsPairwiseKirchhoffSolOnPair`: threefold and pairwise junction viscosity theory.

## Source correspondence

* `\label{thm:ishii}`, `\label{eq:HJBproblem}`, `\label{Confronto}`:
  `IsTwofoldJunctionSol`, `isTwofoldJunctionSol_of_coupled_limit`,
  `antitoneOn_Icc_of_visc_deriv_nonpos`.
* `\label{def_giromondo}`, `\label{test_function}`, `\label{defsubsup}`, `\label{thm:ishiitre}`,
  `\label{eq:HJBproblem3}`: `ThreeStar`, `IsThreefoldTestFun`,
  `IsKirchhoffTestFun`, `IsThreefoldJunctionSol`,
  `IsKirchhoffJunctionSol`.
* `\label{eq:HJBproblem3'}`: `IsPairwiseJunctionSol`,
  `IsPairwiseKirchhoffSubsol`, `IsPairwiseKirchhoffSupersolOnPair`,
  `IsPairwiseKirchhoffSolOnPair`.

## Formalization notes

None.
-/

public section
noncomputable section
open Filter Set Topology

namespace Papers.arxiv_1710_07160

/-! ### Section 1: Viscosity Calculus Supplements and 1D Exponential-Barrier Monotonicity -/

private lemma deriv_comp_neg_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x : ℝ) :
    deriv (fun y ↦ f (-y)) x = -deriv f (-x) := by
  have hdf : HasDerivAt f (deriv f (-x)) (-x) :=
    (hf.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hdc : HasDerivAt (fun y ↦ f (-y)) (deriv f (-x) * -1) x := hdf.comp x (hasDerivAt_neg x)
  simpa using hdc.deriv

/-- Pointwise maximum of two viscosity subsolutions on `Ω` is a viscosity subsolution on `Ω`. -/
theorem IsViscositySubsolOn.sup {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsViscositySubsolOn lam H Ω u₁) (hu₂ : IsViscositySubsolOn lam H Ω u₂) :
    IsViscositySubsolOn lam H Ω (fun x ↦ max (u₁ x) (u₂ x)) := by
  refine isViscositySubsolOn_iff.mpr
    ⟨hu₁.continuousOn.sup hu₂.continuousOn, fun x₀ hx₀ φ hφ hm ↦ ?_⟩
  rcases le_total (u₁ x₀) (u₂ x₀) with hle | hle
  · rw [max_eq_right hle]; refine hu₂.subsol_ineq hx₀ hφ ?_
    filter_upwards [hm] with x hx
    change max (u₁ x) (u₂ x) - φ x ≤ max (u₁ x₀) (u₂ x₀) - φ x₀ at hx
    rw [max_eq_right hle] at hx; linarith [le_max_right (u₁ x) (u₂ x)]
  · rw [max_eq_left hle]; refine hu₁.subsol_ineq hx₀ hφ ?_
    filter_upwards [hm] with x hx
    change max (u₁ x) (u₂ x) - φ x ≤ max (u₁ x₀) (u₂ x₀) - φ x₀ at hx
    rw [max_eq_left hle] at hx; linarith [le_max_left (u₁ x) (u₂ x)]

/-- Pointwise minimum of two viscosity supersolutions on `Ω` is a viscosity supersolution on `Ω`. -/
theorem IsViscositySupersolOn.inf {lam : ℝ} {H : ℝ → ℝ → ℝ} {Ω : Set ℝ} {v₁ v₂ : ℝ → ℝ}
    (hv₁ : IsViscositySupersolOn lam H Ω v₁) (hv₂ : IsViscositySupersolOn lam H Ω v₂) :
    IsViscositySupersolOn lam H Ω (fun x ↦ min (v₁ x) (v₂ x)) := by
  rw [isViscositySupersolOn_iff_subsol_dual] at hv₁ hv₂ ⊢
  exact (hv₁.sup hv₂).congr fun x _ ↦ by
    change max (-v₁ x) (-v₂ x) = -min (v₁ x) (v₂ x)
    rcases le_total (v₁ x) (v₂ x) with h | h <;> simp [h]

/-- **1D Viscosity Antitonicity Principle**: if `a ≤ b`, `w` is continuous on `[a, b]`, and every
`C^1` test function `φ` touching `w` from above on `(a, b)` satisfies `deriv φ z ≤ 0`, then `w` is
antitone on `[a, b]`. -/
theorem antitoneOn_Icc_of_visc_deriv_nonpos {a b : ℝ} {w : ℝ → ℝ} (hab : a ≤ b)
    (hw_cont : ContinuousOn w (Set.Icc a b))
    (hvisc : ∀ z ∈ Set.Ioo a b, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
      IsLocalMaxOn (fun x ↦ w x - φ x) (Set.Ioo a b) z → deriv φ z ≤ 0) :
    AntitoneOn w (Set.Icc a b) := by
  rcases isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hw_cont.abs with ⟨x_m, _, hx_m⟩
  set B := |w x_m|; have hB_nn : 0 ≤ B := abs_nonneg _
  intro x₁ hx₁ x₂ hx₂ hx_le; rcases eq_or_lt_of_le hx_le with rfl | hx_lt; · exact le_rfl
  by_contra! hw_lt
  have hsub : Set.Icc x₁ x₂ ⊆ Set.Icc a b := fun x hx ↦ ⟨hx₁.1.trans hx.1, hx.2.trans hx₂.2⟩
  rcases Metric.continuousWithinAt_iff.mp
    ((hw_cont.mono hsub).continuousWithinAt ⟨le_of_lt hx_lt, le_rfl⟩) ((w x₂ - w x₁) / 2)
    (by linarith) with ⟨r, hr, hball⟩
  set c := max ((x₁ + x₂) / 2) (x₂ - r / 2)
  have hc_gt : x₁ < c := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hc_lt : c < x₂ := max_lt (by linarith) (by linarith)
  have hc_mem : c ∈ Set.Icc x₁ x₂ := ⟨le_of_lt hc_gt, le_of_lt hc_lt⟩
  have hwc_dist : |w c - w x₂| < (w x₂ - w x₁) / 2 := by
    simpa [Real.dist_eq] using hball hc_mem (by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith [le_max_right ((x₁ + x₂) / 2) (x₂ - r / 2)])
  set Δ := w c - w x₁; have hΔ_eq : Δ = w c - w x₁ := rfl
  have hΔ_pos : 0 < Δ := by linarith [(abs_lt.mp hwc_dist).1]
  set K := (4 * (2 * B + 1) / Δ + 1) / (x₂ - c) with hK_def; have hK_pos : 0 < K := by positivity
  have hexp_c : (2 * B + 1) * Real.exp (K * (c - x₂)) < Δ / 4 := by
    have hexp_gt : 4 * (2 * B + 1) / Δ < Real.exp (K * (x₂ - c)) := by
      have hKc : K * (x₂ - c) = 4 * (2 * B + 1) / Δ + 1 := by
        rw [hK_def, div_mul_cancel₀ _ (by linarith)]
      linarith [Real.add_one_le_exp (K * (x₂ - c)), hKc]
    rw [show K * (c - x₂) = -(K * (x₂ - c)) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_lt_iff₀ (Real.exp_pos _)]
    calc 2 * B + 1 = (Δ / 4) * (4 * (2 * B + 1) / Δ) := by field_simp
      _ < (Δ / 4) * Real.exp (K * (x₂ - c)) := mul_lt_mul_of_pos_left hexp_gt (by positivity)
  let φ : ℝ → ℝ := fun x ↦
    (Δ / (4 * (x₂ - x₁))) * (x - x₁) + (2 * B + 1) * Real.exp (K * (x - x₂))
  have hφ_cd : ContDiff ℝ 1 φ :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).add (contDiff_const.mul
      (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  rcases isCompact_Icc.exists_isMaxOn ⟨c, hc_mem⟩
    ((hw_cont.mono hsub).sub hφ_cd.continuous.continuousOn) with ⟨z, hz_mem, hz_max⟩
  have hφ_c_lt : φ c < Δ / 2 := by
    have hlin := mul_lt_mul_of_pos_left (show c - x₁ < x₂ - x₁ by linarith)
      (show 0 < Δ / (4 * (x₂ - x₁)) by positivity)
    have heq : (Δ / (4 * (x₂ - x₁))) * (x₂ - x₁) = Δ / 4 := by field_simp
    dsimp only [φ]; linarith
  have hz_gt : x₁ < z := lt_of_le_of_ne hz_mem.1 fun hzx₁ ↦ by
    subst hzx₁; have hle : w c - φ c ≤ w x₁ - φ x₁ := hz_max hc_mem
    have : 0 < φ x₁ := by
      dsimp only [φ]; rw [sub_self, mul_zero, zero_add]
      have := Real.exp_pos (K * (x₁ - x₂)); positivity
    linarith
  have hz_lt : z < x₂ := lt_of_le_of_ne hz_mem.2 fun hzx₂ ↦ by
    subst hzx₂; have hle : w c - φ c ≤ w z - φ z := hz_max hc_mem
    have : 2 * B + 1 < φ z := by
      dsimp only [φ]; rw [sub_self, mul_zero, Real.exp_zero, mul_one]
      have : 0 < (Δ / (4 * (z - x₁))) * (z - x₁) := by positivity
      linarith
    linarith [(abs_le.mp (show |w c| ≤ B from hx_m (hsub hc_mem))).1,
      (abs_le.mp (show |w x₁| ≤ B from hx_m hx₁)).1,
      (abs_le.mp (show |w z| ≤ B from hx_m (hsub ⟨le_of_lt hx_lt, le_rfl⟩))).2]
  have hdφ : HasDerivAt φ ((Δ / (4 * (x₂ - x₁))) * 1 +
      (2 * B + 1) * (Real.exp (K * (z - x₂)) * (K * 1))) z :=
    (((hasDerivAt_id z).sub_const x₁).const_mul (Δ / (4 * (x₂ - x₁)))).add
      (((Real.hasDerivAt_exp (K * (z - x₂))).comp z
        (((hasDerivAt_id z).sub_const x₂).const_mul K)).const_mul (2 * B + 1))
  have hderiv_pos : 0 < deriv φ z := by
    rw [hdφ.deriv]; have := Real.exp_pos (K * (z - x₂)); positivity
  have hz_loc : IsLocalMaxOn (fun x ↦ w x - φ x) (Set.Ioo a b) z := by
    filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds hz_gt hz_lt)] with x hx using hz_max hx
  linarith [hvisc z ⟨lt_of_le_of_lt hx₁.1 hz_gt, lt_of_lt_of_le hz_lt hx₂.2⟩ φ hφ_cd hz_loc]

/-- **1D Viscosity Monotonicity Principle**: if `a ≤ b`, `w` is continuous on `[a, b]`, and every
`C^1` test function `φ` touching `w` from above on `(a, b)` satisfies `0 ≤ deriv φ z`, then `w` is
monotone on `[a, b]`. -/
theorem monotoneOn_Icc_of_visc_deriv_nonneg {a b : ℝ} {w : ℝ → ℝ} (hab : a ≤ b)
    (hw_cont : ContinuousOn w (Set.Icc a b))
    (hvisc : ∀ z ∈ Set.Ioo a b, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
      IsLocalMaxOn (fun x ↦ w x - φ x) (Set.Ioo a b) z → 0 ≤ deriv φ z) :
    MonotoneOn w (Set.Icc a b) := by
  have hw_neg : ContinuousOn (fun x ↦ w (-x)) (Set.Icc (-b) (-a)) :=
    hw_cont.comp continuous_neg.continuousOn fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hant := antitoneOn_Icc_of_visc_deriv_nonpos (neg_le_neg hab) hw_neg fun z hz φ hφ hm ↦ by
    have ht : Tendsto (fun y : ℝ ↦ -y) (𝓝 (-z)) (𝓝 z) := by simpa using continuous_neg.tendsto (-z)
    have hmax' : IsLocalMaxOn (fun y ↦ w y - φ (-y)) (Set.Ioo a b) (-z) := by
      filter_upwards [nhdsWithin_le_nhds (ht.eventually (eventually_nhdsWithin_iff.mp hm)),
        self_mem_nhdsWithin] with y hy hyIoo
      simpa using hy ⟨neg_lt_neg hyIoo.2, neg_lt_neg hyIoo.1⟩
    have hineq := hvisc (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩ (fun y ↦ φ (-y))
      (hφ.comp contDiff_neg) hmax'
    rw [deriv_comp_neg_of_contDiff hφ (-z), neg_neg] at hineq; linarith
  intro x₁ hx₁ x₂ hx₂ hx_le
  simpa using hant ⟨neg_le_neg hx₂.2, neg_le_neg hx₂.1⟩ ⟨neg_le_neg hx₁.2, neg_le_neg hx₁.1⟩
    (neg_le_neg hx_le)

/-! ### Section 2: Twofold Junction HJB Problem and Coupled Thermostatic Limit Engine -/

section TwofoldDefs
variable (lam : ℝ) (H₁ H₂ : ℝ → ℝ → ℝ)

/-- Viscosity subsolution of the one-dimensional twofold junction HJB problem on `ℝ`. -/
def IsTwofoldJunctionSubsol (u : ℝ → ℝ) : Prop :=
  Continuous u ∧ IsViscositySubsolOn lam H₁ (Set.Ioi 0) u ∧
    IsViscositySubsolOn lam H₂ (Set.Iio 0) u ∧ ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
      IsLocalMax (fun x ↦ u x - φ x) 0 →
      min (lam * u 0 + H₁ 0 (deriv φ 0)) (lam * u 0 + H₂ 0 (deriv φ 0)) ≤ 0
theorem isTwofoldJunctionSubsol_def (u : ℝ → ℝ) : IsTwofoldJunctionSubsol lam H₁ H₂ u =
    (Continuous u ∧ IsViscositySubsolOn lam H₁ (Set.Ioi 0) u ∧
      IsViscositySubsolOn lam H₂ (Set.Iio 0) u ∧ ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
        IsLocalMax (fun x ↦ u x - φ x) 0 →
        min (lam * u 0 + H₁ 0 (deriv φ 0)) (lam * u 0 + H₂ 0 (deriv φ 0)) ≤ 0) := by
  rw [IsTwofoldJunctionSubsol]

/-- Viscosity supersolution of the one-dimensional twofold junction HJB problem on `ℝ`. -/
def IsTwofoldJunctionSupersol (v : ℝ → ℝ) : Prop :=
  Continuous v ∧ IsViscositySupersolOn lam H₁ (Set.Ioi 0) v ∧
    IsViscositySupersolOn lam H₂ (Set.Iio 0) v ∧ ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
      IsLocalMin (fun x ↦ v x - φ x) 0 →
      0 ≤ max (lam * v 0 + H₁ 0 (deriv φ 0)) (lam * v 0 + H₂ 0 (deriv φ 0))
theorem isTwofoldJunctionSupersol_def (v : ℝ → ℝ) : IsTwofoldJunctionSupersol lam H₁ H₂ v =
    (Continuous v ∧ IsViscositySupersolOn lam H₁ (Set.Ioi 0) v ∧
      IsViscositySupersolOn lam H₂ (Set.Iio 0) v ∧ ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
        IsLocalMin (fun x ↦ v x - φ x) 0 →
        0 ≤ max (lam * v 0 + H₁ 0 (deriv φ 0)) (lam * v 0 + H₂ 0 (deriv φ 0))) := by
  rw [IsTwofoldJunctionSupersol]

/-- Viscosity solution of the one-dimensional twofold junction HJB problem on `ℝ`. -/
def IsTwofoldJunctionSol (u : ℝ → ℝ) : Prop :=
  IsTwofoldJunctionSubsol lam H₁ H₂ u ∧ IsTwofoldJunctionSupersol lam H₁ H₂ u
theorem isTwofoldJunctionSol_def (u : ℝ → ℝ) : IsTwofoldJunctionSol lam H₁ H₂ u =
    (IsTwofoldJunctionSubsol lam H₁ H₂ u ∧ IsTwofoldJunctionSupersol lam H₁ H₂ u) := by
  rw [IsTwofoldJunctionSol]

end TwofoldDefs

@[grind =] theorem isTwofoldJunctionSubsol_iff {lam : ℝ} {H₁ H₂ : ℝ → ℝ → ℝ} {u : ℝ → ℝ} :
    IsTwofoldJunctionSubsol lam H₁ H₂ u ↔ Continuous u ∧ IsViscositySubsolOn lam H₁ (Set.Ioi 0) u ∧
      IsViscositySubsolOn lam H₂ (Set.Iio 0) u ∧ ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
        IsLocalMax (fun x ↦ u x - φ x) 0 →
        min (lam * u 0 + H₁ 0 (deriv φ 0)) (lam * u 0 + H₂ 0 (deriv φ 0)) ≤ 0 := by
  rw [isTwofoldJunctionSubsol_def]
@[grind =] theorem isTwofoldJunctionSupersol_iff {lam : ℝ} {H₁ H₂ : ℝ → ℝ → ℝ} {v : ℝ → ℝ} :
    IsTwofoldJunctionSupersol lam H₁ H₂ v ↔
      Continuous v ∧ IsViscositySupersolOn lam H₁ (Set.Ioi 0) v ∧
        IsViscositySupersolOn lam H₂ (Set.Iio 0) v ∧ ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
          IsLocalMin (fun x ↦ v x - φ x) 0 →
          0 ≤ max (lam * v 0 + H₁ 0 (deriv φ 0)) (lam * v 0 + H₂ 0 (deriv φ 0)) := by
  rw [isTwofoldJunctionSupersol_def]
@[simp, grind =] theorem isTwofoldJunctionSol_iff {lam : ℝ} {H₁ H₂ : ℝ → ℝ → ℝ} {u : ℝ → ℝ} :
    IsTwofoldJunctionSol lam H₁ H₂ u ↔
      IsTwofoldJunctionSubsol lam H₁ H₂ u ∧ IsTwofoldJunctionSupersol lam H₁ H₂ u := by
  rw [isTwofoldJunctionSol_def]

/-- Negation duality between twofold junction supersolutions and twofold junction subsolutions. -/
theorem isTwofoldJunctionSupersol_iff_subsol_dual {lam : ℝ} {H₁ H₂ : ℝ → ℝ → ℝ} {v : ℝ → ℝ} :
    IsTwofoldJunctionSupersol lam H₁ H₂ v ↔ IsTwofoldJunctionSubsol lam
      (fun x p ↦ -H₁ x (-p)) (fun x p ↦ -H₂ x (-p)) (fun x ↦ -v x) := by
  rw [isTwofoldJunctionSupersol_iff, isTwofoldJunctionSubsol_iff,
    isViscositySupersolOn_iff_subsol_dual, isViscositySupersolOn_iff_subsol_dual]
  refine ⟨fun ⟨hvc, hv₁, hv₂, hv0⟩ ↦ ⟨hvc.neg, hv₁, hv₂, fun φ hφ hmax ↦ ?_⟩,
    fun ⟨hvc, hv₁, hv₂, hv0⟩ ↦ ⟨by simpa using hvc.neg, hv₁, hv₂, fun φ hφ hmin ↦ ?_⟩⟩
  · have hineq := hv0 (fun x ↦ -φ x) hφ.neg (by filter_upwards [hmax] with x hx; linarith)
    rw [show deriv (fun x ↦ -φ x) 0 = -deriv φ 0 from deriv.neg] at hineq
    rcases le_max_iff.mp hineq with h | h
    · exact min_le_of_left_le (by linarith)
    · exact min_le_of_right_le (by linarith)
  · have hineq : min (lam * -v 0 + -H₁ 0 (-deriv (fun x ↦ -φ x) 0))
        (lam * -v 0 + -H₂ 0 (-deriv (fun x ↦ -φ x) 0)) ≤ 0 :=
      hv0 (fun x ↦ -φ x) hφ.neg (by filter_upwards [hmin] with x hx; linarith)
    rw [show deriv (fun x ↦ -φ x) 0 = -deriv φ 0 from deriv.neg, neg_neg] at hineq
    rcases min_le_iff.mp hineq with h | h
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)

/-- Spatial reflection `x ↦ -x` swaps the two branches of `IsTwofoldJunctionSubsol`. -/
theorem IsTwofoldJunctionSubsol.reflect {lam : ℝ} {H₁ H₂ : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hu : IsTwofoldJunctionSubsol lam H₁ H₂ u) :
    IsTwofoldJunctionSubsol lam (fun x p ↦ H₂ (-x) (-p)) (fun x p ↦ H₁ (-x) (-p))
      (fun x ↦ u (-x)) := by
  rcases isTwofoldJunctionSubsol_iff.mp hu with ⟨huc, hu₁, hu₂, hu0⟩
  have hu₂_r := hu₂.reflect; rw [show (fun x : ℝ ↦ -x) ⁻¹' Iio 0 = Ioi 0 by ext; simp] at hu₂_r
  have hu₁_r := hu₁.reflect; rw [show (fun x : ℝ ↦ -x) ⁻¹' Ioi 0 = Iio 0 by ext; simp] at hu₁_r
  refine isTwofoldJunctionSubsol_iff.mpr ⟨huc.comp continuous_neg, hu₂_r, hu₁_r, fun φ hφ hmax ↦ ?_⟩
  have ht0 : Tendsto (fun y : ℝ ↦ -y) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0 : ℝ)
  have hineq := hu0 (fun y ↦ φ (-y)) (hφ.comp contDiff_neg) (by
    filter_upwards [ht0.eventually hmax] with y hy; simpa using hy)
  rw [deriv_comp_neg_of_contDiff hφ 0, neg_zero] at hineq; rwa [neg_zero, min_comm]

/-- Spatial reflection `x ↦ -x` swaps the two branches of `IsTwofoldJunctionSupersol`. -/
theorem IsTwofoldJunctionSupersol.reflect {lam : ℝ} {H₁ H₂ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hv : IsTwofoldJunctionSupersol lam H₁ H₂ v) :
    IsTwofoldJunctionSupersol lam (fun x p ↦ H₂ (-x) (-p)) (fun x p ↦ H₁ (-x) (-p))
      (fun x ↦ v (-x)) := by
  rw [isTwofoldJunctionSupersol_iff_subsol_dual] at hv ⊢; exact hv.reflect

/-- Spatial reflection `x ↦ -x` swaps the two branches of `IsTwofoldJunctionSol`. -/
theorem IsTwofoldJunctionSol.reflect {lam : ℝ} {H₁ H₂ : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hu : IsTwofoldJunctionSol lam H₁ H₂ u) :
    IsTwofoldJunctionSol lam (fun x p ↦ H₂ (-x) (-p)) (fun x p ↦ H₁ (-x) (-p))
      (fun x ↦ u (-x)) := ⟨hu.1.reflect, hu.2.reflect⟩

private lemma exit_strict_max_at_left {lam ε r g : ℝ} {H : ℝ → ℝ → ℝ} {u ψ : ℝ → ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < r / 2) (hψ : ContDiff ℝ 1 ψ)
    (hu : IsExitViscositySubsolIci lam H (-ε) g u)
    (hpos : ∀ z ∈ Set.Icc (-ε) r, 0 < lam * u z + H z (deriv ψ z))
    (hr_lt : u r - ψ r < u 0 - ψ 0) : u ε - ψ ε < u (-ε) - ψ (-ε) ∧ u (-ε) ≤ g := by
  rcases isExitViscositySubsolIci_iff.mp hu with ⟨hu_cont, hu_int, hu_bd⟩
  have hcont : ContinuousOn (fun x ↦ u x - ψ x) (Set.Icc (-ε) r) :=
    (hu_cont.mono fun _ (hx : _ ∈ Set.Icc (-ε) r) ↦ hx.1).sub hψ.continuous.continuousOn
  rcases isCompact_Icc.exists_isMaxOn ⟨0, by linarith, by linarith⟩ hcont with ⟨x₁, hx₁, hx₁_max⟩
  have hx₁_ne_r : x₁ ≠ r := fun hxr ↦ by
    subst hxr; have h0 : u 0 - ψ 0 ≤ u x₁ - ψ x₁ := hx₁_max ⟨by linarith, by linarith⟩; linarith
  have hx₁_eq : x₁ = -ε := by
    by_contra hne; have hgt := lt_of_le_of_ne hx₁.1 (Ne.symm hne)
    have hloc : IsLocalMaxOn (fun x ↦ u x - ψ x) (Set.Ioi (-ε)) x₁ := by
      filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds hgt (lt_of_le_of_ne hx₁.2 hx₁_ne_r))]
        with x hx using hx₁_max hx
    linarith [hu_int.subsol_ineq hgt hψ hloc, hpos x₁ hx₁]
  refine ⟨?_, ?_⟩
  · by_contra! hge
    have hloc : IsLocalMaxOn (fun x ↦ u x - ψ x) (Set.Ioi (-ε)) ε := by
      filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds (show -ε < ε by linarith)
        (show ε < r by linarith))] with x hx
      exact (show u x - ψ x ≤ u x₁ - ψ x₁ from hx₁_max hx).trans (hx₁_eq ▸ hge)
    linarith [hu_int.subsol_ineq (show -ε < ε by linarith) hψ hloc,
      hpos ε (show ε ∈ Set.Icc (-ε) r from ⟨by linarith, by linarith⟩)]
  · have hnhds : Set.Icc (-ε) r ∈ 𝓝[Set.Ici (-ε)] (-ε) :=
      mem_nhdsWithin.mpr ⟨Set.Iio r, isOpen_Iio, show -ε < r by linarith,
        fun x hx ↦ ⟨hx.2, le_of_lt hx.1⟩⟩
    have hbd_loc : IsLocalMaxOn (fun x ↦ u x - ψ x) (Set.Ici (-ε)) (-ε) := by
      filter_upwards [hnhds] with x hx
      exact hx₁_eq ▸ (show u x - ψ x ≤ u x₁ - ψ x₁ from hx₁_max hx)
    rcases min_le_iff.mp (hu_bd ψ hψ hbd_loc) with h | h
    · linarith [hpos (-ε) (show -ε ∈ Set.Icc (-ε) r from ⟨le_rfl, by linarith⟩)]
    · linarith

private lemma isTwofoldJunctionSubsol_of_coupled_limit {lam : ℝ} {H₁ H₂ V₁ V₂ : ℝ → ℝ → ℝ}
    {V : ℝ → ℝ} (hlam : 0 < lam) (hH₁ : IsRegularHamiltonian1D H₁)
    (hH₂ : IsRegularHamiltonian1D H₂) (hV_cont : Continuous V)
    (hV₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsExitViscositySubsolIci lam H₁ (-ε) (V₂ ε (-ε)) (V₁ ε))
    (hV₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsExitViscositySubsolIic lam H₂ ε (V₁ ε ε) (V₂ ε))
    (htend₁ : TendstoLocallyUniformlyOn V₁ V (𝓝[>] 0) (Set.Ioi 0))
    (htend₂ : TendstoLocallyUniformlyOn V₂ V (𝓝[>] 0) (Set.Iio 0))
    (hunif : ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ x ∈ Set.Icc (-ε) 1, |V₁ ε x - V x| < η) ∧
        (∀ x ∈ Set.Icc (-1) ε, |V₂ ε x - V x| < η)) : IsTwofoldJunctionSubsol lam H₁ H₂ V := by
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hsub₁ := isViscositySubsolOn_of_tendstoLocallyUniformlyOn isOpen_Ioi hH₁.continuous_uncurry
    htend₁ (by
      filter_upwards [hV₁, self_mem_nhdsWithin] with ε h1 (hε : 0 < ε)
      exact (isExitViscositySubsolIci_iff.mp h1).2.1.mono_open
        (fun x (hx : 0 < x) ↦ show -ε < x by linarith) isOpen_Ioi)
  have hsub₂ := isViscositySubsolOn_of_tendstoLocallyUniformlyOn isOpen_Iio hH₂.continuous_uncurry
    htend₂ (by
      filter_upwards [hV₂, self_mem_nhdsWithin] with ε h2 (hε : 0 < ε)
      exact (isExitViscositySubsolIic_iff.mp h2).2.1.mono_open
        (fun x (hx : x < 0) ↦ show x < ε by linarith) isOpen_Iio)
  refine isTwofoldJunctionSubsol_iff.mpr ⟨hV_cont, hsub₁, hsub₂, fun φ hφ hmax ↦ ?_⟩
  let ψ : ℝ → ℝ := fun x ↦ φ x + x ^ 2; have hψ : ContDiff ℝ 1 ψ := hφ.add (contDiff_id.pow 2)
  have hdψ0 : deriv ψ 0 = deriv φ 0 := by
    have hd : HasDerivAt ψ (deriv φ 0 + (2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1) 0 :=
      ((hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt).add
        ((hasDerivAt_id (0 : ℝ)).pow 2)
    simpa using hd.deriv
  rw [← hdψ0]; by_contra! hpos
  set c := min (lam * V 0 + H₁ 0 (deriv ψ 0)) (lam * V 0 + H₂ 0 (deriv ψ 0))
  have hc₁ : c / 2 < lam * V 0 + H₁ 0 (deriv ψ 0) := by
    linarith [min_le_left (lam * V 0 + H₁ 0 (deriv ψ 0)) (lam * V 0 + H₂ 0 (deriv ψ 0))]
  have hc₂ : c / 2 < lam * V 0 + H₂ 0 (deriv ψ 0) := by
    linarith [min_le_right (lam * V 0 + H₁ 0 (deriv ψ 0)) (lam * V 0 + H₂ 0 (deriv ψ 0))]
  have hF₁_c : Continuous (fun y ↦ lam * V y + H₁ y (deriv ψ y)) := (continuous_const.mul
    hV_cont).add (hH₁.continuous_uncurry.comp (continuous_id.prodMk hψ.continuous_deriv_one))
  have hF₂_c : Continuous (fun y ↦ lam * V y + H₂ y (deriv ψ y)) := (continuous_const.mul
    hV_cont).add (hH₂.continuous_uncurry.comp (continuous_id.prodMk hψ.continuous_deriv_one))
  rcases Metric.eventually_nhds_iff.mp (hmax.and ((hF₁_c.continuousAt.eventually
    (Ioi_mem_nhds hc₁)).and (hF₂_c.continuousAt.eventually (Ioi_mem_nhds hc₂)))) with
    ⟨δ, hδ, hδ_ball⟩
  set r := min (δ / 2) 1; have hr_pos : 0 < r := by positivity
  have hr_le_one : r ≤ 1 := min_le_right _ _
  have hr_lt_δ : r < δ := by linarith [min_le_left (δ / 2) 1]
  have hball_r : ∀ y : ℝ, |y| ≤ r → V y - φ y ≤ V 0 - φ 0 ∧
      c / 2 < lam * V y + H₁ y (deriv ψ y) ∧ c / 2 < lam * V y + H₂ y (deriv ψ y) := fun y hy ↦
    hδ_ball (by simpa [Real.dist_eq] using lt_of_le_of_lt hy hr_lt_δ)
  set gap₁ := (V 0 - ψ 0) - (V r - ψ r); set gap₂ := (V 0 - ψ 0) - (V (-r) - ψ (-r))
  have hgap₁ : 0 < gap₁ := by
    have h := (hball_r r (by rw [abs_of_pos hr_pos])).1
    dsimp only [gap₁, ψ]; nlinarith [sq_pos_of_ne_zero (ne_of_gt hr_pos)]
  have hgap₂ : 0 < gap₂ := by
    have h := (hball_r (-r) (by rw [abs_neg, abs_of_pos hr_pos])).1
    dsimp only [gap₂, ψ]; nlinarith [sq_pos_of_ne_zero (ne_of_gt hr_pos)]
  have hev_Ioo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 (r / 2) :=
    eventually_of_mem (Ioo_mem_nhdsGT (by positivity : 0 < r / 2)) fun _ h ↦ h
  rcases (((hev_Ioo.and hV₁).and hV₂).and ((hunif (gap₁ / 3) (by positivity)).and
    ((hunif (gap₂ / 3) (by positivity)).and (hunif (c / (4 * lam)) (by positivity))))).exists with
    ⟨ε, ⟨⟨⟨hε_pos, hε_lt⟩, h1_exit⟩, h2_exit⟩, ⟨hug1₁, _⟩, ⟨_, hug2₂⟩, huc₁, huc₂⟩
  have hlam_lt : ∀ u v : ℝ, |u - v| < c / (4 * lam) → lam * v - c / 4 < lam * u := fun u v hd ↦ by
    have hv_lt : v - u < c / (4 * lam) := by linarith [(abs_lt.mp hd).1]
    have h1 := mul_lt_mul_of_pos_left hv_lt hlam
    rw [show lam * (c / (4 * lam)) = c / 4 by field_simp] at h1; linarith
  have h1 := exit_strict_max_at_left hε_pos hε_lt hψ h1_exit
    (fun z hz ↦ by
      have hz_r : |z| ≤ r := abs_le.mpr ⟨by linarith [hz.1], hz.2⟩
      have hld := hlam_lt (V₁ ε z) (V z) (huc₁ z ⟨hz.1, hz.2.trans hr_le_one⟩)
      linarith [(hball_r z hz_r).2.1])
    (by linarith [abs_lt.mp (hug1₁ 0 ⟨by linarith, by norm_num⟩),
      abs_lt.mp (hug1₁ r ⟨by linarith, hr_le_one⟩)])
  rcases isExitViscositySubsolIic_iff.mp h2_exit with ⟨hV₂_c, hV₂_int, hV₂_bd⟩
  have hV₂_ref : IsExitViscositySubsolIci lam (fun x p ↦ H₂ (-x) (-p)) (-ε) (V₁ ε ε)
      (fun x ↦ V₂ ε (-x)) := by
    have hr_int := hV₂_int.reflect
    rw [show (fun x : ℝ ↦ -x) ⁻¹' Iio ε = Ioi (-ε) by ext; simp] at hr_int
    refine isExitViscositySubsolIci_iff.mpr ⟨hV₂_c.comp continuous_neg.continuousOn
      (fun x (hx : -ε ≤ x) ↦ show -x ≤ ε by linarith), hr_int, fun θ hθ hmax_θ ↦ ?_⟩
    have hineq := hV₂_bd (fun y ↦ θ (-y)) (hθ.comp contDiff_neg) (by
      filter_upwards [nhdsWithin_le_nhds ((continuous_neg.tendsto ε).eventually
        (eventually_nhdsWithin_iff.mp hmax_θ)), self_mem_nhdsWithin] with y hy (hyε : y ≤ ε)
      simpa using hy (show -ε ≤ -y by linarith))
    rw [deriv_comp_neg_of_contDiff hθ ε] at hineq; simpa using hineq
  let ψ_neg : ℝ → ℝ := fun x ↦ ψ (-x); have hψ_neg_cd : ContDiff ℝ 1 ψ_neg := hψ.comp contDiff_neg
  have h2 := exit_strict_max_at_left hε_pos hε_lt hψ_neg_cd hV₂_ref
    (fun z hz ↦ by
      rw [show deriv ψ_neg z = -deriv ψ (-z) from deriv_comp_neg_of_contDiff hψ z, neg_neg]
      have hz_r : |-z| ≤ r := abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
      have hld := hlam_lt (V₂ ε (-z)) (V (-z)) (huc₂ (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩)
      linarith [(hball_r (-z) hz_r).2.2])
    (by
      change V₂ ε (-r) - ψ (-r) < V₂ ε (-0) - ψ (-0); rw [neg_zero]
      linarith [abs_lt.mp (hug2₂ 0 ⟨by norm_num, le_of_lt hε_pos⟩),
        abs_lt.mp (hug2₂ (-r) ⟨by linarith, by linarith⟩)])
  linarith [h1.1, h1.2, show V₂ ε (-ε) - ψ (-ε) < V₂ ε ε - ψ ε by simpa [ψ_neg] using h2.1,
    show V₂ ε ε ≤ V₁ ε ε by simpa using h2.2]

/-- **Twofold Junction Coupled Thermostatic Limit Theorem**: if `0 < lam`, `H₁` and `H₂` are
regular 1D Hamiltonians, `V` is continuous on `ℝ`, and `(V₁ ε, V₂ ε)` solve the coupled exit-time
HJB problems on `[-ε, ∞)` and `(-∞, ε]` eventually as `ε → 0⁺` while converging locally uniformly
on `(0, ∞)` and `(-∞, 0)` and uniformly near `0` to `V`, then `IsTwofoldJunctionSol lam H₁ H₂ V`. -/
theorem isTwofoldJunctionSol_of_coupled_limit {lam : ℝ} {H₁ H₂ V₁ V₂ : ℝ → ℝ → ℝ} {V : ℝ → ℝ}
    (hlam : 0 < lam) (hH₁ : IsRegularHamiltonian1D H₁) (hH₂ : IsRegularHamiltonian1D H₂)
    (hV_cont : Continuous V)
    (hV₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsExitViscositySolIci lam H₁ (-ε) (V₂ ε (-ε)) (V₁ ε))
    (hV₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsExitViscositySolIic lam H₂ ε (V₁ ε ε) (V₂ ε))
    (htend₁ : TendstoLocallyUniformlyOn V₁ V (𝓝[>] 0) (Set.Ioi 0))
    (htend₂ : TendstoLocallyUniformlyOn V₂ V (𝓝[>] 0) (Set.Iio 0))
    (hunif : ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ x ∈ Set.Icc (-ε) 1, |V₁ ε x - V x| < η) ∧
        (∀ x ∈ Set.Icc (-1) ε, |V₂ ε x - V x| < η)) : IsTwofoldJunctionSol lam H₁ H₂ V := by
  refine ⟨isTwofoldJunctionSubsol_of_coupled_limit hlam hH₁ hH₂ hV_cont
    (hV₁.mono fun _ h ↦ (isExitViscositySolIci_iff.mp h).1)
    (hV₂.mono fun _ h ↦ (isExitViscositySolIic_iff.mp h).1) htend₁ htend₂ hunif, ?_⟩
  rw [isTwofoldJunctionSupersol_iff_subsol_dual]
  refine isTwofoldJunctionSubsol_of_coupled_limit hlam hH₁.dual hH₂.dual hV_cont.neg
    (V₁ := fun ε x ↦ -V₁ ε x) (V₂ := fun ε x ↦ -V₂ ε x)
    (hV₁.mono fun ε h ↦ ?_) (hV₂.mono fun ε h ↦ ?_)
    (uniformContinuous_neg.comp_tendstoLocallyUniformlyOn htend₁)
    (uniformContinuous_neg.comp_tendstoLocallyUniformlyOn htend₂)
    fun η hη ↦ (hunif η hη).mono fun ε ⟨h1, h2⟩ ↦
      ⟨fun x hx ↦ by rw [show -V₁ ε x - -V x = -(V₁ ε x - V x) by ring, abs_neg]; exact h1 x hx,
       fun x hx ↦ by rw [show -V₂ ε x - -V x = -(V₂ ε x - V x) by ring, abs_neg]; exact h2 x hx⟩
  · rcases isExitViscositySupersolIci_iff.mp (isExitViscositySolIci_iff.mp h).2 with ⟨hc, hi, hb⟩
    refine isExitViscositySubsolIci_iff.mpr
      ⟨hc.neg, isViscositySupersolOn_iff_subsol_dual.mp hi, fun φ hφ hmax ↦ ?_⟩
    have hineq := hb (fun x ↦ -φ x) hφ.neg (by filter_upwards [hmax] with x hx; linarith)
    rw [show deriv (fun x ↦ -φ x) (-ε) = -deriv φ (-ε) from deriv.neg] at hineq
    rcases le_max_iff.mp hineq with h' | h'
    · exact min_le_of_left_le (by linarith)
    · exact min_le_of_right_le (by linarith)
  · rcases isExitViscositySupersolIic_iff.mp (isExitViscositySolIic_iff.mp h).2 with ⟨hc, hi, hb⟩
    refine isExitViscositySubsolIic_iff.mpr
      ⟨hc.neg, isViscositySupersolOn_iff_subsol_dual.mp hi, fun φ hφ hmax ↦ ?_⟩
    have hineq := hb (fun x ↦ -φ x) hφ.neg (by filter_upwards [hmax] with x hx; linarith)
    rw [show deriv (fun x ↦ -φ x) ε = -deriv φ ε from deriv.neg] at hineq
    rcases le_max_iff.mp hineq with h' | h'
    · exact min_le_of_left_le (by linarith)
    · exact min_le_of_right_le (by linarith)

/-! ### Section 3: Three-Branch Star Network `ThreeStar` (`TR`) -/

/-- The three-branch star network `TR = R₁ ∪ R₂ ∪ R₃`, realized as the subspace of `Fin 3 → ℝ`
consisting of triples with nonnegative coordinates of which at most one is strictly positive. -/
@[expose]
def ThreeStar : Type := {v : Fin 3 → ℝ // (∀ i, 0 ≤ v i) ∧ ∀ i j, i ≠ j → v i = 0 ∨ v j = 0}
theorem threeStar_def :
    ThreeStar = {v : Fin 3 → ℝ // (∀ i, 0 ≤ v i) ∧ ∀ i j, i ≠ j → v i = 0 ∨ v j = 0} := by rfl

/-- Metric space structure on `ThreeStar` induced from `Fin 3 → ℝ`. -/
instance instMetricSpaceThreeStar : MetricSpace ThreeStar :=
  inferInstanceAs (MetricSpace {v : Fin 3 → ℝ // (∀ i, 0 ≤ v i) ∧ ∀ i j, i ≠ j → v i = 0 ∨ v j = 0})

/-- Extensionality for `ThreeStar` via its `Fin 3 → ℝ` coordinates. -/
@[ext]
theorem ThreeStar.ext {p q : ThreeStar} (h : ∀ i, p.1 i = q.1 i) : p = q := Subtype.ext (funext h)

/-- The central junction point `(0, 0, 0)` of `ThreeStar`. -/
def junctionPt : ThreeStar := ⟨0, fun _ ↦ le_rfl, fun _ _ _ ↦ Or.inl rfl⟩
theorem junctionPt_def : junctionPt = ⟨0, fun _ ↦ le_rfl, fun _ _ _ ↦ Or.inl rfl⟩ := by
  rw [junctionPt]
@[simp, grind =]
theorem junctionPt_val (i : Fin 3) : junctionPt.1 i = 0 := by rw [junctionPt_def]; rfl

/-- Point on branch `i : Fin 3` at coordinate `max x 0` (`junctionPt` when `x ≤ 0`). -/
def branchPt (i : Fin 3) (x : ℝ) : ThreeStar :=
  ⟨Pi.single (M := fun _ : Fin 3 ↦ ℝ) i (max x 0), fun j ↦ by
      by_cases hj : j = i; · subst hj; rw [Pi.single_eq_same]; exact le_max_right x 0
      · rw [Pi.single_eq_of_ne hj],
    fun j k hjk ↦ by
      by_cases hj : j = i; · subst hj; exact Or.inr (by rw [Pi.single_eq_of_ne (Ne.symm hjk)])
      · exact Or.inl (by rw [Pi.single_eq_of_ne hj])⟩
theorem branchPt_def (i : Fin 3) (x : ℝ) :
    (branchPt i x).1 = Pi.single (M := fun _ : Fin 3 ↦ ℝ) i (max x 0) := by rw [branchPt]
@[simp, grind =]
theorem branchPt_val_same (i : Fin 3) (x : ℝ) : (branchPt i x).1 i = max x 0 := by
  rw [branchPt_def, Pi.single_eq_same]
/-- Coordinate of `branchPt i x` on any distinct branch `j ≠ i` vanishes. -/
theorem branchPt_val_of_ne {i j : Fin 3} (h : j ≠ i) (x : ℝ) : (branchPt i x).1 j = 0 := by
  rw [branchPt_def, Pi.single_eq_of_ne h]
@[simp, grind =]
theorem branchPt_zero (i : Fin 3) : branchPt i 0 = junctionPt := by
  ext j; by_cases hj : j = i; · subst hj; simp
  · simp [branchPt_val_of_ne hj]
/-- Nonpositive coordinates on any branch collapse to `junctionPt`. -/
theorem branchPt_of_nonpos {i : Fin 3} {x : ℝ} (hx : x ≤ 0) : branchPt i x = junctionPt := by
  ext j; by_cases hj : j = i; · subst hj; simp [max_eq_right hx]
  · simp [branchPt_val_of_ne hj]

/-- Radial distance coordinate `p.1 0 + p.1 1 + p.1 2` from the junction on `ThreeStar`. -/
def coord (p : ThreeStar) : ℝ := p.1 0 + p.1 1 + p.1 2
theorem coord_def (p : ThreeStar) : coord p = p.1 0 + p.1 1 + p.1 2 := by rw [coord]
@[simp, grind =]
theorem coord_junctionPt : coord junctionPt = 0 := by simp [coord_def]
@[simp, grind =]
theorem coord_branchPt_of_nonneg {i : Fin 3} {x : ℝ} (hx : 0 ≤ x) : coord (branchPt i x) = x := by
  rw [coord_def]; fin_cases i <;> simp [branchPt_def, max_eq_left hx]
@[simp]
theorem coord_nonneg (p : ThreeStar) : 0 ≤ coord p := by
  rw [coord_def]; linarith [p.2.1 0, p.2.1 1, p.2.1 2]
/-- A point of `ThreeStar` equals `junctionPt` if and only if its radial coordinate vanishes. -/
theorem eq_junctionPt_iff_coord_eq_zero {p : ThreeStar} : p = junctionPt ↔ coord p = 0 := by
  refine ⟨fun h ↦ h ▸ coord_junctionPt, fun h ↦ ?_⟩
  rw [coord_def] at h; have h0 := p.2.1 0; have h1 := p.2.1 1; have h2 := p.2.1 2
  ext i; fin_cases i <;> simp <;> linarith

private def branchSet (i : Fin 3) : Set ThreeStar := {p | ∀ j, j ≠ i → p.1 j = 0}

private lemma isClosed_branchSet (i : Fin 3) : IsClosed (branchSet i) := by
  have : branchSet i = ⋂ (j : Fin 3) (_ : j ≠ i), {p : ThreeStar | p.1 j = 0} := by
    ext p; simp [branchSet]
  rw [this]; refine isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
  have hval : Continuous fun p : ThreeStar ↦ p.1 j :=
    (continuous_apply j).comp continuous_subtype_val
  exact isClosed_eq hval continuous_const

private lemma branchPt_coord_of_mem_branchSet {p : ThreeStar} {i : Fin 3}
    (hp : p ∈ branchSet i) : branchPt i (coord p) = p := by
  have hcp : coord p = p.1 i := by
    rw [coord_def]; fin_cases i
    · simp [hp 1 (by decide), hp 2 (by decide)]
    · simp [hp 0 (by decide), hp 2 (by decide)]
    · simp [hp 0 (by decide), hp 1 (by decide)]
  ext j; rw [hcp]; by_cases hj : j = i; · subst hj; simp [p.2.1 j]
  · rw [branchPt_val_of_ne hj, hp j hj]

private lemma mem_branchSet_cases (p : ThreeStar) :
    p ∈ branchSet 0 ∨ p ∈ branchSet 1 ∨ p ∈ branchSet 2 := by
  by_cases h0 : 0 < p.1 0
  · exact Or.inl fun j hj ↦ (p.2.2 0 j hj.symm).resolve_left (ne_of_gt h0)
  · have hp0 : p.1 0 = 0 := le_antisymm (not_lt.mp h0) (p.2.1 0)
    by_cases h1 : 0 < p.1 1
    · exact Or.inr (Or.inl fun j hj ↦ (p.2.2 1 j hj.symm).resolve_left (ne_of_gt h1))
    · have hp1 : p.1 1 = 0 := le_antisymm (not_lt.mp h1) (p.2.1 1)
      exact Or.inr (Or.inr fun j hj ↦ by fin_cases j <;> simp_all)

/-- Every point `p : ThreeStar` lies on at least one branch `i` at radial coordinate `coord p`. -/
theorem exists_branchPt_eq (p : ThreeStar) : ∃ i : Fin 3, branchPt i (coord p) = p := by
  rcases mem_branchSet_cases p with h | h | h
  · exact ⟨0, branchPt_coord_of_mem_branchSet h⟩
  · exact ⟨1, branchPt_coord_of_mem_branchSet h⟩
  · exact ⟨2, branchPt_coord_of_mem_branchSet h⟩

/-- Strictly away from `junctionPt`, both the branch index `i` and coordinate `x > 0` are unique. -/
theorem branchPt_injective_of_pos {i j : Fin 3} {x y : ℝ} (hx : 0 < x)
    (h : branchPt i x = branchPt j y) : i = j ∧ x = y := by
  have hval : (branchPt i x).1 i = (branchPt j y).1 i := congrArg (fun p ↦ p.1 i) h
  rw [branchPt_val_same, max_eq_left (le_of_lt hx)] at hval
  have hij : i = j := by by_contra hne; rw [branchPt_val_of_ne hne] at hval; linarith
  subst hij; rw [branchPt_val_same] at hval
  have hy : 0 < y := by by_contra hny; rw [max_eq_right (not_lt.mp hny)] at hval; linarith
  rw [max_eq_left (le_of_lt hy)] at hval; exact ⟨rfl, hval⟩

/-- Continuity of the branch parametrization `branchPt i : ℝ → ThreeStar`. -/
theorem continuous_branchPt (i : Fin 3) : Continuous (branchPt i) := by
  unfold branchPt; refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
  by_cases hj : j = i
  · subst hj; simpa [Pi.single_eq_same] using continuous_id.max continuous_const
  · simpa [Pi.single_eq_of_ne hj] using continuous_const

/-- Continuity of the radial coordinate `coord : ThreeStar → ℝ`. -/
theorem continuous_coord : Continuous coord := by
  rw [funext coord_def]
  exact (((continuous_apply 0).comp continuous_subtype_val).add
    ((continuous_apply 1).comp continuous_subtype_val)).add
    ((continuous_apply 2).comp continuous_subtype_val)

private lemma eventually_eq_branchPt_nhds {i : Fin 3} {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∀ᶠ p in 𝓝 (branchPt i x₀), p = branchPt i (coord p) ∧ 0 < coord p := by
  have hopen : IsOpen {p : ThreeStar | 0 < p.1 i} :=
    isOpen_Ioi.preimage ((continuous_apply i).comp continuous_subtype_val)
  filter_upwards [hopen.mem_nhds (show 0 < (branchPt i x₀).1 i by
    simp [max_eq_left (le_of_lt hx₀), hx₀])] with p (hp : 0 < p.1 i)
  have hmem : p ∈ branchSet i := fun j hji ↦ (p.2.2 i j hji.symm).resolve_left (ne_of_gt hp)
  refine ⟨(branchPt_coord_of_mem_branchSet hmem).symm, ?_⟩
  rw [coord_def]; fin_cases i <;> simp at hp <;> linarith [p.2.1 0, p.2.1 1, p.2.1 2]

/-- Gluing constructor assembling three branch functions `g : Fin 3 → ℝ → ℝ` on `ThreeStar`. -/
def mkThreeStarFun (g : Fin 3 → ℝ → ℝ) (p : ThreeStar) : ℝ :=
  if 0 < p.1 0 then g 0 (p.1 0) else if 0 < p.1 1 then g 1 (p.1 1) else g 2 (p.1 2)
theorem mkThreeStarFun_def (g : Fin 3 → ℝ → ℝ) (p : ThreeStar) : mkThreeStarFun g p =
    if 0 < p.1 0 then g 0 (p.1 0) else if 0 < p.1 1 then g 1 (p.1 1) else g 2 (p.1 2) := by
  rw [mkThreeStarFun]
@[simp, grind =]
theorem mkThreeStarFun_junctionPt (g : Fin 3 → ℝ → ℝ) : mkThreeStarFun g junctionPt = g 2 0 := by
  simp [mkThreeStarFun_def]
/-- When `g 0 0 = g 1 0` and `g 1 0 = g 2 0`, `mkThreeStarFun g` agrees with `g i` on `[0, ∞)`. -/
theorem mkThreeStarFun_branchPt_of_nonneg {g : Fin 3 → ℝ → ℝ} (hg01 : g 0 0 = g 1 0)
    (hg12 : g 1 0 = g 2 0) (i : Fin 3) {x : ℝ} (hx : 0 ≤ x) :
    mkThreeStarFun g (branchPt i x) = g i x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · rw [branchPt_zero, mkThreeStarFun_junctionPt]; fin_cases i
    · exact (hg01.trans hg12).symm
    · exact hg12.symm
    · rfl
  · rw [mkThreeStarFun_def]; fin_cases i <;> simp [branchPt_def, hpos, max_eq_left (le_of_lt hpos)]

/-- Continuity on `ThreeStar` is equivalent to continuity on `[0, ∞)` along every branch. -/
theorem continuous_threeStar_iff {u : ThreeStar → ℝ} :
    Continuous u ↔ ∀ i : Fin 3, ContinuousOn (fun x ↦ u (branchPt i x)) (Set.Ici 0) := by
  refine ⟨fun hu i ↦ (hu.comp (continuous_branchPt i)).continuousOn, fun hbr ↦ ?_⟩
  have hbr_c : ∀ i, ContinuousOn u (branchSet i) := fun i ↦
    ((hbr i).comp continuous_coord.continuousOn fun p _ ↦ coord_nonneg p).congr fun p hp ↦
      congrArg u (branchPt_coord_of_mem_branchSet hp).symm
  have huniv : branchSet 0 ∪ (branchSet 1 ∪ branchSet 2) = Set.univ :=
    Set.eq_univ_of_forall mem_branchSet_cases
  rw [← continuousOn_univ, ← huniv]
  exact (hbr_c 0).union_of_isClosed ((hbr_c 1).union_of_isClosed (hbr_c 2)
    (isClosed_branchSet 1) (isClosed_branchSet 2)) (isClosed_branchSet 0)
    ((isClosed_branchSet 1).union (isClosed_branchSet 2))

/-- Continuity of `mkThreeStarFun g` from continuity on `[0, ∞)` and matching values at `0`. -/
theorem continuous_mkThreeStarFun {g : Fin 3 → ℝ → ℝ} (hg01 : g 0 0 = g 1 0)
    (hg12 : g 1 0 = g 2 0) (hcont : ∀ i, ContinuousOn (g i) (Set.Ici 0)) :
    Continuous (mkThreeStarFun g) :=
  continuous_threeStar_iff.mpr fun i ↦
    (hcont i).congr fun _ hx ↦ mkThreeStarFun_branchPt_of_nonneg hg01 hg12 i hx

/-- Uniform boundedness of `u : ThreeStar → ℝ`. -/
def IsBoundedThreeStar (u : ThreeStar → ℝ) : Prop := ∃ B ≥ 0, ∀ p : ThreeStar, |u p| ≤ B
theorem isBoundedThreeStar_def (u : ThreeStar → ℝ) :
    IsBoundedThreeStar u = (∃ B ≥ 0, ∀ p : ThreeStar, |u p| ≤ B) := by rw [IsBoundedThreeStar]
@[grind =] theorem isBoundedThreeStar_iff {u : ThreeStar → ℝ} :
    IsBoundedThreeStar u ↔ ∃ B ≥ 0, ∀ p : ThreeStar, |u p| ≤ B := by rw [isBoundedThreeStar_def]
/-- Uniform boundedness on `ThreeStar` is equivalent to boundedness on `[0, ∞)` on each branch. -/
theorem isBoundedThreeStar_iff_forall_branch {u : ThreeStar → ℝ} :
    IsBoundedThreeStar u ↔ ∀ i : Fin 3, IsBoundedOn (Set.Ici 0) (fun x ↦ u (branchPt i x)) := by
  rw [isBoundedThreeStar_iff]
  refine ⟨fun ⟨B, hB, hu⟩ i ↦ isBoundedOn_iff.mpr ⟨B, hB, fun x _ ↦ hu (branchPt i x)⟩, fun h ↦ ?_⟩
  choose B hB_nn hB_le using fun i ↦ isBoundedOn_iff.mp (h i)
  refine ⟨max (B 0) (max (B 1) (B 2)), le_trans (hB_nn 0) (le_max_left _ _), fun p ↦ ?_⟩
  rcases exists_branchPt_eq p with ⟨i, hi⟩; rw [← hi]
  refine (hB_le i (coord p) (coord_nonneg p)).trans ?_
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- The union `R_i ∪ R_j` of branches `i` and `j` inside `ThreeStar`. -/
def twoBranchSet (i j : Fin 3) : Set ThreeStar := {p | ∀ k, k ≠ i → k ≠ j → p.1 k = 0}
theorem twoBranchSet_def (i j : Fin 3) :
    twoBranchSet i j = {p | ∀ k, k ≠ i → k ≠ j → p.1 k = 0} := by rw [twoBranchSet]
@[grind =] theorem mem_twoBranchSet_iff {i j : Fin 3} {p : ThreeStar} :
    p ∈ twoBranchSet i j ↔ ∀ k, k ≠ i → k ≠ j → p.1 k = 0 := by rw [twoBranchSet_def]; rfl
@[simp] theorem junctionPt_mem_twoBranchSet (i j : Fin 3) : junctionPt ∈ twoBranchSet i j := by
  rw [mem_twoBranchSet_iff]; intro _ _ _; exact junctionPt_val _
@[simp] theorem branchPt_mem_twoBranchSet_left (i j : Fin 3) (x : ℝ) :
    branchPt i x ∈ twoBranchSet i j := by
  rw [mem_twoBranchSet_iff]; exact fun _ hki _ ↦ branchPt_val_of_ne hki x
@[simp] theorem branchPt_mem_twoBranchSet_right (i j : Fin 3) (x : ℝ) :
    branchPt j x ∈ twoBranchSet i j := by
  rw [mem_twoBranchSet_iff]; exact fun _ _ hkj ↦ branchPt_val_of_ne hkj x

private lemma isLocalMaxOn_branchSet_iff {f : ThreeStar → ℝ} (i : Fin 3) :
    IsLocalMaxOn f (branchSet i) junctionPt ↔
      IsLocalMaxOn (fun x ↦ f (branchPt i x)) (Set.Ici 0) 0 := by
  refine ⟨fun hf ↦ ?_, fun hi ↦ ?_⟩
  · have ht : Tendsto (branchPt i) (𝓝 0) (𝓝 junctionPt) := by
      simpa using (continuous_branchPt i).tendsto 0
    filter_upwards [nhdsWithin_le_nhds (ht.eventually (eventually_nhdsWithin_iff.mp hf))]
      with x hx using by simpa using hx fun _ hj ↦ branchPt_val_of_ne hj x
  · have ht : Tendsto coord (𝓝 junctionPt) (𝓝[Set.Ici 0] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using continuous_coord.tendsto junctionPt,
        Eventually.of_forall coord_nonneg⟩
    filter_upwards [nhdsWithin_le_nhds (ht.eventually hi), self_mem_nhdsWithin] with p hp hpm
    have hp' : f (branchPt i (coord p)) ≤ f (branchPt i 0) := hp
    rwa [branchPt_coord_of_mem_branchSet hpm, branchPt_zero] at hp'

private lemma mem_union_branchSet {i j k : Fin 3} {p : ThreeStar}
    (hp : ∀ m, m ≠ i → m ≠ j → p.1 m = 0) (hk : p ∈ branchSet k) :
    p ∈ branchSet i ∪ branchSet j := by
  by_cases hki : k = i; · exact Or.inl (hki ▸ hk)
  by_cases hkj : k = j; · exact Or.inr (hkj ▸ hk)
  exact Or.inl fun m _ ↦ if hmk : m = k then hmk ▸ hp k hki hkj else hk m hmk

/-- Local maximum on `twoBranchSet i j` at `junctionPt` via `[0, ∞)` branch restrictions. -/
theorem isLocalMaxOn_twoBranchSet_junctionPt_iff {f : ThreeStar → ℝ} {i j : Fin 3} :
    IsLocalMaxOn f (twoBranchSet i j) junctionPt ↔
      IsLocalMaxOn (fun x ↦ f (branchPt i x)) (Set.Ici 0) 0 ∧
        IsLocalMaxOn (fun x ↦ f (branchPt j x)) (Set.Ici 0) 0 := by
  have heq : twoBranchSet i j = branchSet i ∪ branchSet j := by
    ext p; simp only [mem_twoBranchSet_iff]
    exact ⟨fun hp ↦ (mem_branchSet_cases p).elim (mem_union_branchSet hp)
      fun h ↦ h.elim (mem_union_branchSet hp) (mem_union_branchSet hp),
      fun hp k hki hkj ↦ hp.elim (fun h ↦ h k hki) (fun h ↦ h k hkj)⟩
  rw [heq, show (IsLocalMaxOn f (branchSet i ∪ branchSet j) junctionPt ↔
    IsLocalMaxOn f (branchSet i) junctionPt ∧ IsLocalMaxOn f (branchSet j) junctionPt) by
    simp only [IsLocalMaxOn, IsMaxFilter, nhdsWithin_union, Filter.eventually_sup],
    isLocalMaxOn_branchSet_iff, isLocalMaxOn_branchSet_iff]

/-- Local minimum on `twoBranchSet i j` at `junctionPt` via `[0, ∞)` branch restrictions. -/
theorem isLocalMinOn_twoBranchSet_junctionPt_iff {f : ThreeStar → ℝ} {i j : Fin 3} :
    IsLocalMinOn f (twoBranchSet i j) junctionPt ↔
      IsLocalMinOn (fun x ↦ f (branchPt i x)) (Set.Ici 0) 0 ∧
        IsLocalMinOn (fun x ↦ f (branchPt j x)) (Set.Ici 0) 0 := by
  have h := isLocalMaxOn_twoBranchSet_junctionPt_iff (f := fun p ↦ -f p) (i := i) (j := j)
  exact ⟨fun hf ↦ ⟨by simpa using (h.mp hf.neg).1.neg, by simpa using (h.mp hf.neg).2.neg⟩,
    fun ⟨hi, hj⟩ ↦ by simpa using (h.mpr ⟨hi.neg, hj.neg⟩).neg⟩

/-- Local maximum on `ThreeStar` at `junctionPt` via `[0, ∞)` restrictions on all three branches. -/
theorem isLocalMax_junctionPt_iff {f : ThreeStar → ℝ} :
    IsLocalMax f junctionPt ↔
      ∀ i : Fin 3, IsLocalMaxOn (fun x ↦ f (branchPt i x)) (Set.Ici 0) 0 := by
  have huniv : twoBranchSet 0 1 ∪ twoBranchSet 1 2 = Set.univ := by
    ext p; simp only [Set.mem_union, mem_twoBranchSet_iff, Set.mem_univ, iff_true]
    rcases p.2.2 0 2 (by decide) with h0 | h2
    · exact Or.inr fun k hk1 hk2 ↦ by fin_cases k <;> simp_all
    · exact Or.inl fun k hk0 hk1 ↦ by fin_cases k <;> simp_all
  rw [← isLocalMaxOn_univ_iff, ← huniv, show (IsLocalMaxOn f (twoBranchSet 0 1 ∪ twoBranchSet 1 2)
    junctionPt ↔ IsLocalMaxOn f (twoBranchSet 0 1) junctionPt ∧
    IsLocalMaxOn f (twoBranchSet 1 2) junctionPt) by
    simp only [IsLocalMaxOn, IsMaxFilter, nhdsWithin_union, Filter.eventually_sup],
    isLocalMaxOn_twoBranchSet_junctionPt_iff, isLocalMaxOn_twoBranchSet_junctionPt_iff]
  exact ⟨fun ⟨⟨h0, h1⟩, _, h2⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨⟨h 0, h 1⟩, h 1, h 2⟩⟩

/-- Local minimum on `ThreeStar` at `junctionPt` via `[0, ∞)` restrictions on all three branches. -/
theorem isLocalMin_junctionPt_iff {f : ThreeStar → ℝ} :
    IsLocalMin f junctionPt ↔
      ∀ i : Fin 3, IsLocalMinOn (fun x ↦ f (branchPt i x)) (Set.Ici 0) 0 := by
  have h := isLocalMax_junctionPt_iff (f := fun p ↦ -f p)
  exact ⟨fun hf i ↦ by simpa using (h.mp hf.neg i).neg,
    fun hbr ↦ by simpa using (h.mpr fun i ↦ (hbr i).neg).neg⟩

/-! ### Section 4: Threefold Test Functions, Junction HJB Definitions, and Pairwise Bridges -/

/-- Right derivative of `φ : ThreeStar → ℝ` along branch `i` at coordinate `x`. -/
def branchRightDeriv (φ : ThreeStar → ℝ) (i : Fin 3) (x : ℝ) : ℝ :=
  derivWithin (fun y ↦ φ (branchPt i y)) (Set.Ici 0) x
theorem branchRightDeriv_def (φ : ThreeStar → ℝ) (i : Fin 3) (x : ℝ) :
    branchRightDeriv φ i x = derivWithin (fun y ↦ φ (branchPt i y)) (Set.Ici 0) x := by
  rw [branchRightDeriv]
@[simp] theorem branchRightDeriv_neg (φ : ThreeStar → ℝ) (i : Fin 3) (x : ℝ) :
    branchRightDeriv (fun p ↦ -φ p) i x = -branchRightDeriv φ i x := by
  rw [branchRightDeriv_def, branchRightDeriv_def, derivWithin.fun_neg]

/-- Admissible test function on `ThreeStar`: continuous on `ThreeStar` and `C^1` on `[0, ∞)` along
each branch. -/
def IsThreefoldTestFun (φ : ThreeStar → ℝ) : Prop :=
  Continuous φ ∧ ∀ i : Fin 3, ∃ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ ∧
    Set.EqOn (fun x ↦ φ (branchPt i x)) ψ (Set.Ici 0)
theorem isThreefoldTestFun_def (φ : ThreeStar → ℝ) :
    IsThreefoldTestFun φ = (Continuous φ ∧ ∀ i : Fin 3, ∃ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ ∧
      Set.EqOn (fun x ↦ φ (branchPt i x)) ψ (Set.Ici 0)) := by rw [IsThreefoldTestFun]
@[grind =] theorem isThreefoldTestFun_iff {φ : ThreeStar → ℝ} :
    IsThreefoldTestFun φ ↔ Continuous φ ∧ ∀ i : Fin 3, ∃ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ ∧
      Set.EqOn (fun x ↦ φ (branchPt i x)) ψ (Set.Ici 0) := by rw [isThreefoldTestFun_def]

/-- When `x ↦ φ (branchPt i x)` agrees with `ψ ∈ C^1(ℝ)` on `[0, ∞)`, `branchRightDeriv` equals
`deriv ψ`. -/
theorem branchRightDeriv_eq_deriv {φ : ThreeStar → ℝ} {i : Fin 3} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (heq : Set.EqOn (fun x ↦ φ (branchPt i x)) ψ (Set.Ici 0)) :
    ∀ x ∈ Set.Ici 0, branchRightDeriv φ i x = deriv ψ x := fun x hx ↦ by
  rw [branchRightDeriv_def]
  exact (((hψ.differentiable one_ne_zero).differentiableAt.hasDerivAt.hasDerivWithinAt).congr
    heq (heq hx)).derivWithin (uniqueDiffOn_Ici 0 x hx)

/-- Gluing three `C^1(ℝ)` branch functions agreeing at `0` produces an `IsThreefoldTestFun`. -/
theorem isThreefoldTestFun_mkThreeStarFun {g : Fin 3 → ℝ → ℝ}
    (hg01 : g 0 0 = g 1 0) (hg12 : g 1 0 = g 2 0) (hg_cd : ∀ i, ContDiff ℝ 1 (g i)) :
    IsThreefoldTestFun (mkThreeStarFun g) :=
  isThreefoldTestFun_iff.mpr
    ⟨continuous_mkThreeStarFun hg01 hg12 fun i ↦ (hg_cd i).continuous.continuousOn,
      fun i ↦ ⟨g i, hg_cd i, fun _ hx ↦ mkThreeStarFun_branchPt_of_nonneg hg01 hg12 i hx⟩⟩

private lemma isThreefoldTestFun_neg {φ : ThreeStar → ℝ} (hφ : IsThreefoldTestFun φ) :
    IsThreefoldTestFun (fun p ↦ -φ p) := by
  rcases isThreefoldTestFun_iff.mp hφ with ⟨hφc, hbr⟩
  exact isThreefoldTestFun_iff.mpr ⟨hφc.neg, fun i ↦ by
    rcases hbr i with ⟨ψ, hψ, heq⟩
    exact ⟨fun x ↦ -ψ x, hψ.neg, fun x hx ↦ by have h : φ (branchPt i x) = ψ x := heq hx; simp [h]⟩⟩

/-- Kirchhoff-compatible threefold test function with zero sum of branch right derivatives. -/
def IsKirchhoffTestFun (φ : ThreeStar → ℝ) : Prop :=
  IsThreefoldTestFun φ ∧ branchRightDeriv φ 0 0 + branchRightDeriv φ 1 0 +
    branchRightDeriv φ 2 0 = 0
theorem isKirchhoffTestFun_def (φ : ThreeStar → ℝ) :
    IsKirchhoffTestFun φ = (IsThreefoldTestFun φ ∧
      branchRightDeriv φ 0 0 + branchRightDeriv φ 1 0 + branchRightDeriv φ 2 0 = 0) := by
  rw [IsKirchhoffTestFun]
@[grind =] theorem isKirchhoffTestFun_iff {φ : ThreeStar → ℝ} :
    IsKirchhoffTestFun φ ↔ IsThreefoldTestFun φ ∧
      branchRightDeriv φ 0 0 + branchRightDeriv φ 1 0 + branchRightDeriv φ 2 0 = 0 := by
  rw [isKirchhoffTestFun_def]

section JunctionDefs
variable (lam : ℝ) (H : Fin 3 → ℝ → ℝ → ℝ)

/-- Viscosity subsolution of the threefold junction HJB problem against `IsThreefoldTestFun`. -/
def IsThreefoldJunctionSubsol (u : ThreeStar → ℝ) : Prop :=
  Continuous u ∧ (∀ i, IsViscositySubsolOn lam (H i) (Set.Ioi 0) (fun x ↦ u (branchPt i x))) ∧
    ∀ φ, IsThreefoldTestFun φ → IsLocalMax (fun p ↦ u p - φ p) junctionPt →
      min (lam * u junctionPt + H 0 0 (branchRightDeriv φ 0 0)) (min
        (lam * u junctionPt + H 1 0 (branchRightDeriv φ 1 0))
        (lam * u junctionPt + H 2 0 (branchRightDeriv φ 2 0))) ≤ 0
theorem isThreefoldJunctionSubsol_def (u : ThreeStar → ℝ) : IsThreefoldJunctionSubsol lam H u =
    (Continuous u ∧ (∀ i, IsViscositySubsolOn lam (H i) (Set.Ioi 0) (fun x ↦ u (branchPt i x))) ∧
      ∀ φ, IsThreefoldTestFun φ → IsLocalMax (fun p ↦ u p - φ p) junctionPt →
        min (lam * u junctionPt + H 0 0 (branchRightDeriv φ 0 0)) (min
          (lam * u junctionPt + H 1 0 (branchRightDeriv φ 1 0))
          (lam * u junctionPt + H 2 0 (branchRightDeriv φ 2 0))) ≤ 0) := by
  rw [IsThreefoldJunctionSubsol]
/-- Viscosity supersolution of the threefold junction HJB problem against `IsThreefoldTestFun`. -/
def IsThreefoldJunctionSupersol (v : ThreeStar → ℝ) : Prop :=
  Continuous v ∧ (∀ i, IsViscositySupersolOn lam (H i) (Set.Ioi 0) (fun x ↦ v (branchPt i x))) ∧
    ∀ φ, IsThreefoldTestFun φ → IsLocalMin (fun p ↦ v p - φ p) junctionPt →
      0 ≤ max (lam * v junctionPt + H 0 0 (branchRightDeriv φ 0 0)) (max
        (lam * v junctionPt + H 1 0 (branchRightDeriv φ 1 0))
        (lam * v junctionPt + H 2 0 (branchRightDeriv φ 2 0)))
theorem isThreefoldJunctionSupersol_def (v : ThreeStar → ℝ) : IsThreefoldJunctionSupersol lam H v =
    (Continuous v ∧ (∀ i, IsViscositySupersolOn lam (H i) (Set.Ioi 0) (fun x ↦ v (branchPt i x))) ∧
      ∀ φ, IsThreefoldTestFun φ → IsLocalMin (fun p ↦ v p - φ p) junctionPt →
        0 ≤ max (lam * v junctionPt + H 0 0 (branchRightDeriv φ 0 0)) (max
          (lam * v junctionPt + H 1 0 (branchRightDeriv φ 1 0))
          (lam * v junctionPt + H 2 0 (branchRightDeriv φ 2 0)))) := by
  rw [IsThreefoldJunctionSupersol]
/-- Viscosity solution of the threefold junction HJB problem on `ThreeStar`. -/
def IsThreefoldJunctionSol (u : ThreeStar → ℝ) : Prop :=
  IsThreefoldJunctionSubsol lam H u ∧ IsThreefoldJunctionSupersol lam H u
theorem isThreefoldJunctionSol_def (u : ThreeStar → ℝ) : IsThreefoldJunctionSol lam H u =
    (IsThreefoldJunctionSubsol lam H u ∧ IsThreefoldJunctionSupersol lam H u) := by
  rw [IsThreefoldJunctionSol]
/-- Kirchhoff-compatible viscosity subsolution of the threefold junction HJB problem. -/
def IsKirchhoffJunctionSubsol (u : ThreeStar → ℝ) : Prop :=
  Continuous u ∧ (∀ i, IsViscositySubsolOn lam (H i) (Set.Ioi 0) (fun x ↦ u (branchPt i x))) ∧
    ∀ φ, IsKirchhoffTestFun φ → IsLocalMax (fun p ↦ u p - φ p) junctionPt →
      min (lam * u junctionPt + H 0 0 (branchRightDeriv φ 0 0)) (min
        (lam * u junctionPt + H 1 0 (branchRightDeriv φ 1 0))
        (lam * u junctionPt + H 2 0 (branchRightDeriv φ 2 0))) ≤ 0
theorem isKirchhoffJunctionSubsol_def (u : ThreeStar → ℝ) : IsKirchhoffJunctionSubsol lam H u =
    (Continuous u ∧ (∀ i, IsViscositySubsolOn lam (H i) (Set.Ioi 0) (fun x ↦ u (branchPt i x))) ∧
      ∀ φ, IsKirchhoffTestFun φ → IsLocalMax (fun p ↦ u p - φ p) junctionPt →
        min (lam * u junctionPt + H 0 0 (branchRightDeriv φ 0 0)) (min
          (lam * u junctionPt + H 1 0 (branchRightDeriv φ 1 0))
          (lam * u junctionPt + H 2 0 (branchRightDeriv φ 2 0))) ≤ 0) := by
  rw [IsKirchhoffJunctionSubsol]
/-- Kirchhoff-compatible viscosity supersolution of the threefold junction HJB problem. -/
def IsKirchhoffJunctionSupersol (v : ThreeStar → ℝ) : Prop :=
  Continuous v ∧ (∀ i, IsViscositySupersolOn lam (H i) (Set.Ioi 0) (fun x ↦ v (branchPt i x))) ∧
    ∀ φ, IsKirchhoffTestFun φ → IsLocalMin (fun p ↦ v p - φ p) junctionPt →
      0 ≤ max (lam * v junctionPt + H 0 0 (branchRightDeriv φ 0 0)) (max
        (lam * v junctionPt + H 1 0 (branchRightDeriv φ 1 0))
        (lam * v junctionPt + H 2 0 (branchRightDeriv φ 2 0)))
theorem isKirchhoffJunctionSupersol_def (v : ThreeStar → ℝ) : IsKirchhoffJunctionSupersol lam H v =
    (Continuous v ∧ (∀ i, IsViscositySupersolOn lam (H i) (Set.Ioi 0) (fun x ↦ v (branchPt i x))) ∧
      ∀ φ, IsKirchhoffTestFun φ → IsLocalMin (fun p ↦ v p - φ p) junctionPt →
        0 ≤ max (lam * v junctionPt + H 0 0 (branchRightDeriv φ 0 0)) (max
          (lam * v junctionPt + H 1 0 (branchRightDeriv φ 1 0))
          (lam * v junctionPt + H 2 0 (branchRightDeriv φ 2 0)))) := by
  rw [IsKirchhoffJunctionSupersol]
/-- Kirchhoff-compatible viscosity solution of the threefold junction HJB problem on `ThreeStar`. -/
def IsKirchhoffJunctionSol (u : ThreeStar → ℝ) : Prop :=
  IsKirchhoffJunctionSubsol lam H u ∧ IsKirchhoffJunctionSupersol lam H u
theorem isKirchhoffJunctionSol_def (u : ThreeStar → ℝ) : IsKirchhoffJunctionSol lam H u =
    (IsKirchhoffJunctionSubsol lam H u ∧ IsKirchhoffJunctionSupersol lam H u) := by
  rw [IsKirchhoffJunctionSol]
/-- Pairwise-neighborhood viscosity subsolution on `ThreeStar`. -/
def IsPairwiseJunctionSubsol (u : ThreeStar → ℝ) : Prop :=
  Continuous u ∧ (∀ i, IsViscositySubsolOn lam (H i) (Set.Ioi 0) (fun x ↦ u (branchPt i x))) ∧
    ∀ i j, i ≠ j → ∀ ψ, IsThreefoldTestFun ψ →
      IsLocalMaxOn (fun p ↦ u p - ψ p) (twoBranchSet i j) junctionPt →
      min (lam * u junctionPt + H 0 0 (branchRightDeriv ψ 0 0)) (min
        (lam * u junctionPt + H 1 0 (branchRightDeriv ψ 1 0))
        (lam * u junctionPt + H 2 0 (branchRightDeriv ψ 2 0))) ≤ 0
theorem isPairwiseJunctionSubsol_def (u : ThreeStar → ℝ) : IsPairwiseJunctionSubsol lam H u =
    (Continuous u ∧ (∀ i, IsViscositySubsolOn lam (H i) (Set.Ioi 0) (fun x ↦ u (branchPt i x))) ∧
      ∀ i j, i ≠ j → ∀ ψ, IsThreefoldTestFun ψ →
        IsLocalMaxOn (fun p ↦ u p - ψ p) (twoBranchSet i j) junctionPt →
        min (lam * u junctionPt + H 0 0 (branchRightDeriv ψ 0 0)) (min
          (lam * u junctionPt + H 1 0 (branchRightDeriv ψ 1 0))
          (lam * u junctionPt + H 2 0 (branchRightDeriv ψ 2 0))) ≤ 0) := by
  rw [IsPairwiseJunctionSubsol]
/-- Pairwise-neighborhood viscosity supersolution on `ThreeStar`. -/
def IsPairwiseJunctionSupersol (v : ThreeStar → ℝ) : Prop :=
  Continuous v ∧ (∀ i, IsViscositySupersolOn lam (H i) (Set.Ioi 0) (fun x ↦ v (branchPt i x))) ∧
    ∀ i j, i ≠ j → ∀ ψ, IsThreefoldTestFun ψ →
      IsLocalMinOn (fun p ↦ v p - ψ p) (twoBranchSet i j) junctionPt →
      0 ≤ max (lam * v junctionPt + H 0 0 (branchRightDeriv ψ 0 0)) (max
        (lam * v junctionPt + H 1 0 (branchRightDeriv ψ 1 0))
        (lam * v junctionPt + H 2 0 (branchRightDeriv ψ 2 0)))
theorem isPairwiseJunctionSupersol_def (v : ThreeStar → ℝ) : IsPairwiseJunctionSupersol lam H v =
    (Continuous v ∧ (∀ i, IsViscositySupersolOn lam (H i) (Set.Ioi 0) (fun x ↦ v (branchPt i x))) ∧
      ∀ i j, i ≠ j → ∀ ψ, IsThreefoldTestFun ψ →
        IsLocalMinOn (fun p ↦ v p - ψ p) (twoBranchSet i j) junctionPt →
        0 ≤ max (lam * v junctionPt + H 0 0 (branchRightDeriv ψ 0 0)) (max
          (lam * v junctionPt + H 1 0 (branchRightDeriv ψ 1 0))
          (lam * v junctionPt + H 2 0 (branchRightDeriv ψ 2 0)))) := by
  rw [IsPairwiseJunctionSupersol]
/-- Pairwise-neighborhood viscosity solution on `ThreeStar`. -/
def IsPairwiseJunctionSol (u : ThreeStar → ℝ) : Prop :=
  IsPairwiseJunctionSubsol lam H u ∧ IsPairwiseJunctionSupersol lam H u
theorem isPairwiseJunctionSol_def (u : ThreeStar → ℝ) : IsPairwiseJunctionSol lam H u =
    (IsPairwiseJunctionSubsol lam H u ∧ IsPairwiseJunctionSupersol lam H u) := by
  rw [IsPairwiseJunctionSol]
/-- Pairwise-Kirchhoff viscosity subsolution on `ThreeStar` across all branch pairs `i ≠ j`. -/
def IsPairwiseKirchhoffSubsol (u : ThreeStar → ℝ) : Prop :=
  Continuous u ∧ (∀ k, IsViscositySubsolOn lam (H k) (Set.Ioi 0) (fun x ↦ u (branchPt k x))) ∧
    ∀ i j, i ≠ j → ∀ ψ, IsThreefoldTestFun ψ →
      branchRightDeriv ψ i 0 + branchRightDeriv ψ j 0 = 0 →
      IsLocalMaxOn (fun p ↦ u p - ψ p) (twoBranchSet i j) junctionPt →
      min (lam * u junctionPt + H i 0 (branchRightDeriv ψ i 0))
        (lam * u junctionPt + H j 0 (branchRightDeriv ψ j 0)) ≤ 0
theorem isPairwiseKirchhoffSubsol_def (u : ThreeStar → ℝ) : IsPairwiseKirchhoffSubsol lam H u =
    (Continuous u ∧ (∀ k, IsViscositySubsolOn lam (H k) (Set.Ioi 0) (fun x ↦ u (branchPt k x))) ∧
      ∀ i j, i ≠ j → ∀ ψ, IsThreefoldTestFun ψ →
        branchRightDeriv ψ i 0 + branchRightDeriv ψ j 0 = 0 →
        IsLocalMaxOn (fun p ↦ u p - ψ p) (twoBranchSet i j) junctionPt →
        min (lam * u junctionPt + H i 0 (branchRightDeriv ψ i 0))
          (lam * u junctionPt + H j 0 (branchRightDeriv ψ j 0)) ≤ 0) := by
  rw [IsPairwiseKirchhoffSubsol]
/-- Pairwise-Kirchhoff viscosity supersolution on `ThreeStar` on branch pair `(i, j)`. -/
def IsPairwiseKirchhoffSupersolOnPair (i j : Fin 3) (v : ThreeStar → ℝ) : Prop :=
  Continuous v ∧ (∀ k, IsViscositySupersolOn lam (H k) (Set.Ioi 0) (fun x ↦ v (branchPt k x))) ∧
    ∀ ψ, IsThreefoldTestFun ψ → branchRightDeriv ψ i 0 + branchRightDeriv ψ j 0 = 0 →
      IsLocalMinOn (fun p ↦ v p - ψ p) (twoBranchSet i j) junctionPt →
      0 ≤ max (lam * v junctionPt + H i 0 (branchRightDeriv ψ i 0))
        (lam * v junctionPt + H j 0 (branchRightDeriv ψ j 0))
theorem isPairwiseKirchhoffSupersolOnPair_def (i j : Fin 3) (v : ThreeStar → ℝ) :
    IsPairwiseKirchhoffSupersolOnPair lam H i j v = (Continuous v ∧
      (∀ k, IsViscositySupersolOn lam (H k) (Set.Ioi 0) (fun x ↦ v (branchPt k x))) ∧
      ∀ ψ, IsThreefoldTestFun ψ → branchRightDeriv ψ i 0 + branchRightDeriv ψ j 0 = 0 →
        IsLocalMinOn (fun p ↦ v p - ψ p) (twoBranchSet i j) junctionPt →
        0 ≤ max (lam * v junctionPt + H i 0 (branchRightDeriv ψ i 0))
          (lam * v junctionPt + H j 0 (branchRightDeriv ψ j 0))) := by
  rw [IsPairwiseKirchhoffSupersolOnPair]
/-- Pairwise-Kirchhoff viscosity solution on `ThreeStar` with active switching pair `(i, j)`. -/
def IsPairwiseKirchhoffSolOnPair (i j : Fin 3) (u : ThreeStar → ℝ) : Prop :=
  IsPairwiseKirchhoffSubsol lam H u ∧ IsPairwiseKirchhoffSupersolOnPair lam H i j u
theorem isPairwiseKirchhoffSolOnPair_def (i j : Fin 3) (u : ThreeStar → ℝ) :
    IsPairwiseKirchhoffSolOnPair lam H i j u =
      (IsPairwiseKirchhoffSubsol lam H u ∧ IsPairwiseKirchhoffSupersolOnPair lam H i j u) := by
  rw [IsPairwiseKirchhoffSolOnPair]

end JunctionDefs

section JunctionIffs
variable {lam : ℝ} {H : Fin 3 → ℝ → ℝ → ℝ} {i j : Fin 3} {u v : ThreeStar → ℝ}

@[grind =] theorem isThreefoldJunctionSubsol_iff : IsThreefoldJunctionSubsol lam H u ↔
    Continuous u ∧ (∀ i, IsViscositySubsolOn lam (H i) (Set.Ioi 0) (fun x ↦ u (branchPt i x))) ∧
      ∀ φ, IsThreefoldTestFun φ → IsLocalMax (fun p ↦ u p - φ p) junctionPt →
        min (lam * u junctionPt + H 0 0 (branchRightDeriv φ 0 0)) (min
          (lam * u junctionPt + H 1 0 (branchRightDeriv φ 1 0))
          (lam * u junctionPt + H 2 0 (branchRightDeriv φ 2 0))) ≤ 0 := by
  rw [isThreefoldJunctionSubsol_def]
@[grind =] theorem isThreefoldJunctionSupersol_iff : IsThreefoldJunctionSupersol lam H v ↔
    Continuous v ∧ (∀ i, IsViscositySupersolOn lam (H i) (Set.Ioi 0) (fun x ↦ v (branchPt i x))) ∧
      ∀ φ, IsThreefoldTestFun φ → IsLocalMin (fun p ↦ v p - φ p) junctionPt →
        0 ≤ max (lam * v junctionPt + H 0 0 (branchRightDeriv φ 0 0)) (max
          (lam * v junctionPt + H 1 0 (branchRightDeriv φ 1 0))
          (lam * v junctionPt + H 2 0 (branchRightDeriv φ 2 0))) := by
  rw [isThreefoldJunctionSupersol_def]
@[simp, grind =] theorem isThreefoldJunctionSol_iff : IsThreefoldJunctionSol lam H u ↔
    IsThreefoldJunctionSubsol lam H u ∧ IsThreefoldJunctionSupersol lam H u := by
  rw [isThreefoldJunctionSol_def]
@[grind =] theorem isKirchhoffJunctionSubsol_iff : IsKirchhoffJunctionSubsol lam H u ↔
    Continuous u ∧ (∀ i, IsViscositySubsolOn lam (H i) (Set.Ioi 0) (fun x ↦ u (branchPt i x))) ∧
      ∀ φ, IsKirchhoffTestFun φ → IsLocalMax (fun p ↦ u p - φ p) junctionPt →
        min (lam * u junctionPt + H 0 0 (branchRightDeriv φ 0 0)) (min
          (lam * u junctionPt + H 1 0 (branchRightDeriv φ 1 0))
          (lam * u junctionPt + H 2 0 (branchRightDeriv φ 2 0))) ≤ 0 := by
  rw [isKirchhoffJunctionSubsol_def]
@[grind =] theorem isKirchhoffJunctionSupersol_iff : IsKirchhoffJunctionSupersol lam H v ↔
    Continuous v ∧ (∀ i, IsViscositySupersolOn lam (H i) (Set.Ioi 0) (fun x ↦ v (branchPt i x))) ∧
      ∀ φ, IsKirchhoffTestFun φ → IsLocalMin (fun p ↦ v p - φ p) junctionPt →
        0 ≤ max (lam * v junctionPt + H 0 0 (branchRightDeriv φ 0 0)) (max
          (lam * v junctionPt + H 1 0 (branchRightDeriv φ 1 0))
          (lam * v junctionPt + H 2 0 (branchRightDeriv φ 2 0))) := by
  rw [isKirchhoffJunctionSupersol_def]
@[simp, grind =] theorem isKirchhoffJunctionSol_iff : IsKirchhoffJunctionSol lam H u ↔
    IsKirchhoffJunctionSubsol lam H u ∧ IsKirchhoffJunctionSupersol lam H u := by
  rw [isKirchhoffJunctionSol_def]
@[grind =] theorem isPairwiseJunctionSubsol_iff : IsPairwiseJunctionSubsol lam H u ↔
    Continuous u ∧ (∀ i, IsViscositySubsolOn lam (H i) (Set.Ioi 0) (fun x ↦ u (branchPt i x))) ∧
      ∀ i j, i ≠ j → ∀ ψ, IsThreefoldTestFun ψ →
        IsLocalMaxOn (fun p ↦ u p - ψ p) (twoBranchSet i j) junctionPt →
        min (lam * u junctionPt + H 0 0 (branchRightDeriv ψ 0 0)) (min
          (lam * u junctionPt + H 1 0 (branchRightDeriv ψ 1 0))
          (lam * u junctionPt + H 2 0 (branchRightDeriv ψ 2 0))) ≤ 0 := by
  rw [isPairwiseJunctionSubsol_def]
@[grind =] theorem isPairwiseJunctionSupersol_iff : IsPairwiseJunctionSupersol lam H v ↔
    Continuous v ∧ (∀ i, IsViscositySupersolOn lam (H i) (Set.Ioi 0) (fun x ↦ v (branchPt i x))) ∧
      ∀ i j, i ≠ j → ∀ ψ, IsThreefoldTestFun ψ →
        IsLocalMinOn (fun p ↦ v p - ψ p) (twoBranchSet i j) junctionPt →
        0 ≤ max (lam * v junctionPt + H 0 0 (branchRightDeriv ψ 0 0)) (max
          (lam * v junctionPt + H 1 0 (branchRightDeriv ψ 1 0))
          (lam * v junctionPt + H 2 0 (branchRightDeriv ψ 2 0))) := by
  rw [isPairwiseJunctionSupersol_def]
@[simp, grind =] theorem isPairwiseJunctionSol_iff : IsPairwiseJunctionSol lam H u ↔
    IsPairwiseJunctionSubsol lam H u ∧ IsPairwiseJunctionSupersol lam H u := by
  rw [isPairwiseJunctionSol_def]
@[grind =] theorem isPairwiseKirchhoffSubsol_iff : IsPairwiseKirchhoffSubsol lam H u ↔
    Continuous u ∧ (∀ k, IsViscositySubsolOn lam (H k) (Set.Ioi 0) (fun x ↦ u (branchPt k x))) ∧
      ∀ i j, i ≠ j → ∀ ψ, IsThreefoldTestFun ψ →
        branchRightDeriv ψ i 0 + branchRightDeriv ψ j 0 = 0 →
        IsLocalMaxOn (fun p ↦ u p - ψ p) (twoBranchSet i j) junctionPt →
        min (lam * u junctionPt + H i 0 (branchRightDeriv ψ i 0))
          (lam * u junctionPt + H j 0 (branchRightDeriv ψ j 0)) ≤ 0 := by
  rw [isPairwiseKirchhoffSubsol_def]
@[grind =] theorem isPairwiseKirchhoffSupersolOnPair_iff :
    IsPairwiseKirchhoffSupersolOnPair lam H i j v ↔ Continuous v ∧
      (∀ k, IsViscositySupersolOn lam (H k) (Set.Ioi 0) (fun x ↦ v (branchPt k x))) ∧
      ∀ ψ, IsThreefoldTestFun ψ → branchRightDeriv ψ i 0 + branchRightDeriv ψ j 0 = 0 →
        IsLocalMinOn (fun p ↦ v p - ψ p) (twoBranchSet i j) junctionPt →
        0 ≤ max (lam * v junctionPt + H i 0 (branchRightDeriv ψ i 0))
          (lam * v junctionPt + H j 0 (branchRightDeriv ψ j 0)) := by
  rw [isPairwiseKirchhoffSupersolOnPair_def]
@[simp, grind =] theorem isPairwiseKirchhoffSolOnPair_iff :
    IsPairwiseKirchhoffSolOnPair lam H i j u ↔
      IsPairwiseKirchhoffSubsol lam H u ∧ IsPairwiseKirchhoffSupersolOnPair lam H i j u := by
  rw [isPairwiseKirchhoffSolOnPair_def]

end JunctionIffs

/-- Any unrestricted `IsThreefoldJunctionSubsol` is in particular an `IsKirchhoffJunctionSubsol`. -/
theorem IsThreefoldJunctionSubsol.to_kirchhoff {lam : ℝ} {H : Fin 3 → ℝ → ℝ → ℝ}
    {u : ThreeStar → ℝ} (hu : IsThreefoldJunctionSubsol lam H u) :
    IsKirchhoffJunctionSubsol lam H u := by
  rcases isThreefoldJunctionSubsol_iff.mp hu with ⟨huc, hbr, hj⟩
  exact isKirchhoffJunctionSubsol_iff.mpr
    ⟨huc, hbr, fun φ hφ ↦ hj φ (isKirchhoffTestFun_iff.mp hφ).1⟩

/-- Branchwise interior `IsViscositySubsolOn` is equivalent to `IsThreefoldTestFun` testing away
from `junctionPt`. -/
theorem forall_isViscositySubsolOn_branch_iff {lam : ℝ} {H : Fin 3 → ℝ → ℝ → ℝ}
    {u : ThreeStar → ℝ} (hu_cont : Continuous u) :
    (∀ i : Fin 3, IsViscositySubsolOn lam (H i) (Set.Ioi 0) (fun x ↦ u (branchPt i x))) ↔
      ∀ (p : ThreeStar) (i : Fin 3), p ≠ junctionPt → branchPt i (coord p) = p →
        ∀ φ : ThreeStar → ℝ, IsThreefoldTestFun φ → IsLocalMax (fun q ↦ u q - φ q) p →
          lam * u p + H i (coord p) (branchRightDeriv φ i (coord p)) ≤ 0 := by
  constructor
  · intro hbr p i hp_ne hpi φ hφ hmax
    have hc_pos : 0 < coord p := lt_of_le_of_ne (coord_nonneg p)
      (Ne.symm (mt eq_junctionPt_iff_coord_eq_zero.mpr hp_ne))
    rcases (isThreefoldTestFun_iff.mp hφ).2 i with ⟨ψ, hψ, heq⟩
    have ht : Tendsto (branchPt i) (𝓝 (coord p)) (𝓝 p) := by
      have hc := (continuous_branchPt i).tendsto (coord p); rwa [hpi] at hc
    have hloc_ψ : IsLocalMaxOn (fun x ↦ u (branchPt i x) - ψ x) (Set.Ioi 0) (coord p) := by
      filter_upwards [nhdsWithin_le_nhds (ht.eventually hmax), self_mem_nhdsWithin]
        with x hx (hx_pos : 0 < x)
      have hx' : u (branchPt i x) - φ (branchPt i x) ≤ u p - φ p := hx
      have h1 : φ (branchPt i x) = ψ x := heq (le_of_lt hx_pos)
      have h2 : φ (branchPt i (coord p)) = ψ (coord p) := heq (le_of_lt hc_pos)
      rw [← hpi] at hx'; linarith
    have hineq := (hbr i).subsol_ineq hc_pos hψ hloc_ψ
    rwa [hpi, ← branchRightDeriv_eq_deriv hψ heq (coord p) (le_of_lt hc_pos)] at hineq
  · intro htest i; refine isViscositySubsolOn_iff.mpr
      ⟨(hu_cont.comp (continuous_branchPt i)).continuousOn, fun x₀ (hx₀ : 0 < x₀) ψ hψ hmax ↦ ?_⟩
    let g : Fin 3 → ℝ → ℝ := fun j x ↦ if j = i then ψ x else ψ 0
    have hg01 : g 0 0 = g 1 0 := by dsimp only [g]; split_ifs <;> rfl
    have hg12 : g 1 0 = g 2 0 := by dsimp only [g]; split_ifs <;> rfl
    have hg_cd : ∀ j, ContDiff ℝ 1 (g j) := fun j ↦ by
      by_cases hj : j = i; · simpa [g, hj] using hψ
      · simpa [g, hj] using (contDiff_const : ContDiff ℝ 1 fun _ : ℝ ↦ ψ 0)
    let φ := mkThreeStarFun g
    have hφ_eq : Set.EqOn (fun x ↦ φ (branchPt i x)) ψ (Set.Ici 0) := fun x hx ↦ by
      change mkThreeStarFun g (branchPt i x) = ψ x
      rw [mkThreeStarFun_branchPt_of_nonneg hg01 hg12 i hx]; simp [g]
    set p₀ := branchPt i x₀; have hc_p₀ : coord p₀ = x₀ := coord_branchPt_of_nonneg (le_of_lt hx₀)
    have hloc_p₀ : IsLocalMax (fun q ↦ u q - φ q) p₀ := by
      have hp_t : Tendsto coord (𝓝 p₀) (𝓝 x₀) := hc_p₀ ▸ continuous_coord.tendsto p₀
      filter_upwards [eventually_eq_branchPt_nhds hx₀,
        hp_t.eventually (hmax.isLocalMax (Ioi_mem_nhds hx₀))] with q ⟨hq_eq, hq_pos⟩ hq_le
      have h1 : φ q = ψ (coord q) := congrArg φ hq_eq |>.trans (hφ_eq (le_of_lt hq_pos))
      have h2 : φ p₀ = ψ x₀ := hφ_eq (le_of_lt hx₀)
      have h3 : u q = u (branchPt i (coord q)) := congrArg u hq_eq
      change u q - φ q ≤ u p₀ - φ p₀; linarith
    have hineq := htest p₀ i (by rw [ne_eq, eq_junctionPt_iff_coord_eq_zero, hc_p₀]; linarith)
      (by rw [hc_p₀]) φ (isThreefoldTestFun_mkThreeStarFun hg01 hg12 hg_cd) hloc_p₀
    rwa [hc_p₀, branchRightDeriv_eq_deriv hψ hφ_eq x₀ (le_of_lt hx₀)] at hineq

/-- Branchwise interior `IsViscositySupersolOn` is equivalent to `IsThreefoldTestFun` testing away
from `junctionPt`. -/
theorem forall_isViscositySupersolOn_branch_iff {lam : ℝ} {H : Fin 3 → ℝ → ℝ → ℝ}
    {v : ThreeStar → ℝ} (hv_cont : Continuous v) :
    (∀ i : Fin 3, IsViscositySupersolOn lam (H i) (Set.Ioi 0) (fun x ↦ v (branchPt i x))) ↔
      ∀ (p : ThreeStar) (i : Fin 3), p ≠ junctionPt → branchPt i (coord p) = p →
        ∀ φ : ThreeStar → ℝ, IsThreefoldTestFun φ → IsLocalMin (fun q ↦ v q - φ q) p →
          0 ≤ lam * v p + H i (coord p) (branchRightDeriv φ i (coord p)) := by
  simp only [isViscositySupersolOn_iff_subsol_dual]
  rw [forall_isViscositySubsolOn_branch_iff (lam := lam)
    (H := fun i x p ↦ -H i x (-p)) (u := fun p ↦ -v p) hv_cont.neg]
  exact ⟨fun htest p i hp_ne hpi φ hφ hmin ↦ by
      have hineq := htest p i hp_ne hpi (fun q ↦ -φ q) (isThreefoldTestFun_neg hφ)
        (by filter_upwards [hmin] with q hq; linarith)
      rw [branchRightDeriv_neg, neg_neg] at hineq; linarith,
    fun htest p i hp_ne hpi φ hφ hmax ↦ by
      have hineq := htest p i hp_ne hpi (fun q ↦ -φ q) (isThreefoldTestFun_neg hφ)
        (by filter_upwards [hmax] with q hq; linarith)
      rw [branchRightDeriv_neg] at hineq; linarith⟩

/-- Embedding of `ℝ` onto `twoBranchSet i j ⊆ ThreeStar`, mapping `[0, ∞)` onto branch `i` and
`(-∞, 0]` onto branch `j` via reflection. -/
def twoBranchEmbed (i j : Fin 3) (x : ℝ) : ThreeStar :=
  if 0 ≤ x then branchPt i x else branchPt j (-x)
theorem twoBranchEmbed_def (i j : Fin 3) (x : ℝ) :
    twoBranchEmbed i j x = if 0 ≤ x then branchPt i x else branchPt j (-x) := by
  rw [twoBranchEmbed]
@[simp, grind =] theorem twoBranchEmbed_zero (i j : Fin 3) : twoBranchEmbed i j 0 = junctionPt := by
  simp [twoBranchEmbed_def]
/-- On `[0, ∞)`, `twoBranchEmbed i j` parametrizes branch `i`. -/
theorem twoBranchEmbed_of_nonneg (i j : Fin 3) {x : ℝ} (hx : 0 ≤ x) :
    twoBranchEmbed i j x = branchPt i x := by simp [twoBranchEmbed_def, hx]
/-- On `(-∞, 0]`, `twoBranchEmbed i j` parametrizes branch `j` via reflection. -/
theorem twoBranchEmbed_of_nonpos (i j : Fin 3) {x : ℝ} (hx : x ≤ 0) :
    twoBranchEmbed i j x = branchPt j (-x) := by
  rcases eq_or_lt_of_le hx with rfl | hneg; · simp
  · simp [twoBranchEmbed_def, not_le.mpr hneg]
@[simp] theorem twoBranchEmbed_mem_twoBranchSet (i j : Fin 3) (x : ℝ) :
    twoBranchEmbed i j x ∈ twoBranchSet i j := by
  rw [twoBranchEmbed_def]; split_ifs
  · exact branchPt_mem_twoBranchSet_left i j x
  · exact branchPt_mem_twoBranchSet_right i j (-x)

/-- Continuity of `twoBranchEmbed i j : ℝ → ThreeStar`. -/
theorem continuous_twoBranchEmbed (i j : Fin 3) : Continuous (twoBranchEmbed i j) := by
  rw [funext (twoBranchEmbed_def i j)]
  exact (continuous_branchPt i).if_le ((continuous_branchPt j).comp continuous_neg)
    continuous_const continuous_id fun x hx ↦ by subst hx; simp

/-- Pullback of local maxima on `twoBranchSet i j` at `junctionPt` along `twoBranchEmbed i j`. -/
theorem isLocalMax_comp_twoBranchEmbed_zero_iff {f : ThreeStar → ℝ} {i j : Fin 3} :
    IsLocalMax (fun x ↦ f (twoBranchEmbed i j x)) 0 ↔
      IsLocalMaxOn f (twoBranchSet i j) junctionPt := by
  rw [isLocalMaxOn_twoBranchSet_junctionPt_iff]
  have ht0 : Tendsto (fun y : ℝ ↦ -y) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0 : ℝ)
  refine ⟨fun hf ↦ ⟨?_, ?_⟩, fun ⟨hi, hj⟩ ↦ ?_⟩
  · filter_upwards [nhdsWithin_le_nhds hf, self_mem_nhdsWithin] with x hx (hx0 : 0 ≤ x)
    simpa [twoBranchEmbed_of_nonneg i j hx0] using hx
  · filter_upwards [nhdsWithin_le_nhds (ht0.eventually hf), self_mem_nhdsWithin]
      with y hy (hy0 : 0 ≤ y)
    simpa [twoBranchEmbed_of_nonpos i j (show -y ≤ 0 by linarith)] using hy
  · rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hi hj
    filter_upwards [hi, ht0.eventually hj] with x hxi hxj
    by_cases hx : 0 ≤ x
    · simpa [twoBranchEmbed_of_nonneg i j hx] using hxi hx
    · simpa [twoBranchEmbed_of_nonpos i j (le_of_not_ge hx)] using hxj (show 0 ≤ -x by linarith)

/-- Pullback of local minima on `twoBranchSet i j` at `junctionPt` along `twoBranchEmbed i j`. -/
theorem isLocalMin_comp_twoBranchEmbed_zero_iff {f : ThreeStar → ℝ} {i j : Fin 3} :
    IsLocalMin (fun x ↦ f (twoBranchEmbed i j x)) 0 ↔
      IsLocalMinOn f (twoBranchSet i j) junctionPt := by
  have h := isLocalMax_comp_twoBranchEmbed_zero_iff (f := fun p ↦ -f p) (i := i) (j := j)
  exact ⟨fun hf ↦ by simpa using (h.mp hf.neg).neg, fun hf ↦ by simpa using (h.mpr hf.neg).neg⟩

private lemma contDiff_one_piecewise_zero {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (h0 : f₁ 0 = f₂ 0)
    (hd0 : deriv f₁ 0 = deriv f₂ 0) :
    ContDiff ℝ 1 (fun x ↦ if 0 ≤ x then f₁ x else f₂ x) ∧
      deriv (fun x ↦ if 0 ≤ x then f₁ x else f₂ x) 0 = deriv f₁ 0 := by
  let φ : ℝ → ℝ := fun x ↦ if 0 ≤ x then f₁ x else f₂ x
  let d : ℝ → ℝ := fun x ↦ if 0 ≤ x then deriv f₁ x else deriv f₂ x
  have hd_at : ∀ x : ℝ, HasDerivAt φ (d x) x := fun x ↦ by
    rcases lt_trichotomy 0 x with hpos | rfl | hneg
    · have hd1 : HasDerivAt f₁ (d x) x := by
        simp only [d, le_of_lt hpos, ↓reduceIte]
        exact (hf₁.differentiable one_ne_zero).differentiableAt.hasDerivAt
      exact hd1.congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hpos] with y (hy : 0 < y); simp [φ, le_of_lt hy])
    · have hw1 : HasDerivWithinAt φ (deriv f₁ 0) (Set.Ici 0) 0 :=
        ((hf₁.differentiable one_ne_zero).differentiableAt.hasDerivAt.hasDerivWithinAt).congr
          (fun y (hy : 0 ≤ y) ↦ by simp [φ, hy]) (by simp [φ])
      have hw2 : HasDerivWithinAt φ (deriv f₁ 0) (Set.Iic 0) 0 := by
        rw [hd0]
        refine ((hf₂.differentiable one_ne_zero).differentiableAt.hasDerivAt.hasDerivWithinAt).congr
          (fun y (hy : y ≤ 0) ↦ ?_) (by simp [φ, h0])
        rcases eq_or_lt_of_le hy with rfl | hlt
        · simp [φ, h0]
        · simp [φ, not_le.mpr hlt]
      have hunion := hw1.union hw2
      rw [Ici_union_Iic, hasDerivWithinAt_univ] at hunion; simpa [d] using hunion
    · have hd2 : HasDerivAt f₂ (d x) x := by
        simp only [d, not_le.mpr hneg, ↓reduceIte]
        exact (hf₂.differentiable one_ne_zero).differentiableAt.hasDerivAt
      exact hd2.congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds hneg] with y (hy : y < 0); simp [φ, not_le.mpr hy])
  have hd_eq : deriv φ = d := funext fun x ↦ (hd_at x).deriv
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd_at x).differentiableAt, ?_⟩,
    by rw [hd_eq]; simp [d]⟩
  rw [hd_eq]; exact hf₁.continuous_deriv_one.if_le hf₂.continuous_deriv_one continuous_const
    continuous_id fun x hx ↦ by subst hx; exact hd0

private lemma pairwise_subsol_on_pair_iff_twofold {lam : ℝ} (H : Fin 3 → ℝ → ℝ → ℝ)
    {i j : Fin 3} (hij : i ≠ j) {u : ThreeStar → ℝ} (huc : Continuous u)
    (hu_i : IsViscositySubsolOn lam (H i) (Set.Ioi 0) (fun x ↦ u (branchPt i x)))
    (hu_j : IsViscositySubsolOn lam (H j) (Set.Ioi 0) (fun x ↦ u (branchPt j x))) :
    (∀ ψ : ThreeStar → ℝ, IsThreefoldTestFun ψ →
      branchRightDeriv ψ i 0 + branchRightDeriv ψ j 0 = 0 →
      IsLocalMaxOn (fun p ↦ u p - ψ p) (twoBranchSet i j) junctionPt →
      min (lam * u junctionPt + H i 0 (branchRightDeriv ψ i 0))
        (lam * u junctionPt + H j 0 (branchRightDeriv ψ j 0)) ≤ 0) ↔
    IsTwofoldJunctionSubsol lam (H i) (fun x p ↦ H j (-x) (-p))
      (fun x ↦ u (twoBranchEmbed i j x)) := by
  have hsub₁ : IsViscositySubsolOn lam (H i) (Set.Ioi 0) (fun x ↦ u (twoBranchEmbed i j x)) :=
    hu_i.congr fun x (hx : 0 < x) ↦ by rw [twoBranchEmbed_of_nonneg i j (le_of_lt hx)]
  have huj_r := hu_j.reflect
  rw [show (fun x : ℝ ↦ -x) ⁻¹' Ioi 0 = Iio 0 by ext; simp] at huj_r
  have hsub₂ : IsViscositySubsolOn lam (fun x p ↦ H j (-x) (-p)) (Set.Iio 0)
      (fun x ↦ u (twoBranchEmbed i j x)) :=
    huj_r.congr fun x (hx : x < 0) ↦ by rw [twoBranchEmbed_of_nonpos i j (le_of_lt hx)]
  rw [isTwofoldJunctionSubsol_iff]
  refine ⟨fun hpair ↦ ⟨huc.comp (continuous_twoBranchEmbed i j), hsub₁, hsub₂, fun φ hφ hmax ↦ ?_⟩,
    fun ⟨_, _, _, htwo0⟩ ψ hψ hkir hmax ↦ ?_⟩
  · let φ_neg : ℝ → ℝ := fun x ↦ φ (-x); have hφ_neg : ContDiff ℝ 1 φ_neg := hφ.comp contDiff_neg
    let g : Fin 3 → ℝ → ℝ := fun k x ↦ if k = i then φ x else if k = j then φ_neg x else φ 0
    have hg01 : g 0 0 = g 1 0 := by dsimp only [g, φ_neg]; split_ifs <;> simp
    have hg12 : g 1 0 = g 2 0 := by dsimp only [g, φ_neg]; split_ifs <;> simp
    have hg_cd : ∀ k, ContDiff ℝ 1 (g k) := fun k ↦ by
      by_cases hki : k = i; · subst hki; simpa [g] using hφ
      by_cases hkj : k = j; · subst hkj; simpa [g, hki] using hφ_neg
      simpa [g, hki, hkj] using (contDiff_const : ContDiff ℝ 1 fun _ : ℝ ↦ φ 0)
    let ψ := mkThreeStarFun g
    have hψ_i : Set.EqOn (fun x ↦ ψ (branchPt i x)) φ (Set.Ici 0) := fun x hx ↦ by
      change mkThreeStarFun g (branchPt i x) = φ x
      rw [mkThreeStarFun_branchPt_of_nonneg hg01 hg12 i hx]; simp [g]
    have hψ_j : Set.EqOn (fun x ↦ ψ (branchPt j x)) φ_neg (Set.Ici 0) := fun x hx ↦ by
      change mkThreeStarFun g (branchPt j x) = φ_neg x
      rw [mkThreeStarFun_branchPt_of_nonneg hg01 hg12 j hx]; simp [g, hij.symm]
    have hdi : branchRightDeriv ψ i 0 = deriv φ 0 := branchRightDeriv_eq_deriv hφ hψ_i 0 le_rfl
    have hdj : branchRightDeriv ψ j 0 = -deriv φ 0 := by
      rw [branchRightDeriv_eq_deriv hφ_neg hψ_j 0 le_rfl]
      simpa [φ_neg] using deriv_comp_neg_of_contDiff hφ 0
    have hψ_embed : ∀ x : ℝ, ψ (twoBranchEmbed i j x) = φ x := fun x ↦ by
      by_cases hx : 0 ≤ x; · rw [twoBranchEmbed_of_nonneg i j hx]; exact hψ_i hx
      · rw [twoBranchEmbed_of_nonpos i j (le_of_not_ge hx)]
        simpa [φ_neg] using (hψ_j (show 0 ≤ -x by linarith) : ψ (branchPt j (-x)) = φ_neg (-x))
    have hloc_ψ : IsLocalMaxOn (fun p ↦ u p - ψ p) (twoBranchSet i j) junctionPt := by
      rw [← isLocalMax_comp_twoBranchEmbed_zero_iff]; filter_upwards [hmax] with x hx
      have hx' : u (twoBranchEmbed i j x) - φ x ≤ u (twoBranchEmbed i j 0) - φ 0 := hx
      change u (twoBranchEmbed i j x) - ψ (twoBranchEmbed i j x) ≤
        u (twoBranchEmbed i j 0) - ψ (twoBranchEmbed i j 0)
      rwa [hψ_embed x, hψ_embed 0]
    have hineq := hpair ψ (isThreefoldTestFun_mkThreeStarFun hg01 hg12 hg_cd) (by linarith) hloc_ψ
    rw [hdi, hdj] at hineq; simpa [twoBranchEmbed_zero] using hineq
  · rcases (isThreefoldTestFun_iff.mp hψ).2 i with ⟨ψᵢ, hψᵢ, heqᵢ⟩
    rcases (isThreefoldTestFun_iff.mp hψ).2 j with ⟨ψⱼ, hψⱼ, heqⱼ⟩
    have hdi := branchRightDeriv_eq_deriv hψᵢ heqᵢ 0 le_rfl
    have hdj := branchRightDeriv_eq_deriv hψⱼ heqⱼ 0 le_rfl
    have hψᵢ0 : ψ junctionPt = ψᵢ 0 := by simpa using heqᵢ (le_refl (0 : ℝ))
    have hψⱼ0 : ψ junctionPt = ψⱼ 0 := by simpa using heqⱼ (le_refl (0 : ℝ))
    let ψⱼ_neg : ℝ → ℝ := fun x ↦ ψⱼ (-x)
    have hψⱼ_neg_cd : ContDiff ℝ 1 ψⱼ_neg := hψⱼ.comp contDiff_neg
    have hd_neg : deriv ψⱼ_neg 0 = -deriv ψⱼ 0 := by
      simpa [ψⱼ_neg] using deriv_comp_neg_of_contDiff hψⱼ 0
    have h0_eq : ψᵢ 0 = ψⱼ_neg 0 := by change ψᵢ 0 = ψⱼ (-0); rw [neg_zero]; linarith
    rcases contDiff_one_piecewise_zero hψᵢ hψⱼ_neg_cd h0_eq (by linarith) with ⟨hφ_cd, hdφ0⟩
    let φ : ℝ → ℝ := fun x ↦ if 0 ≤ x then ψᵢ x else ψⱼ_neg x
    have hφ_eq : ∀ x : ℝ, ψ (twoBranchEmbed i j x) = φ x := fun x ↦ by
      by_cases hx : 0 ≤ x
      · simp only [φ, hx, ↓reduceIte, twoBranchEmbed_of_nonneg i j hx]; exact heqᵢ hx
      · simp only [φ, hx, ↓reduceIte, twoBranchEmbed_of_nonpos i j (le_of_not_ge hx)]
        exact heqⱼ (show 0 ≤ -x by linarith)
    have hloc_φ : IsLocalMax (fun x ↦ u (twoBranchEmbed i j x) - φ x) 0 := by
      filter_upwards [isLocalMax_comp_twoBranchEmbed_zero_iff.mpr hmax] with x hx
      have hx' : u (twoBranchEmbed i j x) - ψ (twoBranchEmbed i j x) ≤
          u (twoBranchEmbed i j 0) - ψ (twoBranchEmbed i j 0) := hx
      change u (twoBranchEmbed i j x) - φ x ≤ u (twoBranchEmbed i j 0) - φ 0
      rwa [hφ_eq x, hφ_eq 0] at hx'
    have hineq := htwo0 φ hφ_cd hloc_φ
    have hdφ0' : deriv φ 0 = deriv ψᵢ 0 := hdφ0
    rw [twoBranchEmbed_zero, hdφ0', neg_zero] at hineq
    rwa [hdi, show branchRightDeriv ψ j 0 = -deriv ψᵢ 0 by linarith]

/-- Restriction of an `IsPairwiseKirchhoffSubsol` along `twoBranchEmbed i j` (`i ≠ j`) yields a
twofold junction subsolution on `ℝ`. -/
theorem IsPairwiseKirchhoffSubsol.to_twofold {lam : ℝ} {H : Fin 3 → ℝ → ℝ → ℝ}
    {u : ThreeStar → ℝ} (hu : IsPairwiseKirchhoffSubsol lam H u) {i j : Fin 3} (hij : i ≠ j) :
    IsTwofoldJunctionSubsol lam (H i) (fun x p ↦ H j (-x) (-p))
      (fun x ↦ u (twoBranchEmbed i j x)) := by
  rcases isPairwiseKirchhoffSubsol_iff.mp hu with ⟨huc, hu_int, hu_pair⟩
  exact (pairwise_subsol_on_pair_iff_twofold H hij huc (hu_int i) (hu_int j)).mp (hu_pair i j hij)

/-- Equivalence between `IsPairwiseKirchhoffSubsol` and `IsTwofoldJunctionSubsol` across all
distinct branch pairs `i ≠ j`. -/
theorem isPairwiseKirchhoffSubsol_iff_forall_twofold {lam : ℝ} {H : Fin 3 → ℝ → ℝ → ℝ}
    {u : ThreeStar → ℝ} :
    IsPairwiseKirchhoffSubsol lam H u ↔ Continuous u ∧ ∀ i j : Fin 3, i ≠ j →
      IsTwofoldJunctionSubsol lam (H i) (fun x p ↦ H j (-x) (-p))
        (fun x ↦ u (twoBranchEmbed i j x)) := by
  refine ⟨fun hu ↦ ⟨(isPairwiseKirchhoffSubsol_iff.mp hu).1, fun _ _ hij ↦ hu.to_twofold hij⟩, ?_⟩
  rintro ⟨huc, htwo⟩
  have hu_int : ∀ k, IsViscositySubsolOn lam (H k) (Set.Ioi 0) (fun x ↦ u (branchPt k x)) :=
    fun k ↦ by
      obtain ⟨j, hkj⟩ : ∃ j : Fin 3, k ≠ j := ⟨k + 1, by fin_cases k <;> decide⟩
      exact ((isTwofoldJunctionSubsol_iff.mp (htwo k j hkj)).2.1).congr
        fun x (hx : 0 < x) ↦ twoBranchEmbed_of_nonneg k j (le_of_lt hx) ▸ rfl
  exact isPairwiseKirchhoffSubsol_iff.mpr ⟨huc, hu_int, fun i j hij ↦
    (pairwise_subsol_on_pair_iff_twofold H hij huc (hu_int i) (hu_int j)).mpr (htwo i j hij)⟩

/-- Equivalence between `IsPairwiseKirchhoffSupersolOnPair` (`i ≠ j`) and
`IsTwofoldJunctionSupersol` along `twoBranchEmbed i j` with continuity and branch supersolutions. -/
theorem isPairwiseKirchhoffSupersolOnPair_iff_twofold {lam : ℝ} {H : Fin 3 → ℝ → ℝ → ℝ}
    {i j : Fin 3} (hij : i ≠ j) {v : ThreeStar → ℝ} :
    IsPairwiseKirchhoffSupersolOnPair lam H i j v ↔ Continuous v ∧
      (∀ k, IsViscositySupersolOn lam (H k) (Set.Ioi 0) (fun x ↦ v (branchPt k x))) ∧
      IsTwofoldJunctionSupersol lam (H i) (fun x p ↦ H j (-x) (-p))
        (fun x ↦ v (twoBranchEmbed i j x)) := by
  rw [isPairwiseKirchhoffSupersolOnPair_iff, isTwofoldJunctionSupersol_iff_subsol_dual]
  let Hd : Fin 3 → ℝ → ℝ → ℝ := fun k x p ↦ -H k x (-p)
  refine ⟨fun ⟨hvc, hv_int, hv_pair⟩ ↦ ⟨hvc, hv_int, ?_⟩,
    fun ⟨hvc, hv_int, htwo_dual⟩ ↦ ⟨hvc, hv_int, fun ψ hψ hkir hmin ↦ ?_⟩⟩
  · refine (pairwise_subsol_on_pair_iff_twofold Hd hij (show Continuous fun p ↦ -v p from hvc.neg)
      (isViscositySupersolOn_iff_subsol_dual.mp (hv_int i))
      (isViscositySupersolOn_iff_subsol_dual.mp (hv_int j))).mp fun ψ hψ hkir hmax ↦ ?_
    have hineq := hv_pair (fun p ↦ -ψ p) (isThreefoldTestFun_neg hψ)
      (by simp only [branchRightDeriv_neg]; linarith) (by filter_upwards [hmax] with p hp; linarith)
    simp only [branchRightDeriv_neg] at hineq
    rcases le_max_iff.mp hineq with h | h
    · exact min_le_of_left_le (by dsimp only [Hd]; linarith)
    · exact min_le_of_right_le (by dsimp only [Hd]; linarith)
  · have hpair_dual := (pairwise_subsol_on_pair_iff_twofold Hd hij
      (show Continuous fun p ↦ -v p from hvc.neg)
      (isViscositySupersolOn_iff_subsol_dual.mp (hv_int i))
      (isViscositySupersolOn_iff_subsol_dual.mp (hv_int j))).mpr htwo_dual
    have hineq := hpair_dual (fun p ↦ -ψ p) (isThreefoldTestFun_neg hψ)
      (by simp only [branchRightDeriv_neg]; linarith) (by filter_upwards [hmin] with p hp; linarith)
    simp only [Hd, branchRightDeriv_neg, neg_neg] at hineq
    rcases min_le_iff.mp hineq with h | h
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)

/-- Restriction of an `IsPairwiseKirchhoffSupersolOnPair` (`i ≠ j`) along `twoBranchEmbed i j`
yields a twofold junction supersolution on `ℝ`. -/
theorem IsPairwiseKirchhoffSupersolOnPair.to_twofold {lam : ℝ} {H : Fin 3 → ℝ → ℝ → ℝ}
    {i j : Fin 3} {v : ThreeStar → ℝ} (hv : IsPairwiseKirchhoffSupersolOnPair lam H i j v)
    (hij : i ≠ j) :
    IsTwofoldJunctionSupersol lam (H i) (fun x p ↦ H j (-x) (-p))
      (fun x ↦ v (twoBranchEmbed i j x)) :=
  ((isPairwiseKirchhoffSupersolOnPair_iff_twofold hij).mp hv).2.2

/-- Restriction of an `IsPairwiseKirchhoffSolOnPair` (`i ≠ j`) along `twoBranchEmbed i j` yields a
twofold junction viscosity solution on `ℝ`. -/
theorem IsPairwiseKirchhoffSolOnPair.to_twofold {lam : ℝ} {H : Fin 3 → ℝ → ℝ → ℝ}
    {i j : Fin 3} {u : ThreeStar → ℝ} (hu : IsPairwiseKirchhoffSolOnPair lam H i j u)
    (hij : i ≠ j) :
    IsTwofoldJunctionSol lam (H i) (fun x p ↦ H j (-x) (-p))
      (fun x ↦ u (twoBranchEmbed i j x)) :=
  ⟨hu.1.to_twofold hij, hu.2.to_twofold hij⟩

/-- Equivalence characterization of `IsPairwiseKirchhoffSolOnPair` (`i ≠ j`) via
`twoBranchEmbed i j`. -/
theorem isPairwiseKirchhoffSolOnPair_iff_twofold {lam : ℝ} {H : Fin 3 → ℝ → ℝ → ℝ}
    {i j : Fin 3} (hij : i ≠ j) {u : ThreeStar → ℝ} :
    IsPairwiseKirchhoffSolOnPair lam H i j u ↔ IsPairwiseKirchhoffSubsol lam H u ∧
      (∀ k, IsViscositySupersolOn lam (H k) (Set.Ioi 0) (fun x ↦ u (branchPt k x))) ∧
      IsTwofoldJunctionSol lam (H i) (fun x p ↦ H j (-x) (-p))
        (fun x ↦ u (twoBranchEmbed i j x)) := by
  rw [isPairwiseKirchhoffSolOnPair_iff, isPairwiseKirchhoffSupersolOnPair_iff_twofold hij,
    isTwofoldJunctionSol_iff]
  exact ⟨fun ⟨hsub, _, hsup_br, hsup_two⟩ ↦ ⟨hsub, hsup_br, hsub.to_twofold hij, hsup_two⟩,
    fun ⟨hsub, hsup_br, _, hsup_two⟩ ↦
      ⟨hsub, (isPairwiseKirchhoffSubsol_iff.mp hsub).1, hsup_br, hsup_two⟩⟩

end Papers.arxiv_1710_07160
