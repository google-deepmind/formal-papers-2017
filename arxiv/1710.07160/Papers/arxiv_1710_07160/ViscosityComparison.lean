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

public import Papers.arxiv_1710_07160.ViscosityHJB

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.UniformSpace.Compact

/-!
# One-Dimensional HJB Dirichlet, State-Constraint, Exit-Time, and Coupled Comparison

This module builds on `Papers.«arxiv-1710.07160».ViscosityHJB` to prove Dirichlet comparison,
Soner's state-constraint comparison, single-branch exit-time boundary value comparison, and
coupled two-branch and three-branch cyclic exit-time comparison and uniqueness on one-dimensional
half-lines, corresponding to the thermostatic approximation analysis of Bagagiolo and Maggistro
(`arXiv:1710.07160v1`).

## Main declarations

* `comparison_Ici_of_le`, `sub_le_max_zero_sub_Ici`,
  `abs_sub_le_abs_sub_Ici`, `eqOn_Ici_of_isViscositySolOn`,
  `comparison_Iic_of_le`, `abs_sub_le_abs_sub_Iic`,
  `eqOn_Iic_of_isViscositySolOn`: Dirichlet comparison, uniqueness, and
  quantitative boundary Lipschitz stability on `[a, ∞)` and `(-∞, b]`.
* `stateConstraint_comparison_Ici`,
  `stateConstraint_comparison_Ici_subsol`,
  `stateConstraint_comparison_Iic`,
  `stateConstraint_comparison_Iic_subsol`: Soner's one-dimensional
  state-constraint comparison principles on `[a, ∞)` and `(-∞, b]`.
* `IsExitViscositySubsolIci`, `IsExitViscositySupersolIci`,
  `IsExitViscositySolIci`, `IsExitViscositySubsolIic`,
  `IsExitViscositySupersolIic`, `IsExitViscositySolIic`: exit-time
  viscosity boundary value problems on `[a, ∞)` and `(-∞, b]`.
* `exit_comparison_Ici`, `exit_comparison_Iic`,
  `exit_eqOn_Ici`, `exit_eqOn_Iic`,
  `exit_abs_sub_le_Ici`, `exit_abs_sub_le_Iic`: single-branch
  exit-time comparison, uniqueness, and quantitative boundary-datum stability.
* `coupled_twoBranch_comparison`, `coupled_twoBranch_unique`:
  coupled two-branch thermostatic exit-time comparison and uniqueness on `[-ε, ∞) × (-∞, ε]`.
* `coupled_threeBranch_comparison`, `coupled_threeBranch_unique`:
  coupled three-branch cyclic thermostatic exit-time comparison and uniqueness on
  `∏ i : Fin 3, [-ε i, ∞)`.

## Source correspondence

* `\label{th:sistemapprox}`, `\label{s1}`: `IsExitViscositySubsolIci`,
  `IsExitViscositySupersolIci`, `IsExitViscositySolIci`,
  `IsExitViscositySubsolIic`, `IsExitViscositySupersolIic`,
  `IsExitViscositySolIic`, `coupled_twoBranch_comparison`,
  `coupled_twoBranch_unique`.
* `\label{thm:ishii}`, `\label{eq:HJBproblem}`, `\label{Confronto}`:
  `stateConstraint_comparison_Ici`,
  `stateConstraint_comparison_Iic`, `exit_comparison_Ici`.
* `\label{Approx3}`, `\label{RO}`: `coupled_threeBranch_comparison`,
  `coupled_threeBranch_unique`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_1710_07160

/-! ### Section 1: Half-Line Dirichlet Comparison and Stability -/

private def sqrtBarrier (a x : ℝ) : ℝ := Real.sqrt (1 + (x - a) ^ 2)

private lemma contDiff_sqrtBarrier (a : ℝ) : ContDiff ℝ 1 (sqrtBarrier a) :=
  ((contDiff_const.add ((contDiff_id.sub contDiff_const).pow 2)).sqrt fun _ ↦ by positivity)

private lemma hasDerivAt_sqrtBarrier (a x : ℝ) :
    HasDerivAt (sqrtBarrier a) ((x - a) / sqrtBarrier a x) x := by
  have hinner : HasDerivAt (fun y ↦ 1 + (y - a) ^ 2)
      (0 + (2 : ℕ) * (x - a) ^ (2 - 1) * 1) x :=
    (hasDerivAt_const x 1).add (((hasDerivAt_id x).sub_const a).pow 2)
  have hs : HasDerivAt (sqrtBarrier a)
      ((0 + (2 : ℕ) * (x - a) ^ (2 - 1) * 1) / (2 * sqrtBarrier a x)) x :=
    hinner.sqrt (by positivity)
  convert hs using 1
  have hne : sqrtBarrier a x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp; norm_num; ring

private lemma abs_deriv_sqrtBarrier_le_one (a x : ℝ) : |deriv (sqrtBarrier a) x| ≤ 1 := by
  rw [(hasDerivAt_sqrtBarrier a x).deriv, abs_div]
  have hpos : 0 < sqrtBarrier a x := Real.sqrt_pos.mpr (by positivity)
  rw [abs_of_pos hpos, div_le_one hpos]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_abs (x - a)])

private lemma sub_le_sqrtBarrier (a x : ℝ) : x - a ≤ sqrtBarrier a x :=
  Real.le_sqrt_of_sq_le (by linarith)

private lemma one_le_sqrtBarrier (a x : ℝ) : 1 ≤ sqrtBarrier a x :=
  Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (x - a)])

private lemma isViscositySubsolOn_sub_sqrtBarrier {lam M a ε : ℝ} {H : ℝ → ℝ → ℝ}
    {Ω : Set ℝ} {u : ℝ → ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (hH_lip : ∀ x p q : ℝ, |H x p - H x q| ≤ M * |p - q|) (hM : 0 ≤ M)
    (hu : IsViscositySubsolOn lam H Ω u) :
    IsViscositySubsolOn lam H Ω (fun x ↦ u x - ε * sqrtBarrier a x - M * ε / lam) := by
  rw [isViscositySubsolOn_iff]
  refine ⟨(hu.continuousOn.sub (continuousOn_const.mul
      (contDiff_sqrtBarrier a).continuous.continuousOn)).sub continuousOn_const,
    fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
  let Φ : ℝ → ℝ := fun x ↦ φ x + ε * sqrtBarrier a x + M * ε / lam
  have hmax_u : IsLocalMaxOn (fun x ↦ u x - Φ x) Ω x₀ := by
    filter_upwards [hmax] with x hx; dsimp only [Φ] at hx ⊢; linarith
  have hdΦ_at : HasDerivAt Φ (deriv φ x₀ + ε * ((x₀ - a) / sqrtBarrier a x₀)) x₀ :=
    (((hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt).add
      ((hasDerivAt_sqrtBarrier a x₀).const_mul ε)).add_const (M * ε / lam)
  have hineq := hu.subsol_ineq hx₀
    ((hφ.add (contDiff_const.mul (contDiff_sqrtBarrier a))).add contDiff_const) hmax_u
  rw [hdΦ_at.deriv, ← (hasDerivAt_sqrtBarrier a x₀).deriv] at hineq
  have hlip := hH_lip x₀ (deriv φ x₀) (deriv φ x₀ + ε * deriv (sqrtBarrier a) x₀)
  rw [show deriv φ x₀ - (deriv φ x₀ + ε * deriv (sqrtBarrier a) x₀) =
    -(ε * deriv (sqrtBarrier a) x₀) by ring, abs_neg, abs_mul, abs_of_pos hε] at hlip
  have hM_bound : M * (ε * |deriv (sqrtBarrier a) x₀|) ≤ M * ε :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (le_of_lt hε)
      (abs_deriv_sqrtBarrier_le_one a x₀)) hM
  have hbar_pos : 0 ≤ lam * (ε * sqrtBarrier a x₀) := by
    have := one_le_sqrtBarrier a x₀; positivity
  have hlam_div : lam * (M * ε / lam) = M * ε := mul_div_cancel₀ _ (ne_of_gt hlam)
  linarith [le_abs_self (H x₀ (deriv φ x₀) - H x₀ (deriv φ x₀ + ε * deriv (sqrtBarrier a) x₀))]

private lemma exists_max_Ici_sub_sqrtBarrier {a ε c : ℝ} {u v : ℝ → ℝ}
    (hε : 0 < ε) (hu_cont : ContinuousOn u (Set.Ici a)) (hv_cont : ContinuousOn v (Set.Ici a))
    (hu_bdd : IsBoundedOn (Set.Ici a) u) (hv_bdd : IsBoundedOn (Set.Ici a) v) :
    ∃ z₀ ∈ Set.Ici a, ∀ x ∈ Set.Ici a,
      (u x - ε * sqrtBarrier a x - c) - v x ≤ (u z₀ - ε * sqrtBarrier a z₀ - c) - v z₀ := by
  rcases isBoundedOn_iff.mp hu_bdd with ⟨Bu, hBu, hBu_le⟩
  rcases isBoundedOn_iff.mp hv_bdd with ⟨Bv, hBv, hBv_le⟩
  let w : ℝ → ℝ := fun x ↦ u x - ε * sqrtBarrier a x - c
  set R := a + (2 * Bu + 2 * Bv + ε * sqrtBarrier a a + 1) / ε with hR_def
  have haR : a ≤ R := by
    have : 0 ≤ (2 * Bu + 2 * Bv + ε * sqrtBarrier a a + 1) / ε := by
      have := one_le_sqrtBarrier a a; positivity
    linarith
  have hwv_cont : ContinuousOn (fun x ↦ w x - v x) (Set.Icc a R) :=
    (((hu_cont.sub (continuousOn_const.mul (contDiff_sqrtBarrier a).continuous.continuousOn)).sub
      continuousOn_const).sub hv_cont).mono Icc_subset_Ici_self
  rcases isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, haR⟩ hwv_cont with ⟨z₀, hz₀, hz₀_max⟩
  refine ⟨z₀, hz₀.1, fun x hx ↦ ?_⟩
  by_cases hxR : x ≤ R
  · exact hz₀_max ⟨hx, hxR⟩
  · push Not at hxR
    have ha_le_z₀ : w a - v a ≤ w z₀ - v z₀ := hz₀_max ⟨le_rfl, haR⟩
    have hbar_x : R - a < sqrtBarrier a x := lt_of_lt_of_le (by linarith) (sub_le_sqrtBarrier a x)
    have hmul : ε * (R - a) < ε * sqrtBarrier a x := mul_lt_mul_of_pos_left hbar_x hε
    have hsubR : R - a = (2 * Bu + 2 * Bv + ε * sqrtBarrier a a + 1) / ε := by linarith [hR_def]
    have heq : ε * (R - a) = 2 * Bu + 2 * Bv + ε * sqrtBarrier a a + 1 := by
      rw [hsubR, mul_div_cancel₀ _ (ne_of_gt hε)]
    dsimp only [w] at ha_le_z₀ ⊢
    linarith [(abs_le.mp (hBu_le x hx)).2, (abs_le.mp (hBv_le x hx)).1,
      (abs_le.mp (hBu_le a le_rfl)).1, (abs_le.mp (hBv_le a le_rfl)).2]

private lemma le_on_Ici_of_barrier_at_left {lam a : ℝ} {H : ℝ → ℝ → ℝ} {u v : ℝ → ℝ}
    (hlam : 0 < lam) (hH : IsRegularHamiltonian1D H)
    (hu_cont : ContinuousOn u (Set.Ici a)) (hv_cont : ContinuousOn v (Set.Ici a))
    (hu_bdd : IsBoundedOn (Set.Ici a) u) (hv_bdd : IsBoundedOn (Set.Ici a) v)
    (hu : IsViscositySubsolOn lam H (Set.Ioi a) u)
    (hv : IsViscositySupersolOn lam H (Set.Ioi a) v)
    (hleft : ∀ (M ε : ℝ), 0 ≤ M → 0 < ε →
      (∀ x p q : ℝ, |H x p - H x q| ≤ M * |p - q|) →
      (∀ y ∈ Set.Ici a, (u y - ε * sqrtBarrier a y - M * ε / lam) - v y ≤
        (u a - ε * sqrtBarrier a a - M * ε / lam) - v a) →
      (u a - ε * sqrtBarrier a a - M * ε / lam) - v a ≤ 0) :
    ∀ x ≥ a, u x ≤ v x := by
  rcases isRegularHamiltonian1D_iff.mp hH with ⟨L, M, ω, hL, hM, hωc, hωm, hω0, hH_bound⟩
  have hH' : IsRegularHamiltonian1D H :=
    isRegularHamiltonian1D_iff.mpr ⟨L, M, ω, hL, hM, hωc, hωm, hω0, hH_bound⟩
  have hH_lip : ∀ x p q : ℝ, |H x p - H x q| ≤ M * |p - q| := fun x p q ↦ by
    simpa [hω0] using hH_bound x x p q
  intro x hx; by_contra! hgt
  set gap := u x - v x
  set K_pos := sqrtBarrier a x + M / lam with hK_def
  have hK_pos : 0 < K_pos := by have := one_le_sqrtBarrier a x; positivity
  set ε := gap / (2 * K_pos) with hε_def
  have hε : 0 < ε := by positivity
  let w : ℝ → ℝ := fun y ↦ u y - ε * sqrtBarrier a y - M * ε / lam
  have hw_sub := isViscositySubsolOn_sub_sqrtBarrier (a := a) hlam hε hH_lip hM hu
  rcases exists_max_Ici_sub_sqrtBarrier hε hu_cont hv_cont hu_bdd hv_bdd with ⟨z₀, hz₀, hz₀_max⟩
  have hz₀_nonpos : w z₀ - v z₀ ≤ 0 := by
    by_cases hza : z₀ = a
    · subst hza; exact hleft M ε hM hε hH_lip hz₀_max
    · exact interior_max_le_zero hlam hH' (lt_of_le_of_ne hz₀ (Ne.symm hza)) (lt_add_one z₀)
        (hw_sub.mono_open (fun y hy ↦ hy.1) isOpen_Ioo)
        (hv.mono_open (fun y hy ↦ hy.1) isOpen_Ioo)
        (fun y hy ↦ hz₀_max y (le_of_lt hy.1))
  have hwx : (u x - ε * sqrtBarrier a x - M * ε / lam) - v x ≤ 0 :=
    (hz₀_max x hx).trans hz₀_nonpos
  have hpen_eq : ε * sqrtBarrier a x + M * ε / lam = gap / 2 := by
    calc ε * sqrtBarrier a x + M * ε / lam
        = ε * K_pos := by rw [hK_def]; ring
      _ = gap / 2 := by rw [hε_def]; field_simp
  linarith

/-- **Dirichlet Comparison Principle on `[a, ∞)`**: if `0 < lam`, `H` is a regular 1D Hamiltonian,
`u` and `v` are bounded and continuous on `Set.Ici a`, `u` is a viscosity subsolution and `v` is a
viscosity supersolution on `Set.Ioi a`, and `u a ≤ v a`, then `u x ≤ v x` for all `x ≥ a`. -/
theorem comparison_Ici_of_le {lam a : ℝ} {H : ℝ → ℝ → ℝ} {u v : ℝ → ℝ}
    (hlam : 0 < lam) (hH : IsRegularHamiltonian1D H)
    (hu_cont : ContinuousOn u (Set.Ici a)) (hv_cont : ContinuousOn v (Set.Ici a))
    (hu_bdd : IsBoundedOn (Set.Ici a) u) (hv_bdd : IsBoundedOn (Set.Ici a) v)
    (hu : IsViscositySubsolOn lam H (Set.Ioi a) u)
    (hv : IsViscositySupersolOn lam H (Set.Ioi a) v) (hbd : u a ≤ v a) :
    ∀ x ≥ a, u x ≤ v x :=
  le_on_Ici_of_barrier_at_left hlam hH hu_cont hv_cont hu_bdd hv_bdd hu hv
    fun M ε hM hε _ _ ↦ by
      have h1 := one_le_sqrtBarrier a a
      have h2 : 0 ≤ M * ε / lam := by positivity
      nlinarith

/-- One-sided quantitative boundary comparison on `[a, ∞)`: `u x - v x ≤ max 0 (u a - v a)`. -/
theorem sub_le_max_zero_sub_Ici {lam a : ℝ} {H : ℝ → ℝ → ℝ} {u v : ℝ → ℝ}
    (hlam : 0 < lam) (hH : IsRegularHamiltonian1D H)
    (hu_cont : ContinuousOn u (Set.Ici a)) (hv_cont : ContinuousOn v (Set.Ici a))
    (hu_bdd : IsBoundedOn (Set.Ici a) u) (hv_bdd : IsBoundedOn (Set.Ici a) v)
    (hu : IsViscositySubsolOn lam H (Set.Ioi a) u)
    (hv : IsViscositySupersolOn lam H (Set.Ioi a) v) :
    ∀ x ≥ a, u x - v x ≤ max 0 (u a - v a) := by
  set C := max 0 (u a - v a)
  have hle := comparison_Ici_of_le hlam hH hu_cont (hv_cont.add continuousOn_const)
    hu_bdd (hv_bdd.add_const C) hu (hv.add_const (le_of_lt hlam) (le_max_left _ _))
    (by change u a ≤ v a + C; linarith [le_max_right 0 (u a - v a)])
  intro x hx; have hx_le : u x ≤ v x + C := hle x hx; linarith

/-- Quantitative boundary Lipschitz stability for viscosity solutions on `[a, ∞)`:
`|u₁ x - u₂ x| ≤ |u₁ a - u₂ a|` for all `x ≥ a`. -/
theorem abs_sub_le_abs_sub_Ici {lam a : ℝ} {H : ℝ → ℝ → ℝ} {u₁ u₂ : ℝ → ℝ}
    (hlam : 0 < lam) (hH : IsRegularHamiltonian1D H)
    (hu₁_cont : ContinuousOn u₁ (Set.Ici a)) (hu₂_cont : ContinuousOn u₂ (Set.Ici a))
    (hu₁_bdd : IsBoundedOn (Set.Ici a) u₁) (hu₂_bdd : IsBoundedOn (Set.Ici a) u₂)
    (hu₁ : IsViscositySolOn lam H (Set.Ioi a) u₁)
    (hu₂ : IsViscositySolOn lam H (Set.Ioi a) u₂) :
    ∀ x ≥ a, |u₁ x - u₂ x| ≤ |u₁ a - u₂ a| := fun x hx ↦ by
  rw [abs_le]
  have h1 := sub_le_max_zero_sub_Ici hlam hH hu₁_cont hu₂_cont hu₁_bdd hu₂_bdd
    (isViscositySolOn_iff.mp hu₁).1 (isViscositySolOn_iff.mp hu₂).2 x hx
  have h2 := sub_le_max_zero_sub_Ici hlam hH hu₂_cont hu₁_cont hu₂_bdd hu₁_bdd
    (isViscositySolOn_iff.mp hu₂).1 (isViscositySolOn_iff.mp hu₁).2 x hx
  have hm1 : max 0 (u₁ a - u₂ a) ≤ |u₁ a - u₂ a| := max_le (abs_nonneg _) (le_abs_self _)
  have hm2 : max 0 (u₂ a - u₁ a) ≤ |u₁ a - u₂ a| := by
    rw [abs_sub_comm]; exact max_le (abs_nonneg _) (le_abs_self _)
  exact ⟨by linarith, by linarith⟩

/-- Dirichlet uniqueness for bounded continuous viscosity solutions on `[a, ∞)`. -/
theorem eqOn_Ici_of_isViscositySolOn {lam a : ℝ} {H : ℝ → ℝ → ℝ} {u₁ u₂ : ℝ → ℝ}
    (hlam : 0 < lam) (hH : IsRegularHamiltonian1D H)
    (hu₁_cont : ContinuousOn u₁ (Set.Ici a)) (hu₂_cont : ContinuousOn u₂ (Set.Ici a))
    (hu₁_bdd : IsBoundedOn (Set.Ici a) u₁) (hu₂_bdd : IsBoundedOn (Set.Ici a) u₂)
    (hu₁ : IsViscositySolOn lam H (Set.Ioi a) u₁)
    (hu₂ : IsViscositySolOn lam H (Set.Ioi a) u₂) (hbd : u₁ a = u₂ a) :
    Set.EqOn u₁ u₂ (Set.Ici a) := fun x hx ↦ by
  have h := abs_sub_le_abs_sub_Ici hlam hH hu₁_cont hu₂_cont hu₁_bdd hu₂_bdd hu₁ hu₂ x hx
  rw [hbd, sub_self, abs_zero] at h; exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

private lemma preimage_neg_Iic (b : ℝ) : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic b = Set.Ici (-b) := by
  ext x; simp

private lemma preimage_neg_Iio (b : ℝ) : (fun x : ℝ ↦ -x) ⁻¹' Set.Iio b = Set.Ioi (-b) := by
  ext x; simp

private lemma continuousOn_reflect_Ici {b : ℝ} {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Iic b)) :
    ContinuousOn (fun x ↦ u (-x)) (Set.Ici (-b)) :=
  hu.comp continuous_neg.continuousOn fun x (hx : -b ≤ x) ↦ (by linarith : -x ≤ b)

private lemma isBoundedOn_reflect_Ici {b : ℝ} {u : ℝ → ℝ} (hu : IsBoundedOn (Set.Iic b) u) :
    IsBoundedOn (Set.Ici (-b)) (fun x ↦ u (-x)) := by
  have h := hu.reflect; rwa [preimage_neg_Iic] at h

/-- **Dirichlet Comparison Principle on `(-∞, b]`** via spatial reflection. -/
theorem comparison_Iic_of_le {lam b : ℝ} {H : ℝ → ℝ → ℝ} {u v : ℝ → ℝ}
    (hlam : 0 < lam) (hH : IsRegularHamiltonian1D H)
    (hu_cont : ContinuousOn u (Set.Iic b)) (hv_cont : ContinuousOn v (Set.Iic b))
    (hu_bdd : IsBoundedOn (Set.Iic b) u) (hv_bdd : IsBoundedOn (Set.Iic b) v)
    (hu : IsViscositySubsolOn lam H (Set.Iio b) u)
    (hv : IsViscositySupersolOn lam H (Set.Iio b) v) (hbd : u b ≤ v b) :
    ∀ x ≤ b, u x ≤ v x := by
  have hu_r := hu.reflect; rw [preimage_neg_Iio] at hu_r
  have hv_r := hv.reflect; rw [preimage_neg_Iio] at hv_r
  have hcomp := comparison_Ici_of_le hlam hH.reflect (continuousOn_reflect_Ici hu_cont)
    (continuousOn_reflect_Ici hv_cont) (isBoundedOn_reflect_Ici hu_bdd)
    (isBoundedOn_reflect_Ici hv_bdd) hu_r hv_r (by simpa using hbd)
  exact fun x hx ↦ by simpa using hcomp (-x) (neg_le_neg hx)

/-- Quantitative boundary Lipschitz stability for viscosity solutions on `(-∞, b]`. -/
theorem abs_sub_le_abs_sub_Iic {lam b : ℝ} {H : ℝ → ℝ → ℝ} {u₁ u₂ : ℝ → ℝ}
    (hlam : 0 < lam) (hH : IsRegularHamiltonian1D H)
    (hu₁_cont : ContinuousOn u₁ (Set.Iic b)) (hu₂_cont : ContinuousOn u₂ (Set.Iic b))
    (hu₁_bdd : IsBoundedOn (Set.Iic b) u₁) (hu₂_bdd : IsBoundedOn (Set.Iic b) u₂)
    (hu₁ : IsViscositySolOn lam H (Set.Iio b) u₁)
    (hu₂ : IsViscositySolOn lam H (Set.Iio b) u₂) :
    ∀ x ≤ b, |u₁ x - u₂ x| ≤ |u₁ b - u₂ b| := by
  have hu₁_r := hu₁.reflect; rw [preimage_neg_Iio] at hu₁_r
  have hu₂_r := hu₂.reflect; rw [preimage_neg_Iio] at hu₂_r
  have h := abs_sub_le_abs_sub_Ici hlam hH.reflect (continuousOn_reflect_Ici hu₁_cont)
    (continuousOn_reflect_Ici hu₂_cont) (isBoundedOn_reflect_Ici hu₁_bdd)
    (isBoundedOn_reflect_Ici hu₂_bdd) hu₁_r hu₂_r
  exact fun x hx ↦ by simpa using h (-x) (neg_le_neg hx)

/-- Dirichlet uniqueness for bounded continuous viscosity solutions on `(-∞, b]`. -/
theorem eqOn_Iic_of_isViscositySolOn {lam b : ℝ} {H : ℝ → ℝ → ℝ} {u₁ u₂ : ℝ → ℝ}
    (hlam : 0 < lam) (hH : IsRegularHamiltonian1D H)
    (hu₁_cont : ContinuousOn u₁ (Set.Iic b)) (hu₂_cont : ContinuousOn u₂ (Set.Iic b))
    (hu₁_bdd : IsBoundedOn (Set.Iic b) u₁) (hu₂_bdd : IsBoundedOn (Set.Iic b) u₂)
    (hu₁ : IsViscositySolOn lam H (Set.Iio b) u₁)
    (hu₂ : IsViscositySolOn lam H (Set.Iio b) u₂) (hbd : u₁ b = u₂ b) :
    Set.EqOn u₁ u₂ (Set.Iic b) := fun x hx ↦ by
  have h := abs_sub_le_abs_sub_Iic hlam hH hu₁_cont hu₂_cont hu₁_bdd hu₂_bdd hu₁ hu₂ x hx
  rw [hbd, sub_self, abs_zero] at h; exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-! ### Section 2: Soner's 1D State-Constraint Comparison Principles -/

private lemma sq_diff_tendsto_zero' {xn yn : ℕ → ℝ} {C : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, (((n : ℝ) + 1) * (xn n - yn n) - 1) ^ 2 ≤ C) :
    Tendsto (fun n : ℕ ↦ (xn n - yn n) ^ 2) atTop (𝓝 0) := by
  have hev : ∀ᶠ n : ℕ in atTop, (xn n - yn n) ^ 2 ≤ 2 * (max C 0 + 1) / ((n : ℝ) + 1) ^ 2 := by
    filter_upwards [h] with n hn
    have h1 : (((n : ℝ) + 1) * (xn n - yn n)) ^ 2 ≤ 2 * (max C 0 + 1) := by
      have hz := sq_nonneg ((((n : ℝ) + 1) * (xn n - yn n)) - 2)
      linarith [hn.trans (le_max_left C 0)]
    rw [mul_pow] at h1; exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) hev ?_
  simpa using tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

private lemma abs_tendsto_zero_of_sq' {f : ℕ → ℝ} (h : Tendsto (fun n ↦ f n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ |f n|) atTop (𝓝 0) := by
  have ht := (Continuous.tendsto Real.continuous_sqrt 0).comp h
  rw [Real.sqrt_zero] at ht; exact ht.congr fun _ ↦ Real.sqrt_sq_eq_abs _

private lemma tendsto_of_abs_sub_tendsto_zero' {x : ℕ → ℝ} {x₀ : ℝ}
    (h : Tendsto (fun n ↦ |x n - x₀|) atTop (𝓝 0)) : Tendsto x atTop (𝓝 x₀) :=
  Metric.tendsto_atTop.mpr fun ε hε ↦ by
    rcases Metric.tendsto_atTop.mp h ε hε with ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn⟩

private lemma uniform_diff_tendsto_zero' {v : ℝ → ℝ} {K : Set ℝ} {xn yn : ℕ → ℝ}
    (hK : IsCompact K) (hv : ContinuousOn v K) (hxn : ∀ n, xn n ∈ K) (hyn : ∀ n, yn n ∈ K)
    (hdiff : Tendsto (fun n ↦ |xn n - yn n|) atTop (𝓝 0)) :
    Tendsto (fun n ↦ |v (xn n) - v (yn n)|) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  rcases Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hv) ε hε
    with ⟨δ, hδ, huc⟩
  rcases Metric.tendsto_atTop.mp hdiff δ hδ with ⟨N, hN⟩
  exact ⟨N, fun n hn ↦ by
    simpa [Real.dist_eq] using huc (xn n) (hxn n) (yn n) (hyn n)
      (by simpa [Real.dist_eq] using hN n hn)⟩

/-- **Soner's 1D State-Constraint Comparison Principle on `[a, ∞)`**: if `0 < lam`, `H` is a
regular 1D Hamiltonian, `u` is bounded continuous on `Set.Ici a` and a viscosity subsolution on
`Set.Ioi a`, and `v` is bounded on `Set.Ici a` and a viscosity supersolution on the closed half-line
`Set.Ici a` (up to `a`), then `u x ≤ v x` for all `x ≥ a` with no boundary ordering assumption. -/
theorem stateConstraint_comparison_Ici {lam a : ℝ} {H : ℝ → ℝ → ℝ} {u v : ℝ → ℝ}
    (hlam : 0 < lam) (hH : IsRegularHamiltonian1D H)
    (hu_cont : ContinuousOn u (Set.Ici a)) (hu_bdd : IsBoundedOn (Set.Ici a) u)
    (hv_bdd : IsBoundedOn (Set.Ici a) v)
    (hu : IsViscositySubsolOn lam H (Set.Ioi a) u)
    (hv : IsViscositySupersolOn lam H (Set.Ici a) v) :
    ∀ x ≥ a, u x ≤ v x := by
  have hv_open := hv.mono_open Ioi_subset_Ici_self isOpen_Ioi
  rcases isRegularHamiltonian1D_iff.mp hH with ⟨L, M, ω, hL, hM, hωc, hωm, hω0, hH_bound⟩
  have hH' := isRegularHamiltonian1D_iff.mpr ⟨L, M, ω, hL, hM, hωc, hωm, hω0, hH_bound⟩
  refine le_on_Ici_of_barrier_at_left hlam hH' hu_cont hv.continuousOn hu_bdd hv_bdd hu hv_open
    fun M' ε hM' hε hH_lip' hmax_at_a ↦ ?_
  let w : ℝ → ℝ := fun y ↦ u y - ε * sqrtBarrier a y - M' * ε / lam
  have hw_cont : ContinuousOn w (Set.Ici a) :=
    (hu_cont.sub (continuousOn_const.mul (contDiff_sqrtBarrier a).continuous.continuousOn)).sub
      continuousOn_const
  have hw_sub := isViscositySubsolOn_sub_sqrtBarrier (a := a) hlam hε hH_lip' hM' hu
  by_contra! hpos; set A₀ := w a - v a; let K := Set.Icc a (a + 1)
  have hK_comp : IsCompact (K ×ˢ K) := isCompact_Icc.prod isCompact_Icc
  have hK_ne : (K ×ˢ K).Nonempty :=
    ⟨(a, a), ⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
  have hwv_cont : ContinuousOn (fun q : ℝ × ℝ ↦ w q.1 - v q.2) (K ×ˢ K) :=
    ((hw_cont.mono Icc_subset_Ici_self).comp continuous_fst.continuousOn
      (fun _ (hq : _ ∈ K ×ˢ K) ↦ hq.1)).sub
      ((hv.continuousOn.mono Icc_subset_Ici_self).comp continuous_snd.continuousOn
        (fun _ (hq : _ ∈ K ×ˢ K) ↦ hq.2))
  rcases hK_comp.exists_isMaxOn hK_ne hwv_cont with ⟨p_top, _, hp_top⟩
  set C_wv := w p_top.1 - v p_top.2
  have hΦ_ex : ∀ n : ℕ, ∃ q ∈ K ×ˢ K, IsMaxOn (fun r : ℝ × ℝ ↦ w r.1 - v r.2 -
      (((n : ℝ) + 1) * (r.1 - r.2) - 1) ^ 2 - (r.2 - a) ^ 2) (K ×ˢ K) q :=
    fun n ↦ hK_comp.exists_isMaxOn hK_ne <|
      (hwv_cont.sub (((continuous_const.mul (continuous_fst.sub continuous_snd)).sub
        continuous_const).pow 2).continuousOn).sub
        ((continuous_snd.sub continuous_const).pow 2).continuousOn
  choose q hq_mem hq_max using hΦ_ex
  let xn : ℕ → ℝ := fun n ↦ (q n).1; let yn : ℕ → ℝ := fun n ↦ (q n).2
  have hbase : ∀ n : ℕ, w (a + 1 / ((n : ℝ) + 1)) - v a ≤
      w (xn n) - v (yn n) - (((n : ℝ) + 1) * (xn n - yn n) - 1) ^ 2 - (yn n - a) ^ 2 := fun n ↦ by
    have h1n : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h0n : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    have h := hq_max n (show (a + 1 / ((n : ℝ) + 1), a) ∈ K ×ˢ K from
      ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, by linarith⟩⟩)
    change w (a + 1 / ((n : ℝ) + 1)) - v a -
        (((n : ℝ) + 1) * (a + 1 / ((n : ℝ) + 1) - a) - 1) ^ 2 - (a - a) ^ 2 ≤ _ at h
    have hzero : ((n : ℝ) + 1) * (a + 1 / ((n : ℝ) + 1) - a) - 1 = 0 := by
      rw [add_sub_cancel_left]; field_simp; ring
    rw [hzero] at h; linarith
  have hwa_tend : Tendsto (fun n : ℕ ↦ w (a + 1 / ((n : ℝ) + 1)) - v a) atTop (𝓝 A₀) := by
    have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht : Tendsto (fun n : ℕ ↦ a + 1 / ((n : ℝ) + 1)) atTop (𝓝[Set.Ici a] a) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add hdiv,
        Eventually.of_forall fun n ↦ by
          have h0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
          change a ≤ a + 1 / ((n : ℝ) + 1); linarith⟩
    exact ((hw_cont.continuousWithinAt le_rfl).tendsto.comp ht).sub_const (v a)
  have hdiff_tend : Tendsto (fun n : ℕ ↦ |xn n - yn n|) atTop (𝓝 0) := by
    refine abs_tendsto_zero_of_sq' (sq_diff_tendsto_zero' (C := C_wv - A₀ + 2) ?_)
    filter_upwards [(hwa_tend.eventually (Ioi_mem_nhds (by linarith : A₀ - 1 < A₀))).mono
      fun _ h ↦ le_of_lt h] with n hn
    have htop : w (xn n) - v (yn n) ≤ C_wv := hp_top (hq_mem n)
    linarith [hbase n, sq_nonneg (yn n - a)]
  have hv_diff_tend := uniform_diff_tendsto_zero' isCompact_Icc
    (hv.continuousOn.mono Icc_subset_Ici_self)
    (fun n ↦ (hq_mem n).1) (fun n ↦ (hq_mem n).2) hdiff_tend
  have hpen_le : ∀ n : ℕ, (((n : ℝ) + 1) * (xn n - yn n) - 1) ^ 2 + (yn n - a) ^ 2 ≤
      |v (xn n) - v (yn n)| + (A₀ - (w (a + 1 / ((n : ℝ) + 1)) - v a)) := fun n ↦ by
    have h1 := hmax_at_a (xn n) (hq_mem n).1.1
    have h2 : (u (xn n) - ε * sqrtBarrier a (xn n) - M' * ε / lam) - v (xn n) =
        w (xn n) - v (xn n) := rfl
    have h3 : (u a - ε * sqrtBarrier a a - M' * ε / lam) - v a = A₀ := rfl
    linarith [hbase n, le_abs_self (v (xn n) - v (yn n))]
  have hrhs_zero : Tendsto (fun n : ℕ ↦
      |v (xn n) - v (yn n)| + (A₀ - (w (a + 1 / ((n : ℝ) + 1)) - v a))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ ↦ A₀ - (w (a + 1 / ((n : ℝ) + 1)) - v a)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := A₀)).sub hwa_tend
    simpa using hv_diff_tend.add hsub
  have hpen1_tend : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) * (xn n - yn n) - 1) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun n ↦ by linarith [hpen_le n, sq_nonneg (yn n - a)]) hrhs_zero
  have hy_a_tend : Tendsto (fun n : ℕ ↦ |yn n - a|) atTop (𝓝 0) :=
    abs_tendsto_zero_of_sq' <| squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun n ↦ by linarith [hpen_le n, sq_nonneg (((n : ℝ) + 1) * (xn n - yn n) - 1)]) hrhs_zero
  have hy_tend := tendsto_of_abs_sub_tendsto_zero' hy_a_tend
  have hx_tend : Tendsto xn atTop (𝓝 a) := by
    have hsub := (tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using hdiff_tend)).add hy_tend
    rw [zero_add] at hsub; exact hsub.congr fun _ ↦ by ring
  have hpen_abs := abs_tendsto_zero_of_sq' hpen1_tend
  have hαd_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (xn n - yn n)) atTop (𝓝 1) :=
    tendsto_of_abs_sub_tendsto_zero' (x := fun n ↦ ((n : ℝ) + 1) * (xn n - yn n)) hpen_abs
  have hev_ineq : ∀ᶠ n in atTop, lam * (w (xn n) - v (yn n)) ≤
      L * (2 * ((n : ℝ) + 1) * (xn n - yn n) * |((n : ℝ) + 1) * (xn n - yn n) - 1| +
        2 * |xn n - yn n| * |yn n - a|) + 2 * M * |yn n - a| + ω |xn n - yn n| := by
    filter_upwards [hαd_tend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hx_tend.eventually (Iio_mem_nhds (by linarith : a < a + 1)),
      hy_tend.eventually (Iio_mem_nhds (by linarith : a < a + 1))] with n hn_pos hxn_lt hyn_lt
    set α : ℝ := (n : ℝ) + 1; have hα_pos : 0 < α := by positivity
    have hx_gt_y : yn n < xn n := by
      linarith [pos_of_mul_pos_right (by linarith : 0 < α * (xn n - yn n)) (le_of_lt hα_pos)]
    have hxn_mem : xn n ∈ Set.Ioi a := lt_of_le_of_lt (hq_mem n).2.1 hx_gt_y
    let φ₁ : ℝ → ℝ := fun x ↦ v (yn n) + (α * (x - yn n) - 1) ^ 2 + (yn n - a) ^ 2
    let φ₂ : ℝ → ℝ := fun y ↦ w (xn n) - (α * (xn n - y) - 1) ^ 2 - (y - a) ^ 2
    have hφ₁ : ContDiff ℝ 1 φ₁ :=
      (contDiff_const.add (((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub
        contDiff_const).pow 2)).add contDiff_const
    have hφ₂ : ContDiff ℝ 1 φ₂ :=
      (contDiff_const.sub (((contDiff_const.mul (contDiff_const.sub contDiff_id)).sub
        contDiff_const).pow 2)).sub ((contDiff_id.sub contDiff_const).pow 2)
    have hmax₁ : IsLocalMaxOn (fun x ↦ w x - φ₁ x) (Set.Ioi a) (xn n) := by
      filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds hxn_mem hxn_lt)] with x hxK
      have h := hq_max n (show (x, yn n) ∈ K ×ˢ K from ⟨hxK, (hq_mem n).2⟩)
      change _ ≤ _ at h; dsimp only [φ₁, xn, yn, α] at h ⊢; linarith
    have hmin₂ : IsLocalMinOn (fun y ↦ v y - φ₂ y) (Set.Ici a) (yn n) := by
      have hIcc : Set.Icc a (a + 1) ∈ 𝓝[Set.Ici a] (yn n) :=
        mem_nhdsWithin.mpr ⟨Set.Iio (a + 1), isOpen_Iio, hyn_lt,
          fun y hy ↦ ⟨hy.2, le_of_lt hy.1⟩⟩
      filter_upwards [hIcc] with y hyK
      have h := hq_max n (show (xn n, y) ∈ K ×ˢ K from ⟨(hq_mem n).1, hyK⟩)
      change _ ≤ _ at h; dsimp only [φ₂, xn, yn, α] at h ⊢; linarith
    have hdφ₁ : deriv φ₁ (xn n) = 2 * α * (α * (xn n - yn n) - 1) := by
      have hd1 : HasDerivAt (fun x ↦ α * (x - yn n) - 1) (α * 1) (xn n) :=
        (((hasDerivAt_id (xn n)).sub_const (yn n)).const_mul α).sub_const 1
      have hdφ₁_at : HasDerivAt φ₁ (0 + (2 : ℕ) * (α * (xn n - yn n) - 1) ^ (2 - 1) * (α * 1))
          (xn n) :=
        ((hasDerivAt_const (xn n) (v (yn n))).add (hd1.pow 2)).add_const ((yn n - a) ^ 2)
      rw [hdφ₁_at.deriv]; ring
    have hdφ₂ : deriv φ₂ (yn n) = 2 * α * (α * (xn n - yn n) - 1) - 2 * (yn n - a) := by
      have hd1 : HasDerivAt (fun y ↦ α * (xn n - y) - 1) (α * (0 - 1)) (yn n) :=
        (((hasDerivAt_const (yn n) (xn n)).sub (hasDerivAt_id (yn n))).const_mul α).sub_const 1
      have hdφ₂_at : HasDerivAt φ₂
          ((0 - (2 : ℕ) * (α * (xn n - yn n) - 1) ^ (2 - 1) * (α * (0 - 1))) -
            (2 : ℕ) * (yn n - a) ^ (2 - 1) * 1) (yn n) :=
        ((hasDerivAt_const (yn n) (w (xn n))).sub (hd1.pow 2)).sub
          (((hasDerivAt_id (yn n)).sub_const a).pow 2)
      rw [hdφ₂_at.deriv]; ring
    have hsub_in := hw_sub.subsol_ineq hxn_mem hφ₁ hmax₁
    have hsup_in := hv.supersol_ineq (hq_mem n).2.1 hφ₂ hmin₂
    rw [hdφ₁] at hsub_in; rw [hdφ₂] at hsup_in
    set p_n := 2 * α * (α * (xn n - yn n) - 1)
    have hH_est := hH_bound (yn n) (xn n) (p_n - 2 * (yn n - a)) p_n
    have hpq_abs : |(p_n - 2 * (yn n - a)) - p_n| = 2 * |yn n - a| := by
      rw [show (p_n - 2 * (yn n - a)) - p_n = -(2 * (yn n - a)) by ring, abs_neg, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hpn_abs : |p_n| = 2 * α * |α * (xn n - yn n) - 1| := by
      dsimp only [p_n]; rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_pos hα_pos]
    have hpm_abs : |p_n - 2 * (yn n - a)| ≤ 2 * α * |α * (xn n - yn n) - 1| + 2 * |yn n - a| :=
      (abs_sub _ _).trans (by rw [hpn_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)])
    have hprod_le : |yn n - xn n| * |p_n - 2 * (yn n - a)| ≤
        2 * α * (xn n - yn n) * |α * (xn n - yn n) - 1| + 2 * |xn n - yn n| * |yn n - a| := by
      rw [abs_sub_comm (yn n) (xn n)]
      calc |xn n - yn n| * |p_n - 2 * (yn n - a)|
          ≤ |xn n - yn n| * (2 * α * |α * (xn n - yn n) - 1| + 2 * |yn n - a|) :=
            mul_le_mul_of_nonneg_left hpm_abs (abs_nonneg _)
        _ = 2 * α * (xn n - yn n) * |α * (xn n - yn n) - 1| + 2 * |xn n - yn n| * |yn n - a| := by
            rw [abs_of_nonneg (le_of_lt (sub_pos.mpr hx_gt_y))]; ring
    rw [hpq_abs, mul_assoc L, abs_sub_comm (yn n) (xn n)] at hH_est
    have hL_le := mul_le_mul_of_nonneg_left hprod_le hL; rw [abs_sub_comm (yn n) (xn n)] at hL_le
    linarith [(le_abs_self _).trans hH_est]
  have hlhs_tend : Tendsto (fun n : ℕ ↦ lam * (w (xn n) - v (yn n))) atTop (𝓝 (lam * A₀)) :=
    tendsto_const_nhds.mul (((hw_cont.continuousWithinAt le_rfl).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hx_tend, Eventually.of_forall fun n ↦ (hq_mem n).1.1⟩)).sub
      ((hv.continuousOn.continuousWithinAt le_rfl).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hy_tend, Eventually.of_forall fun n ↦ (hq_mem n).2.1⟩)))
  have hrhs_tend : Tendsto (fun n : ℕ ↦
      L * (2 * ((n : ℝ) + 1) * (xn n - yn n) * |((n : ℝ) + 1) * (xn n - yn n) - 1| +
        2 * |xn n - yn n| * |yn n - a|) + 2 * M * |yn n - a| + ω |xn n - yn n|)
      atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n : ℕ ↦
        2 * ((n : ℝ) + 1) * (xn n - yn n) * |((n : ℝ) + 1) * (xn n - yn n) - 1|) atTop (𝓝 0) := by
      simpa using ((hαd_tend.const_mul 2).mul hpen_abs).congr fun n ↦ by ring
    have ht2 : Tendsto (fun n : ℕ ↦ 2 * |xn n - yn n| * |yn n - a|) atTop (𝓝 0) := by
      simpa using ((hdiff_tend.const_mul 2).mul hy_a_tend)
    have hω_n : Tendsto (fun n : ℕ ↦ ω |xn n - yn n|) atTop (𝓝 0) := by
      rw [← hω0]
      exact (hωc.continuousWithinAt (le_refl (0 : ℝ))).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hdiff_tend, Eventually.of_forall fun _ ↦ abs_nonneg _⟩)
    simpa using ((((ht1.add ht2).const_mul L).add (hy_a_tend.const_mul (2 * M))).add hω_n)
  linarith [le_of_tendsto_of_tendsto hlhs_tend hrhs_tend hev_ineq, mul_pos hlam hpos]

/-- Dual **Soner's 1D State-Constraint Comparison Principle on `[a, ∞)`** (`u` subsolution up to
`a`). -/
theorem stateConstraint_comparison_Ici_subsol {lam a : ℝ} {H : ℝ → ℝ → ℝ} {u v : ℝ → ℝ}
    (hlam : 0 < lam) (hH : IsRegularHamiltonian1D H) (hu_bdd : IsBoundedOn (Set.Ici a) u)
    (hv_cont : ContinuousOn v (Set.Ici a)) (hv_bdd : IsBoundedOn (Set.Ici a) v)
    (hu : IsViscositySubsolOn lam H (Set.Ici a) u)
    (hv : IsViscositySupersolOn lam H (Set.Ioi a) v) : ∀ x ≥ a, u x ≤ v x := by
  have hu_dual : IsViscositySupersolOn lam (fun x p ↦ -H x (-p)) (Set.Ici a) (fun x ↦ -u x) := by
    rw [isViscositySupersolOn_iff]
    refine ⟨hu.continuousOn.neg, fun x₀ hx₀ φ hφ hmin ↦ ?_⟩
    have hmax : IsLocalMaxOn (fun x ↦ u x - (-φ x)) (Set.Ici a) x₀ := by
      filter_upwards [hmin] with x hx; have hx' : -u x₀ - φ x₀ ≤ -u x - φ x := hx; linarith
    have hineq := hu.subsol_ineq hx₀ hφ.neg hmax
    have hd : deriv (fun x ↦ -φ x) x₀ = -deriv φ x₀ := deriv.neg
    rw [hd] at hineq; change 0 ≤ lam * (-u x₀) + (-H x₀ (-deriv φ x₀)); linarith
  have hcomp := stateConstraint_comparison_Ici hlam hH.dual hv_cont.neg hv_bdd.neg hu_bdd.neg
    (isViscositySupersolOn_iff_subsol_dual.mp hv) hu_dual
  exact fun x hx ↦ by have h : -v x ≤ -u x := hcomp x hx; linarith

/-- **Soner's 1D State-Constraint Comparison Principle on `(-∞, b]`** (`v` supersolution up to
`b`). -/
theorem stateConstraint_comparison_Iic {lam b : ℝ} {H : ℝ → ℝ → ℝ} {u v : ℝ → ℝ}
    (hlam : 0 < lam) (hH : IsRegularHamiltonian1D H)
    (hu_cont : ContinuousOn u (Set.Iic b)) (hu_bdd : IsBoundedOn (Set.Iic b) u)
    (hv_bdd : IsBoundedOn (Set.Iic b) v) (hu : IsViscositySubsolOn lam H (Set.Iio b) u)
    (hv : IsViscositySupersolOn lam H (Set.Iic b) v) : ∀ x ≤ b, u x ≤ v x := by
  have hu_r := hu.reflect; rw [preimage_neg_Iio] at hu_r
  have hv_r := hv.reflect; rw [preimage_neg_Iic] at hv_r
  have hcomp := stateConstraint_comparison_Ici hlam hH.reflect (continuousOn_reflect_Ici hu_cont)
    (isBoundedOn_reflect_Ici hu_bdd) (isBoundedOn_reflect_Ici hv_bdd) hu_r hv_r
  exact fun x hx ↦ by simpa using hcomp (-x) (neg_le_neg hx)

/-- Dual **Soner's 1D State-Constraint Comparison Principle on `(-∞, b]`** (`u` subsolution up to
`b`). -/
theorem stateConstraint_comparison_Iic_subsol {lam b : ℝ} {H : ℝ → ℝ → ℝ} {u v : ℝ → ℝ}
    (hlam : 0 < lam) (hH : IsRegularHamiltonian1D H) (hu_bdd : IsBoundedOn (Set.Iic b) u)
    (hv_cont : ContinuousOn v (Set.Iic b)) (hv_bdd : IsBoundedOn (Set.Iic b) v)
    (hu : IsViscositySubsolOn lam H (Set.Iic b) u)
    (hv : IsViscositySupersolOn lam H (Set.Iio b) v) : ∀ x ≤ b, u x ≤ v x := by
  have hu_r := hu.reflect; rw [preimage_neg_Iic] at hu_r
  have hv_r := hv.reflect; rw [preimage_neg_Iio] at hv_r
  have hcomp := stateConstraint_comparison_Ici_subsol hlam hH.reflect
    (isBoundedOn_reflect_Ici hu_bdd) (continuousOn_reflect_Ici hv_cont)
    (isBoundedOn_reflect_Ici hv_bdd) hu_r hv_r
  exact fun x hx ↦ by simpa using hcomp (-x) (neg_le_neg hx)

/-! ### Section 3: Exit-Time Viscosity Boundary Conditions and Coupled Multi-Branch Comparison -/

/-- Viscosity subsolution of the 1D exit-time HJB boundary value problem on `[a, ∞)` with exit
cost `g`: `u` is a viscosity subsolution on `(a, ∞)`, continuous on `[a, ∞)`, and at `a` every
`C^1` test function `φ` for which `u - φ` attains a local maximum on `[a, ∞)` at `a` satisfies
`min (lam * u a + H a (deriv φ a)) (u a - g) ≤ 0`. -/
def IsExitViscositySubsolIci (lam : ℝ) (H : ℝ → ℝ → ℝ) (a g : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Set.Ici a) ∧ IsViscositySubsolOn lam H (Set.Ioi a) u ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → IsLocalMaxOn (fun x ↦ u x - φ x) (Set.Ici a) a →
      min (lam * u a + H a (deriv φ a)) (u a - g) ≤ 0

/-- Definitional unfolding of `IsExitViscositySubsolIci`. -/
theorem isExitViscositySubsolIci_def (lam : ℝ) (H : ℝ → ℝ → ℝ) (a g : ℝ) (u : ℝ → ℝ) :
    IsExitViscositySubsolIci lam H a g u =
      (ContinuousOn u (Set.Ici a) ∧ IsViscositySubsolOn lam H (Set.Ioi a) u ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → IsLocalMaxOn (fun x ↦ u x - φ x) (Set.Ici a) a →
          min (lam * u a + H a (deriv φ a)) (u a - g) ≤ 0) := by
  rw [IsExitViscositySubsolIci]

/-- Equivalence characterization of `IsExitViscositySubsolIci`. -/
@[grind =]
theorem isExitViscositySubsolIci_iff {lam : ℝ} {H : ℝ → ℝ → ℝ} {a g : ℝ} {u : ℝ → ℝ} :
    IsExitViscositySubsolIci lam H a g u ↔
      ContinuousOn u (Set.Ici a) ∧ IsViscositySubsolOn lam H (Set.Ioi a) u ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → IsLocalMaxOn (fun x ↦ u x - φ x) (Set.Ici a) a →
          min (lam * u a + H a (deriv φ a)) (u a - g) ≤ 0 := by
  rw [isExitViscositySubsolIci_def]

/-- Viscosity supersolution of the 1D exit-time HJB boundary value problem on `[a, ∞)` with exit
cost `g`: `v` is a viscosity supersolution on `(a, ∞)`, continuous on `[a, ∞)`, and at `a` every
`C^1` test function `φ` for which `v - φ` attains a local minimum on `[a, ∞)` at `a` satisfies
`0 ≤ max (lam * v a + H a (deriv φ a)) (v a - g)`. -/
def IsExitViscositySupersolIci (lam : ℝ) (H : ℝ → ℝ → ℝ) (a g : ℝ) (v : ℝ → ℝ) : Prop :=
  ContinuousOn v (Set.Ici a) ∧ IsViscositySupersolOn lam H (Set.Ioi a) v ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → IsLocalMinOn (fun x ↦ v x - φ x) (Set.Ici a) a →
      0 ≤ max (lam * v a + H a (deriv φ a)) (v a - g)

/-- Definitional unfolding of `IsExitViscositySupersolIci`. -/
theorem isExitViscositySupersolIci_def (lam : ℝ) (H : ℝ → ℝ → ℝ) (a g : ℝ) (v : ℝ → ℝ) :
    IsExitViscositySupersolIci lam H a g v =
      (ContinuousOn v (Set.Ici a) ∧ IsViscositySupersolOn lam H (Set.Ioi a) v ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → IsLocalMinOn (fun x ↦ v x - φ x) (Set.Ici a) a →
          0 ≤ max (lam * v a + H a (deriv φ a)) (v a - g)) := by
  rw [IsExitViscositySupersolIci]

/-- Equivalence characterization of `IsExitViscositySupersolIci`. -/
@[grind =]
theorem isExitViscositySupersolIci_iff {lam : ℝ} {H : ℝ → ℝ → ℝ} {a g : ℝ} {v : ℝ → ℝ} :
    IsExitViscositySupersolIci lam H a g v ↔
      ContinuousOn v (Set.Ici a) ∧ IsViscositySupersolOn lam H (Set.Ioi a) v ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → IsLocalMinOn (fun x ↦ v x - φ x) (Set.Ici a) a →
          0 ≤ max (lam * v a + H a (deriv φ a)) (v a - g) := by
  rw [isExitViscositySupersolIci_def]

/-- Viscosity solution of the 1D exit-time HJB boundary value problem on `[a, ∞)` with exit cost
`g`. -/
def IsExitViscositySolIci (lam : ℝ) (H : ℝ → ℝ → ℝ) (a g : ℝ) (u : ℝ → ℝ) : Prop :=
  IsExitViscositySubsolIci lam H a g u ∧ IsExitViscositySupersolIci lam H a g u

/-- Definitional unfolding of `IsExitViscositySolIci`. -/
theorem isExitViscositySolIci_def (lam : ℝ) (H : ℝ → ℝ → ℝ) (a g : ℝ) (u : ℝ → ℝ) :
    IsExitViscositySolIci lam H a g u =
      (IsExitViscositySubsolIci lam H a g u ∧ IsExitViscositySupersolIci lam H a g u) := by
  rw [IsExitViscositySolIci]

/-- Equivalence characterization of `IsExitViscositySolIci`. -/
@[simp, grind =]
theorem isExitViscositySolIci_iff {lam : ℝ} {H : ℝ → ℝ → ℝ} {a g : ℝ} {u : ℝ → ℝ} :
    IsExitViscositySolIci lam H a g u ↔
      IsExitViscositySubsolIci lam H a g u ∧ IsExitViscositySupersolIci lam H a g u := by
  rw [isExitViscositySolIci_def]

/-- Viscosity subsolution of the 1D exit-time HJB boundary value problem on `(-∞, b]` with exit
cost `g`. -/
def IsExitViscositySubsolIic (lam : ℝ) (H : ℝ → ℝ → ℝ) (b g : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Set.Iic b) ∧ IsViscositySubsolOn lam H (Set.Iio b) u ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → IsLocalMaxOn (fun x ↦ u x - φ x) (Set.Iic b) b →
      min (lam * u b + H b (deriv φ b)) (u b - g) ≤ 0

/-- Definitional unfolding of `IsExitViscositySubsolIic`. -/
theorem isExitViscositySubsolIic_def (lam : ℝ) (H : ℝ → ℝ → ℝ) (b g : ℝ) (u : ℝ → ℝ) :
    IsExitViscositySubsolIic lam H b g u =
      (ContinuousOn u (Set.Iic b) ∧ IsViscositySubsolOn lam H (Set.Iio b) u ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → IsLocalMaxOn (fun x ↦ u x - φ x) (Set.Iic b) b →
          min (lam * u b + H b (deriv φ b)) (u b - g) ≤ 0) := by
  rw [IsExitViscositySubsolIic]

/-- Equivalence characterization of `IsExitViscositySubsolIic`. -/
@[grind =]
theorem isExitViscositySubsolIic_iff {lam : ℝ} {H : ℝ → ℝ → ℝ} {b g : ℝ} {u : ℝ → ℝ} :
    IsExitViscositySubsolIic lam H b g u ↔
      ContinuousOn u (Set.Iic b) ∧ IsViscositySubsolOn lam H (Set.Iio b) u ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → IsLocalMaxOn (fun x ↦ u x - φ x) (Set.Iic b) b →
          min (lam * u b + H b (deriv φ b)) (u b - g) ≤ 0 := by
  rw [isExitViscositySubsolIic_def]

/-- Viscosity supersolution of the 1D exit-time HJB boundary value problem on `(-∞, b]` with exit
cost `g`. -/
def IsExitViscositySupersolIic (lam : ℝ) (H : ℝ → ℝ → ℝ) (b g : ℝ) (v : ℝ → ℝ) : Prop :=
  ContinuousOn v (Set.Iic b) ∧ IsViscositySupersolOn lam H (Set.Iio b) v ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → IsLocalMinOn (fun x ↦ v x - φ x) (Set.Iic b) b →
      0 ≤ max (lam * v b + H b (deriv φ b)) (v b - g)

/-- Definitional unfolding of `IsExitViscositySupersolIic`. -/
theorem isExitViscositySupersolIic_def (lam : ℝ) (H : ℝ → ℝ → ℝ) (b g : ℝ) (v : ℝ → ℝ) :
    IsExitViscositySupersolIic lam H b g v =
      (ContinuousOn v (Set.Iic b) ∧ IsViscositySupersolOn lam H (Set.Iio b) v ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → IsLocalMinOn (fun x ↦ v x - φ x) (Set.Iic b) b →
          0 ≤ max (lam * v b + H b (deriv φ b)) (v b - g)) := by
  rw [IsExitViscositySupersolIic]

/-- Equivalence characterization of `IsExitViscositySupersolIic`. -/
@[grind =]
theorem isExitViscositySupersolIic_iff {lam : ℝ} {H : ℝ → ℝ → ℝ} {b g : ℝ} {v : ℝ → ℝ} :
    IsExitViscositySupersolIic lam H b g v ↔
      ContinuousOn v (Set.Iic b) ∧ IsViscositySupersolOn lam H (Set.Iio b) v ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → IsLocalMinOn (fun x ↦ v x - φ x) (Set.Iic b) b →
          0 ≤ max (lam * v b + H b (deriv φ b)) (v b - g) := by
  rw [isExitViscositySupersolIic_def]

/-- Viscosity solution of the 1D exit-time HJB boundary value problem on `(-∞, b]` with exit
cost `g`. -/
def IsExitViscositySolIic (lam : ℝ) (H : ℝ → ℝ → ℝ) (b g : ℝ) (u : ℝ → ℝ) : Prop :=
  IsExitViscositySubsolIic lam H b g u ∧ IsExitViscositySupersolIic lam H b g u

/-- Definitional unfolding of `IsExitViscositySolIic`. -/
theorem isExitViscositySolIic_def (lam : ℝ) (H : ℝ → ℝ → ℝ) (b g : ℝ) (u : ℝ → ℝ) :
    IsExitViscositySolIic lam H b g u =
      (IsExitViscositySubsolIic lam H b g u ∧ IsExitViscositySupersolIic lam H b g u) := by
  rw [IsExitViscositySolIic]

/-- Equivalence characterization of `IsExitViscositySolIic`. -/
@[simp, grind =]
theorem isExitViscositySolIic_iff {lam : ℝ} {H : ℝ → ℝ → ℝ} {b g : ℝ} {u : ℝ → ℝ} :
    IsExitViscositySolIic lam H b g u ↔
      IsExitViscositySubsolIic lam H b g u ∧ IsExitViscositySupersolIic lam H b g u := by
  rw [isExitViscositySolIic_def]

private lemma exit_sub_reflect {lam b g : ℝ} {H : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hu : IsExitViscositySubsolIic lam H b g u) :
    IsExitViscositySubsolIci lam (fun x p ↦ H (-x) (-p)) (-b) g (fun x ↦ u (-x)) := by
  rcases hu with ⟨huc, hu_int, hu_bd⟩
  have hu_r := hu_int.reflect; rw [preimage_neg_Iio] at hu_r
  refine ⟨continuousOn_reflect_Ici huc, hu_r, fun φ hφ hmax ↦ ?_⟩
  let ψ : ℝ → ℝ := fun y ↦ φ (-y); have hψ : ContDiff ℝ 1 ψ := hφ.comp contDiff_neg
  have hmax_b : IsLocalMaxOn (fun y ↦ u y - ψ y) (Set.Iic b) b := by
    have ht : Tendsto (fun y : ℝ ↦ -y) (𝓝 b) (𝓝 (-b)) := continuous_neg.tendsto b
    filter_upwards [nhdsWithin_le_nhds (ht.eventually (eventually_nhdsWithin_iff.mp hmax)),
      self_mem_nhdsWithin] with y hy (hyb : y ≤ b)
    simpa [ψ] using hy (show -b ≤ -y by linarith)
  have hdφ : HasDerivAt φ (deriv φ (-b)) (-b) :=
    (hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hdψ : HasDerivAt ψ (deriv φ (-b) * -1) b := hdφ.comp b (hasDerivAt_neg b)
  have hineq := hu_bd ψ hψ hmax_b
  rw [show deriv ψ b = -deriv φ (-b) by simpa using hdψ.deriv] at hineq
  simpa using hineq

private lemma exit_sup_reflect {lam b g : ℝ} {H : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hv : IsExitViscositySupersolIic lam H b g v) :
    IsExitViscositySupersolIci lam (fun x p ↦ H (-x) (-p)) (-b) g (fun x ↦ v (-x)) := by
  rcases hv with ⟨hvc, hv_int, hv_bd⟩
  have hv_r := hv_int.reflect; rw [preimage_neg_Iio] at hv_r
  refine ⟨continuousOn_reflect_Ici hvc, hv_r, fun φ hφ hmin ↦ ?_⟩
  let ψ : ℝ → ℝ := fun y ↦ φ (-y); have hψ : ContDiff ℝ 1 ψ := hφ.comp contDiff_neg
  have hmin_b : IsLocalMinOn (fun y ↦ v y - ψ y) (Set.Iic b) b := by
    have ht : Tendsto (fun y : ℝ ↦ -y) (𝓝 b) (𝓝 (-b)) := continuous_neg.tendsto b
    filter_upwards [nhdsWithin_le_nhds (ht.eventually (eventually_nhdsWithin_iff.mp hmin)),
      self_mem_nhdsWithin] with y hy (hyb : y ≤ b)
    simpa [ψ] using hy (show -b ≤ -y by linarith)
  have hdφ : HasDerivAt φ (deriv φ (-b)) (-b) :=
    (hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hdψ : HasDerivAt ψ (deriv φ (-b) * -1) b := hdφ.comp b (hasDerivAt_neg b)
  have hineq := hv_bd ψ hψ hmin_b
  rw [show deriv ψ b = -deriv φ (-b) by simpa using hdψ.deriv] at hineq
  simpa using hineq

/-- **Single-Branch Exit-Time Comparison Principle on `[a, ∞)`**. -/
theorem exit_comparison_Ici {lam a g₁ g₂ : ℝ} {H : ℝ → ℝ → ℝ} {u v : ℝ → ℝ}
    (hlam : 0 < lam) (hH : IsRegularHamiltonian1D H)
    (hu_bdd : IsBoundedOn (Set.Ici a) u) (hv_bdd : IsBoundedOn (Set.Ici a) v)
    (hu : IsExitViscositySubsolIci lam H a g₁ u)
    (hv : IsExitViscositySupersolIci lam H a g₂ v) (hg : g₁ ≤ g₂) :
    ∀ x ≥ a, u x ≤ v x := by
  by_cases hbd : u a ≤ v a
  · exact comparison_Ici_of_le hlam hH hu.1 hv.1 hu_bdd hv_bdd hu.2.1 hv.2.1 hbd
  · push Not at hbd
    by_cases hga : g₁ < u a
    · have hu_all : IsViscositySubsolOn lam H (Set.Ici a) u := by
        rw [isViscositySubsolOn_iff]
        refine ⟨hu.1, fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
        by_cases hxa : x₀ = a
        · subst hxa; exact (min_le_iff.mp (hu.2.2 φ hφ hmax)).resolve_right (by linarith)
        · have hx_gt : a < x₀ := lt_of_le_of_ne hx₀ (Ne.symm hxa)
          refine hu.2.1.subsol_ineq hx_gt hφ ?_
          filter_upwards [nhdsWithin_le_nhds (hmax.isLocalMax (Ici_mem_nhds hx_gt))] with x hx
          exact hx
      exact stateConstraint_comparison_Ici_subsol hlam hH hu_bdd hv.1 hv_bdd hu_all hv.2.1
    · have hgb : v a < g₂ := by linarith
      have hv_all : IsViscositySupersolOn lam H (Set.Ici a) v := by
        rw [isViscositySupersolOn_iff]
        refine ⟨hv.1, fun x₀ hx₀ φ hφ hmin ↦ ?_⟩
        by_cases hxa : x₀ = a
        · subst hxa; exact (le_max_iff.mp (hv.2.2 φ hφ hmin)).resolve_right (by linarith)
        · have hx_gt : a < x₀ := lt_of_le_of_ne hx₀ (Ne.symm hxa)
          refine hv.2.1.supersol_ineq hx_gt hφ ?_
          filter_upwards [nhdsWithin_le_nhds (hmin.isLocalMin (Ici_mem_nhds hx_gt))] with x hx
          exact hx
      exact stateConstraint_comparison_Ici hlam hH hu.1 hu_bdd hv_bdd hu.2.1 hv_all

/-- **Single-Branch Exit-Time Comparison Principle on `(-∞, b]`**. -/
theorem exit_comparison_Iic {lam b g₁ g₂ : ℝ} {H : ℝ → ℝ → ℝ} {u v : ℝ → ℝ}
    (hlam : 0 < lam) (hH : IsRegularHamiltonian1D H)
    (hu_bdd : IsBoundedOn (Set.Iic b) u) (hv_bdd : IsBoundedOn (Set.Iic b) v)
    (hu : IsExitViscositySubsolIic lam H b g₁ u)
    (hv : IsExitViscositySupersolIic lam H b g₂ v) (hg : g₁ ≤ g₂) :
    ∀ x ≤ b, u x ≤ v x := by
  have h := exit_comparison_Ici hlam hH.reflect (isBoundedOn_reflect_Ici hu_bdd)
    (isBoundedOn_reflect_Ici hv_bdd) (exit_sub_reflect hu) (exit_sup_reflect hv) hg
  exact fun x hx ↦ by simpa using h (-x) (neg_le_neg hx)

/-- Uniqueness for bounded exit-time viscosity solutions on `[a, ∞)`. -/
theorem exit_eqOn_Ici {lam a g : ℝ} {H : ℝ → ℝ → ℝ} {u₁ u₂ : ℝ → ℝ}
    (hlam : 0 < lam) (hH : IsRegularHamiltonian1D H)
    (hu₁_bdd : IsBoundedOn (Set.Ici a) u₁) (hu₂_bdd : IsBoundedOn (Set.Ici a) u₂)
    (hu₁ : IsExitViscositySolIci lam H a g u₁) (hu₂ : IsExitViscositySolIci lam H a g u₂) :
    Set.EqOn u₁ u₂ (Set.Ici a) := fun x hx ↦ le_antisymm
  (exit_comparison_Ici hlam hH hu₁_bdd hu₂_bdd hu₁.1 hu₂.2 le_rfl x hx)
  (exit_comparison_Ici hlam hH hu₂_bdd hu₁_bdd hu₂.1 hu₁.2 le_rfl x hx)

/-- Uniqueness for bounded exit-time viscosity solutions on `(-∞, b]`. -/
theorem exit_eqOn_Iic {lam b g : ℝ} {H : ℝ → ℝ → ℝ} {u₁ u₂ : ℝ → ℝ}
    (hlam : 0 < lam) (hH : IsRegularHamiltonian1D H)
    (hu₁_bdd : IsBoundedOn (Set.Iic b) u₁) (hu₂_bdd : IsBoundedOn (Set.Iic b) u₂)
    (hu₁ : IsExitViscositySolIic lam H b g u₁) (hu₂ : IsExitViscositySolIic lam H b g u₂) :
    Set.EqOn u₁ u₂ (Set.Iic b) := fun x hx ↦ le_antisymm
  (exit_comparison_Iic hlam hH hu₁_bdd hu₂_bdd hu₁.1 hu₂.2 le_rfl x hx)
  (exit_comparison_Iic hlam hH hu₂_bdd hu₁_bdd hu₂.1 hu₁.2 le_rfl x hx)

private lemma exit_sup_add_const_Ici {lam a g C : ℝ} {H : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hlam : 0 ≤ lam) (hC : 0 ≤ C) (hv : IsExitViscositySupersolIci lam H a g v) :
    IsExitViscositySupersolIci lam H a (g + C) (fun x ↦ v x + C) := by
  refine ⟨hv.1.add continuousOn_const, hv.2.1.add_const hlam hC, fun φ hφ hmin ↦ ?_⟩
  have hmin' : IsLocalMinOn (fun x ↦ v x - (φ x - C)) (Set.Ici a) a := by
    filter_upwards [hmin] with x hx; linarith
  have hineq := hv.2.2 (fun x ↦ φ x - C) (hφ.sub contDiff_const) hmin'
  rw [deriv_sub_const] at hineq
  have hmul : 0 ≤ lam * C := mul_nonneg hlam hC
  rcases le_max_iff.mp hineq with h | h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

/-- Quantitative exit-datum Lipschitz stability on `[a, ∞)`: `|u₁ x - u₂ x| ≤ |g₁ - g₂|`. -/
theorem exit_abs_sub_le_Ici {lam a g₁ g₂ : ℝ} {H : ℝ → ℝ → ℝ} {u₁ u₂ : ℝ → ℝ}
    (hlam : 0 < lam) (hH : IsRegularHamiltonian1D H)
    (hu₁_bdd : IsBoundedOn (Set.Ici a) u₁) (hu₂_bdd : IsBoundedOn (Set.Ici a) u₂)
    (hu₁ : IsExitViscositySolIci lam H a g₁ u₁) (hu₂ : IsExitViscositySolIci lam H a g₂ u₂) :
    ∀ x ≥ a, |u₁ x - u₂ x| ≤ |g₁ - g₂| := fun x hx ↦ by
  have h1 := exit_comparison_Ici hlam hH hu₁_bdd (hu₂_bdd.add_const |g₁ - g₂|) hu₁.1
    (exit_sup_add_const_Ici (le_of_lt hlam) (abs_nonneg _) hu₂.2)
    (by linarith [le_abs_self (g₁ - g₂)]) x hx
  have h2 := exit_comparison_Ici hlam hH hu₂_bdd (hu₁_bdd.add_const |g₁ - g₂|) hu₂.1
    (exit_sup_add_const_Ici (le_of_lt hlam) (abs_nonneg _) hu₁.2)
    (by linarith [neg_le_abs (g₁ - g₂)]) x hx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Quantitative exit-datum Lipschitz stability on `(-∞, b]`: `|u₁ x - u₂ x| ≤ |g₁ - g₂|`. -/
theorem exit_abs_sub_le_Iic {lam b g₁ g₂ : ℝ} {H : ℝ → ℝ → ℝ} {u₁ u₂ : ℝ → ℝ}
    (hlam : 0 < lam) (hH : IsRegularHamiltonian1D H)
    (hu₁_bdd : IsBoundedOn (Set.Iic b) u₁) (hu₂_bdd : IsBoundedOn (Set.Iic b) u₂)
    (hu₁ : IsExitViscositySolIic lam H b g₁ u₁) (hu₂ : IsExitViscositySolIic lam H b g₂ u₂) :
    ∀ x ≤ b, |u₁ x - u₂ x| ≤ |g₁ - g₂| := by
  have hu₁_r : IsExitViscositySolIci lam (fun x p ↦ H (-x) (-p)) (-b) g₁ (fun x ↦ u₁ (-x)) :=
    ⟨exit_sub_reflect hu₁.1, exit_sup_reflect hu₁.2⟩
  have hu₂_r : IsExitViscositySolIci lam (fun x p ↦ H (-x) (-p)) (-b) g₂ (fun x ↦ u₂ (-x)) :=
    ⟨exit_sub_reflect hu₂.1, exit_sup_reflect hu₂.2⟩
  have h := exit_abs_sub_le_Ici hlam hH.reflect (isBoundedOn_reflect_Ici hu₁_bdd)
    (isBoundedOn_reflect_Ici hu₂_bdd) hu₁_r hu₂_r
  exact fun x hx ↦ by simpa using h (-x) (neg_le_neg hx)

private lemma interior_lt_of_le_Ioi {lam a M : ℝ} {H : ℝ → ℝ → ℝ} {u v : ℝ → ℝ}
    (hlam : 0 < lam) (hH : IsRegularHamiltonian1D H)
    (hu : IsViscositySubsolOn lam H (Set.Ioi a) u)
    (hv : IsViscositySupersolOn lam H (Set.Ioi a) v)
    (hM_pos : 0 < M) (hM_le : ∀ x > a, u x - v x ≤ M) :
    ∀ x > a, u x - v x < M := fun x hx ↦ by
  by_contra! hge
  have hle0 := interior_max_le_zero hlam hH hx (lt_add_one x)
    (hu.mono_open (fun _ h ↦ h.1) isOpen_Ioo)
    (hv.mono_open (fun _ h ↦ h.1) isOpen_Ioo)
    (fun y hy ↦ (hM_le y hy.1).trans hge)
  linarith

private lemma interior_lt_of_le_Iio {lam b M : ℝ} {H : ℝ → ℝ → ℝ} {u v : ℝ → ℝ}
    (hlam : 0 < lam) (hH : IsRegularHamiltonian1D H)
    (hu : IsViscositySubsolOn lam H (Set.Iio b) u)
    (hv : IsViscositySupersolOn lam H (Set.Iio b) v)
    (hM_pos : 0 < M) (hM_le : ∀ x < b, u x - v x ≤ M) :
    ∀ x < b, u x - v x < M := fun x hx ↦ by
  have hu_r := hu.reflect; rw [preimage_neg_Iio] at hu_r
  have hv_r := hv.reflect; rw [preimage_neg_Iio] at hv_r
  have hlt := interior_lt_of_le_Ioi hlam hH.reflect hu_r hv_r hM_pos
    (fun y hy ↦ by simpa using hM_le (-y) (by linarith)) (-x) (neg_lt_neg hx)
  exact by simpa using hlt

private lemma exit_sup_add_const_Iic {lam b g C : ℝ} {H : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hlam : 0 ≤ lam) (hC : 0 ≤ C) (hv : IsExitViscositySupersolIic lam H b g v) :
    IsExitViscositySupersolIic lam H b (g + C) (fun x ↦ v x + C) := by
  refine ⟨hv.1.add continuousOn_const, hv.2.1.add_const hlam hC, fun φ hφ hmin ↦ ?_⟩
  have hmin' : IsLocalMinOn (fun x ↦ v x - (φ x - C)) (Set.Iic b) b := by
    filter_upwards [hmin] with x hx; linarith
  have hineq := hv.2.2 (fun x ↦ φ x - C) (hφ.sub contDiff_const) hmin'
  rw [deriv_sub_const] at hineq
  have hmul : 0 ≤ lam * C := mul_nonneg hlam hC
  rcases le_max_iff.mp hineq with h | h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

/-- **Coupled Two-Branch Exit-Time Comparison Principle**: for `ε > 0`, `0 < lam`, and regular 1D
Hamiltonians `H₁, H₂`, if `(u₁, u₂)` is a bounded coupled exit-time subsolution (`u₁` on `[-ε, ∞)`
with exit cost `u₂ (-ε)` and `u₂` on `(-∞, ε]` with exit cost `u₁ ε`) and `(v₁, v₂)` is a bounded
coupled exit-time supersolution, then `u₁ x ≤ v₁ x` for `x ≥ -ε` and `u₂ x ≤ v₂ x` for `x ≤ ε`. -/
theorem coupled_twoBranch_comparison {lam ε : ℝ} {H₁ H₂ : ℝ → ℝ → ℝ}
    {u₁ u₂ v₁ v₂ : ℝ → ℝ}
    (hlam : 0 < lam) (hε : 0 < ε)
    (hH₁ : IsRegularHamiltonian1D H₁) (hH₂ : IsRegularHamiltonian1D H₂)
    (hu₁_bdd : IsBoundedOn (Set.Ici (-ε)) u₁) (hu₂_bdd : IsBoundedOn (Set.Iic ε) u₂)
    (hv₁_bdd : IsBoundedOn (Set.Ici (-ε)) v₁) (hv₂_bdd : IsBoundedOn (Set.Iic ε) v₂)
    (hu₁ : IsExitViscositySubsolIci lam H₁ (-ε) (u₂ (-ε)) u₁)
    (hu₂ : IsExitViscositySubsolIic lam H₂ ε (u₁ ε) u₂)
    (hv₁ : IsExitViscositySupersolIci lam H₁ (-ε) (v₂ (-ε)) v₁)
    (hv₂ : IsExitViscositySupersolIic lam H₂ ε (v₁ ε) v₂) :
    (∀ x ≥ -ε, u₁ x ≤ v₁ x) ∧ (∀ x ≤ ε, u₂ x ≤ v₂ x) := by
  rcases isBoundedOn_iff.mp hu₁_bdd with ⟨Bu₁, hBu₁, hBu₁_le⟩
  rcases isBoundedOn_iff.mp hu₂_bdd with ⟨Bu₂, hBu₂, hBu₂_le⟩
  rcases isBoundedOn_iff.mp hv₁_bdd with ⟨Bv₁, hBv₁, hBv₁_le⟩
  rcases isBoundedOn_iff.mp hv₂_bdd with ⟨Bv₂, hBv₂, hBv₂_le⟩
  have hu₁_b : IsBoundedOn (Set.Ici (-ε)) u₁ := isBoundedOn_iff.mpr ⟨Bu₁, hBu₁, hBu₁_le⟩
  have hu₂_b : IsBoundedOn (Set.Iic ε) u₂ := isBoundedOn_iff.mpr ⟨Bu₂, hBu₂, hBu₂_le⟩
  have hv₁_b : IsBoundedOn (Set.Ici (-ε)) v₁ := isBoundedOn_iff.mpr ⟨Bv₁, hBv₁, hBv₁_le⟩
  have hv₂_b : IsBoundedOn (Set.Iic ε) v₂ := isBoundedOn_iff.mpr ⟨Bv₂, hBv₂, hBv₂_le⟩
  let S₁ := {d : ℝ | ∃ x ≥ -ε, d = u₁ x - v₁ x}
  let S₂ := {d : ℝ | ∃ x ≤ ε, d = u₂ x - v₂ x}
  have hS_bdd : BddAbove (S₁ ∪ S₂) := ⟨Bu₁ + Bu₂ + Bv₁ + Bv₂, fun d hd ↦ by
    rcases hd with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · linarith [(abs_le.mp (hBu₁_le x hx)).2, (abs_le.mp (hBv₁_le x hx)).1]
    · linarith [(abs_le.mp (hBu₂_le x hx)).2, (abs_le.mp (hBv₂_le x hx)).1]⟩
  set M := sSup (S₁ ∪ S₂)
  have hM₁ : ∀ x ≥ -ε, u₁ x - v₁ x ≤ M := fun x hx ↦ le_csSup hS_bdd (Or.inl ⟨x, hx, rfl⟩)
  have hM₂ : ∀ x ≤ ε, u₂ x - v₂ x ≤ M := fun x hx ↦ le_csSup hS_bdd (Or.inr ⟨x, hx, rfl⟩)
  have hM_nonpos : M ≤ 0 := by
    by_contra! hM_pos
    have hlt₁ := interior_lt_of_le_Ioi hlam hH₁ hu₁.2.1 hv₁.2.1 hM_pos
      (fun x hx ↦ hM₁ x (le_of_lt hx)) ε (by linarith)
    have hlt₂ := interior_lt_of_le_Iio hlam hH₂ hu₂.2.1 hv₂.2.1 hM_pos
      (fun x hx ↦ hM₂ x (le_of_lt hx)) (-ε) (by linarith)
    set C := max 0 (max (u₂ (-ε) - v₂ (-ε)) (u₁ ε - v₁ ε))
    have hC_lt : C < M := max_lt hM_pos (max_lt hlt₂ hlt₁)
    have hbd1 : u₂ (-ε) ≤ v₂ (-ε) + C := by
      have hle : u₂ (-ε) - v₂ (-ε) ≤ C :=
        (le_max_left _ (u₁ ε - v₁ ε)).trans (le_max_right 0 _)
      linarith
    have hbd2 : u₁ ε ≤ v₁ ε + C := by
      have hle : u₁ ε - v₁ ε ≤ C :=
        (le_max_right (u₂ (-ε) - v₂ (-ε)) _).trans (le_max_right 0 _)
      linarith
    have h1 := exit_comparison_Ici hlam hH₁ hu₁_b (hv₁_b.add_const C) hu₁
      (exit_sup_add_const_Ici (le_of_lt hlam) (le_max_left _ _) hv₁) hbd1
    have h2 := exit_comparison_Iic hlam hH₂ hu₂_b (hv₂_b.add_const C) hu₂
      (exit_sup_add_const_Iic (le_of_lt hlam) (le_max_left _ _) hv₂) hbd2
    have hM_le_C : M ≤ C := csSup_le (Set.Nonempty.inl ⟨u₁ (-ε) - v₁ (-ε), -ε, le_rfl, rfl⟩)
      fun d hd ↦ by
        rcases hd with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · linarith [h1 x hx]
        · linarith [h2 x hx]
    linarith
  exact ⟨fun x hx ↦ by linarith [hM₁ x hx], fun x hx ↦ by linarith [hM₂ x hx]⟩

/-- **Coupled Two-Branch Exit-Time Uniqueness**: any two bounded coupled exit-time viscosity
solutions agree on both branches `[-ε, ∞)` and `(-∞, ε]`. -/
theorem coupled_twoBranch_unique {lam ε : ℝ} {H₁ H₂ : ℝ → ℝ → ℝ}
    {u₁ u₂ v₁ v₂ : ℝ → ℝ}
    (hlam : 0 < lam) (hε : 0 < ε)
    (hH₁ : IsRegularHamiltonian1D H₁) (hH₂ : IsRegularHamiltonian1D H₂)
    (hu₁_bdd : IsBoundedOn (Set.Ici (-ε)) u₁) (hu₂_bdd : IsBoundedOn (Set.Iic ε) u₂)
    (hv₁_bdd : IsBoundedOn (Set.Ici (-ε)) v₁) (hv₂_bdd : IsBoundedOn (Set.Iic ε) v₂)
    (hu₁ : IsExitViscositySolIci lam H₁ (-ε) (u₂ (-ε)) u₁)
    (hu₂ : IsExitViscositySolIic lam H₂ ε (u₁ ε) u₂)
    (hv₁ : IsExitViscositySolIci lam H₁ (-ε) (v₂ (-ε)) v₁)
    (hv₂ : IsExitViscositySolIic lam H₂ ε (v₁ ε) v₂) :
    Set.EqOn u₁ v₁ (Set.Ici (-ε)) ∧ Set.EqOn u₂ v₂ (Set.Iic ε) :=
  have h12 := coupled_twoBranch_comparison hlam hε hH₁ hH₂ hu₁_bdd hu₂_bdd hv₁_bdd hv₂_bdd
    hu₁.1 hu₂.1 hv₁.2 hv₂.2
  have h21 := coupled_twoBranch_comparison hlam hε hH₁ hH₂ hv₁_bdd hv₂_bdd hu₁_bdd hu₂_bdd
    hv₁.1 hv₂.1 hu₁.2 hu₂.2
  ⟨fun x hx ↦ le_antisymm (h12.1 x hx) (h21.1 x hx),
    fun x hx ↦ le_antisymm (h12.2 x hx) (h21.2 x hx)⟩

/-- **Coupled Three-Branch Cyclic Exit-Time Comparison Principle**: for `ε : Fin 3 → ℝ` with
`∀ i, 0 < ε i`, `0 < lam`, and regular 1D Hamiltonians `H : Fin 3 → ℝ → ℝ → ℝ`, if `u` is a
bounded coupled cyclic subsolution (`u i` on `[-ε i, ∞)` with exit cost `u (i + 1) (ε (i + 1))`)
and `v` is a bounded coupled cyclic supersolution, then `u i x ≤ v i x` for all `i : Fin 3` and
`x ≥ -ε i`. -/
theorem coupled_threeBranch_comparison {lam : ℝ} {ε : Fin 3 → ℝ} {H : Fin 3 → ℝ → ℝ → ℝ}
    {u v : Fin 3 → ℝ → ℝ}
    (hlam : 0 < lam) (hε : ∀ i, 0 < ε i) (hH : ∀ i, IsRegularHamiltonian1D (H i))
    (hu_bdd : ∀ i, IsBoundedOn (Set.Ici (-ε i)) (u i))
    (hv_bdd : ∀ i, IsBoundedOn (Set.Ici (-ε i)) (v i))
    (hu : ∀ i, IsExitViscositySubsolIci lam (H i) (-ε i) (u (i + 1) (ε (i + 1))) (u i))
    (hv : ∀ i, IsExitViscositySupersolIci lam (H i) (-ε i) (v (i + 1) (ε (i + 1))) (v i)) :
    ∀ i, ∀ x ≥ -ε i, u i x ≤ v i x := by
  have hu' : ∀ i, ∃ B ≥ 0, ∀ x ∈ Set.Ici (-ε i), |u i x| ≤ B := fun i ↦
    isBoundedOn_iff.mp (hu_bdd i)
  have hv' : ∀ i, ∃ B ≥ 0, ∀ x ∈ Set.Ici (-ε i), |v i x| ≤ B := fun i ↦
    isBoundedOn_iff.mp (hv_bdd i)
  choose Bu hBu hBu_le using hu'
  choose Bv hBv hBv_le using hv'
  let S := {d : ℝ | ∃ i : Fin 3, ∃ x ≥ -ε i, d = u i x - v i x}
  have hS_bdd : BddAbove S := ⟨(Bu 0 + Bu 1 + Bu 2) + (Bv 0 + Bv 1 + Bv 2), by
    rintro d ⟨i, x, hx, rfl⟩
    have hsum : u i x - v i x ≤ Bu i + Bv i :=
      by linarith [(abs_le.mp (hBu_le i x hx)).2, (abs_le.mp (hBv_le i x hx)).1]
    have hbu_le : Bu i ≤ Bu 0 + Bu 1 + Bu 2 := by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · linarith [hBu 1, hBu 2]
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
        · have : Fin.succ (0 : Fin 2) = (1 : Fin 3) := rfl; rw [this]; linarith [hBu 0, hBu 2]
        · rw [Fin.eq_zero k]
          have : (0 : Fin 1).succ.succ = (2 : Fin 3) := rfl; rw [this]; linarith [hBu 0, hBu 1]
    have hbv_le : Bv i ≤ Bv 0 + Bv 1 + Bv 2 := by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · linarith [hBv 1, hBv 2]
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
        · have : Fin.succ (0 : Fin 2) = (1 : Fin 3) := rfl; rw [this]; linarith [hBv 0, hBv 2]
        · rw [Fin.eq_zero k]
          have : (0 : Fin 1).succ.succ = (2 : Fin 3) := rfl; rw [this]; linarith [hBv 0, hBv 1]
    linarith⟩
  set M := sSup S
  have hM_le : ∀ i, ∀ x ≥ -ε i, u i x - v i x ≤ M := fun i x hx ↦
    le_csSup hS_bdd ⟨i, x, hx, rfl⟩
  have hM_nonpos : M ≤ 0 := by
    by_contra! hM_pos
    have hlt_eps : ∀ i : Fin 3, u i (ε i) - v i (ε i) < M := fun i ↦
      interior_lt_of_le_Ioi hlam (hH i) (hu i).2.1 (hv i).2.1 hM_pos
        (fun x hx ↦ hM_le i x (le_of_lt hx)) (ε i) (by linarith [hε i])
    set C := max 0 (max (u 0 (ε 0) - v 0 (ε 0))
      (max (u 1 (ε 1) - v 1 (ε 1)) (u 2 (ε 2) - v 2 (ε 2))))
    have hC_lt : C < M := max_lt hM_pos (max_lt (hlt_eps 0) (max_lt (hlt_eps 1) (hlt_eps 2)))
    have hC_bd : ∀ i : Fin 3, u (i + 1) (ε (i + 1)) - v (i + 1) (ε (i + 1)) ≤ C := fun i ↦ by
      fin_cases i
      · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right (0 : ℝ) _)
      · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right (0 : ℝ) _)
      · exact le_trans (le_max_left _ _) (le_max_right (0 : ℝ) _)
    have hbranch : ∀ i : Fin 3, ∀ x ≥ -ε i, u i x ≤ v i x + C := fun i ↦
      exit_comparison_Ici hlam (hH i) (isBoundedOn_iff.mpr ⟨Bu i, hBu i, hBu_le i⟩)
        (IsBoundedOn.add_const (isBoundedOn_iff.mpr ⟨Bv i, hBv i, hBv_le i⟩) C) (hu i)
        (exit_sup_add_const_Ici (le_of_lt hlam) (le_max_left _ _) (hv i))
        (by linarith [hC_bd i])
    have hM_le_C : M ≤ C := csSup_le ⟨u 0 (-ε 0) - v 0 (-ε 0), ⟨0, -ε 0, le_rfl, rfl⟩⟩ (by
      rintro d ⟨i, x, hx, rfl⟩; linarith [hbranch i x hx])
    linarith
  exact fun i x hx ↦ by linarith [hM_le i x hx]

/-- **Coupled Three-Branch Cyclic Exit-Time Uniqueness**: any two bounded coupled cyclic exit-time
viscosity solutions agree on every branch `[-ε i, ∞)` (`i : Fin 3`). -/
theorem coupled_threeBranch_unique {lam : ℝ} {ε : Fin 3 → ℝ} {H : Fin 3 → ℝ → ℝ → ℝ}
    {u v : Fin 3 → ℝ → ℝ}
    (hlam : 0 < lam) (hε : ∀ i, 0 < ε i) (hH : ∀ i, IsRegularHamiltonian1D (H i))
    (hu_bdd : ∀ i, IsBoundedOn (Set.Ici (-ε i)) (u i))
    (hv_bdd : ∀ i, IsBoundedOn (Set.Ici (-ε i)) (v i))
    (hu : ∀ i, IsExitViscositySolIci lam (H i) (-ε i) (u (i + 1) (ε (i + 1))) (u i))
    (hv : ∀ i, IsExitViscositySolIci lam (H i) (-ε i) (v (i + 1) (ε (i + 1))) (v i)) :
    ∀ i, Set.EqOn (u i) (v i) (Set.Ici (-ε i)) := fun i x hx ↦ le_antisymm
  (coupled_threeBranch_comparison hlam hε hH hu_bdd hv_bdd (fun j ↦ (hu j).1) (fun j ↦ (hv j).2)
    i x hx)
  (coupled_threeBranch_comparison hlam hε hH hv_bdd hu_bdd (fun j ↦ (hv j).1) (fun j ↦ (hu j).2)
    i x hx)

end Papers.arxiv_1710_07160
