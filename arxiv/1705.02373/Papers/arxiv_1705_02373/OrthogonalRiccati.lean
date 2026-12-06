module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson L. A. de Araujo, Abílio Lemos,
   Alexandre Miranda Alves, Kennedy Martins Pedroso, "Some results on Ricatti Equations, Floquet
   Theory and Applications", arXiv:1705.02373v1, https://arxiv.org/abs/1705.02373v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1705_02373.PlanarFloquet
public import Papers.arxiv_1705_02373.MawhinContinuation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Orthogonal Periodic Riccati Solutions via Coincidence Degree

This module formalizes Theorem 1.4 of Araujo, Lemos, Alves, and Pedroso (`arXiv:1705.02373v1`),
proved under standard Lean axioms, together with counterexamples to the unconditioned statement and
a sharp amended theorem.

## Main declarations

* `Papers.arxiv_1705_02373.thm1_4_counterexample_nonzero_forcing`,
  `Papers.arxiv_1705_02373.thm1_4_counterexample_zero_forcing`: counterexamples refuting the
  literal statement of Theorem 1.4 under Eqs. (11) and (12) alone.
* `Papers.arxiv_1705_02373.thm1_4_repaired_mawhin`: sharp amended version of Theorem 1.4 proved
  via `mawhin_continuation_theorem` on the full Banach space of continuous `T`-periodic functions
  under the sharp forcing bound `|c(t)| < b₀ ^ 2 / (4 * A)` on `[0, T]`.

## Source correspondence

- Specification file: `arXiv:1705.02373v1` (`main.tex`, Section 1, lines 360–376;
  Section 3, Subsection 3.2, lines 451–554).
- Theorem 1.4 (Eqs. (11)–(14)):
  `thm1_4_counterexample_nonzero_forcing`, `thm1_4_counterexample_zero_forcing`,
  `thm1_4_repaired_mawhin`.

## Formalization notes

- **Theorem 1.4 / Subsection 3.2**: restricting the Banach space `X` to functions orthogonal to
  `a` and `c` fails because the nonlinear operator `N(x) = c + b x + a x^2` does not map `X` into
  `Im L ⊕ Im Q` (`QN` does not vanish on `X`). Without a smallness hypothesis on `c`, no orthogonal
  bounded periodic solution exists (`thm1_4_counterexample_nonzero_forcing`), and when `c ≡ 0` the
  only bounded periodic solution is `x ≡ 0` (`thm1_4_counterexample_zero_forcing`). Replacing the
  invalid subspace restriction by the sharp forcing bound `|c(t)| < b₀ ^ 2 / (4 * A)` yields
  existence, bound `|x(t)| ≤ b₀ / (2 * A)`, nontriviality when `c ≢ 0`, and orthogonality whenever
  `a ≡ 0` or `c ≡ 0` (`thm1_4_repaired_mawhin`).
-/

public section

open Set Filter Topology MeasureTheory intervalIntegral Polynomial
open scoped BoundedContinuousFunction

namespace Papers.arxiv_1705_02373

/-! ### 1. Counterexamples for Theorem 1.4 -/

/-- **Counterexample to literal Theorem 1.4 (nonzero forcing)**: for `T = 2π`, `a(t) = sin t`,
`b(t) = 1`, `c(t) = 2 cos t`, `A = 1`, `b₀ = 1`, all standing hypotheses of Eqs. (11) and (12) in
Theorem 1.4 hold, yet no `2π`-periodic global solution `x` of `x' = 2 cos t + x + sin t * x ^ 2`
satisfies both `∫_0^{2π} sin t * x(t) dt = 0` and `|x(t)| ≤ 1 / 2` on `[0, 2π]`. -/
theorem thm1_4_counterexample_nonzero_forcing :
    let T : ℝ := 2 * Real.pi
    let a : ℝ → ℝ := fun t ↦ Real.sin t
    let b : ℝ → ℝ := fun _ ↦ 1
    let c : ℝ → ℝ := fun t ↦ 2 * Real.cos t
    let A : ℝ := 1
    let b₀ : ℝ := 1
    0 < T ∧ Continuous a ∧ Continuous b ∧ Continuous c ∧
      Function.Periodic a T ∧ Function.Periodic b T ∧ Function.Periodic c T ∧
      (∫ t in (0 : ℝ)..T, a t = 0) ∧
      (∀ t, |a t| ≤ A) ∧ 0 < b₀ ∧ (∀ t, b₀ ≤ b t) ∧ 0 < A ∧
      (∫ t in (0 : ℝ)..T, c t = 0) ∧
      ¬ ∃ x : ℝ → ℝ, ODE.IsRiccatiSol c b a x ∧ Function.Periodic x T ∧
        (∫ t in (0 : ℝ)..T, a t * x t = 0) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T, |x t| ≤ b₀ / (2 * A) := by
  dsimp only
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨hT, Real.continuous_sin, continuous_const, continuous_const.mul Real.continuous_cos,
    Real.sin_periodic, fun _ ↦ rfl, fun t ↦ by simp [Real.cos_add_two_pi],
    by simp, fun t ↦ Real.abs_sin_le_one t, zero_lt_one, fun _ ↦ le_rfl, zero_lt_one,
    ?_, ?_⟩
  · rw [intervalIntegral.integral_const_mul]
    simp
  · rintro ⟨x, hx_sol, hx_per, hx_orth, hx_bd⟩
    let dx : ℝ → ℝ := fun t ↦ 2 * Real.cos t + x t + Real.sin t * x t ^ 2
    have hdx_deriv : ∀ t : ℝ, HasDerivAt x (dx t) t := by
      intro t
      simpa [dx, one_mul] using ODE.isRiccatiSol_iff.mp hx_sol t
    have hx_cont : Continuous x := hx_sol.continuous
    have hdx_cont : Continuous dx :=
      ((continuous_const.mul Real.continuous_cos).add hx_cont).add
        (Real.continuous_sin.mul (hx_cont.pow 2))
    have hibp : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t * dx t = 0 := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (a := (0 : ℝ)) (b := 2 * Real.pi)
        (u := Real.cos) (u' := fun t ↦ -Real.sin t) (v := x) (v' := dx)
        (fun t _ ↦ Real.hasDerivAt_cos t) (fun t _ ↦ hdx_deriv t)
        (Real.continuous_sin.neg.intervalIntegrable _ _) (hdx_cont.intervalIntegrable _ _)
      have hx2pi : x (2 * Real.pi) = x 0 := by simpa using hx_per 0
      rw [h, Real.cos_two_pi, Real.cos_zero, hx2pi]
      simp only [neg_mul, intervalIntegral.integral_neg, hx_orth]
      ring
    have hlow : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        1 / 4 + Real.cos (2 * t) ≤ Real.cos t * dx t := by
      intro t ht
      have hxt : |x t| ≤ 1 / 2 := by simpa using hx_bd t ht
      have hxt_nonneg : 0 ≤ |x t| := abs_nonneg _
      have h1 : -(1 / 2 : ℝ) ≤ Real.cos t * x t := by
        have habs : |Real.cos t * x t| ≤ 1 / 2 := by
          rw [abs_mul]
          calc |Real.cos t| * |x t| ≤ 1 * (1 / 2) :=
                mul_le_mul (Real.abs_cos_le_one t) hxt hxt_nonneg zero_le_one
            _ = 1 / 2 := one_mul _
        exact (abs_le.mp habs).1
      have h2 : -(1 / 4 : ℝ) ≤ Real.cos t * (Real.sin t * x t ^ 2) := by
        have habs : |Real.cos t * (Real.sin t * x t ^ 2)| ≤ 1 / 4 := by
          rw [abs_mul, abs_mul, abs_pow]
          calc |Real.cos t| * (|Real.sin t| * |x t| ^ 2)
              ≤ 1 * (1 * (1 / 2) ^ 2) := by
                refine mul_le_mul (Real.abs_cos_le_one t) ?_ (by positivity) zero_le_one
                exact mul_le_mul (Real.abs_sin_le_one t)
                  (pow_le_pow_left₀ hxt_nonneg hxt 2) (by positivity) zero_le_one
            _ = 1 / 4 := by norm_num
        exact (abs_le.mp habs).1
      have hcos2 : 2 * Real.cos t ^ 2 = 1 + Real.cos (2 * t) := by
        rw [Real.cos_two_mul]; ring
      have hdecomp : Real.cos t * dx t =
          2 * Real.cos t ^ 2 + Real.cos t * x t + Real.cos t * (Real.sin t * x t ^ 2) := by
        simp only [dx]; ring
      linarith
    have hint_low : ∫ t in (0 : ℝ)..(2 * Real.pi), (1 / 4 + Real.cos (2 * t)) = Real.pi / 2 := by
      have hcos_int : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * t) = 0 := by
        have h := intervalIntegral.integral_comp_mul_left (fun s ↦ Real.cos s)
          (two_ne_zero : (2 : ℝ) ≠ 0) (a := 0) (b := 2 * Real.pi)
        simp only [mul_zero, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul] at h
        have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
          rw [show (2 : ℝ) * (2 * Real.pi) = 0 + (2 : ℕ) * (2 * Real.pi) by norm_num,
            Real.sin_periodic.nat_mul 2 0, Real.sin_zero]
        rw [hsin4, mul_zero] at h
        exact h
      have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 4 : ℝ)) volume 0 (2 * Real.pi) :=
        continuous_const.intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun t : ℝ ↦ Real.cos (2 * t)) volume 0 (2 * Real.pi) :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, hcos_int]
      simp only [sub_zero, smul_eq_mul, add_zero]
      ring
    have hmono := intervalIntegral.integral_mono_on hT.le
      ((continuous_const.add (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      ((Real.continuous_cos.mul hdx_cont).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      hlow
    change (∫ t in (0 : ℝ)..(2 * Real.pi), (1 / 4 + Real.cos (2 * t))) ≤
      ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t * dx t at hmono
    rw [hint_low, hibp] at hmono
    linarith [Real.pi_pos]

/-- **Counterexample to literal Theorem 1.4 (zero forcing)**: for `T = 2π`, `a(t) = sin t`,
`b(t) = 1`, `c(t) = 0`, `A = 1`, `b₀ = 1`, all standing hypotheses of Eqs. (11) and (12) hold, yet
every `2π`-periodic global solution `x` of `x' = x + sin t * x ^ 2` with `|x(t)| ≤ 1 / 2` on
`[0, 2π]` is identically zero (`x = 0`), refuting the claimed existence of a nontrivial periodic
solution when `c ≡ 0`. -/
theorem thm1_4_counterexample_zero_forcing :
    let T : ℝ := 2 * Real.pi
    let a : ℝ → ℝ := fun t ↦ Real.sin t
    let b : ℝ → ℝ := fun _ ↦ 1
    let c : ℝ → ℝ := fun _ ↦ 0
    let A : ℝ := 1
    let b₀ : ℝ := 1
    0 < T ∧ Continuous a ∧ Continuous b ∧ Continuous c ∧
      Function.Periodic a T ∧ Function.Periodic b T ∧ Function.Periodic c T ∧
      (∫ t in (0 : ℝ)..T, a t = 0) ∧
      (∀ t, |a t| ≤ A) ∧ 0 < b₀ ∧ (∀ t, b₀ ≤ b t) ∧ 0 < A ∧
      (∫ t in (0 : ℝ)..T, c t = 0) ∧
      ∀ x : ℝ → ℝ, ODE.IsRiccatiSol c b a x → Function.Periodic x T →
        (∀ t ∈ Set.Icc (0 : ℝ) T, |x t| ≤ b₀ / (2 * A)) → x = 0 := by
  dsimp only
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨hT, Real.continuous_sin, continuous_const, continuous_const,
    Real.sin_periodic, fun _ ↦ rfl, fun _ ↦ rfl,
    by simp, fun t ↦ Real.abs_sin_le_one t, zero_lt_one, fun _ ↦ le_rfl, zero_lt_one,
    by simp, ?_⟩
  intro x hx_sol hx_per hx_bd
  have hx_bd_all : ∀ t : ℝ, |x t| ≤ 1 / 2 := by
    intro t
    obtain ⟨s, hs, hst⟩ := hx_per.exists_mem_Ico hT t 0
    rw [zero_add] at hs
    rw [hst]
    simpa using hx_bd s (Ico_subset_Icc_self hs)
  have hpos_factor : ∀ t : ℝ, 1 / 2 ≤ 1 + Real.sin t * x t := by
    intro t
    have habs : |Real.sin t * x t| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |Real.sin t| * |x t| ≤ 1 * (1 / 2) :=
            mul_le_mul (Real.abs_sin_le_one t) (hx_bd_all t) (abs_nonneg _) zero_le_one
        _ = 1 / 2 := one_mul _
    linarith [(abs_le.mp habs).1]
  let g : ℝ → ℝ := fun t ↦ 2 * x t ^ 2 * (1 + Real.sin t * x t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ x s ^ 2) (g t) t := by
    intro t
    have hxt := ODE.isRiccatiSol_iff.mp hx_sol t
    refine (hxt.pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, g]
    ring
  have hx_cont : Continuous x := hx_sol.continuous
  have hg_cont : Continuous g :=
    (continuous_const.mul (hx_cont.pow 2)).mul
      (continuous_const.add (Real.continuous_sin.mul hx_cont))
  have hint_zero : ∫ t in (0 : ℝ)..(2 * Real.pi), g t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_deriv t)
      (hg_cont.intervalIntegrable _ _)]
    have hx2pi : x (2 * Real.pi) = x 0 := by simpa using hx_per 0
    rw [hx2pi, sub_self]
  have hg_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ g t := fun t _ ↦
    mul_nonneg (by positivity) (by linarith [hpos_factor t])
  have hg_eq_zero : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), g t = 0 := by
    intro t ht
    by_contra hne
    have hpos : 0 < g t := lt_of_le_of_ne (hg_nonneg t ht) (Ne.symm hne)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hg_cont t (g t / 2) (half_pos hpos)
    let η : ℝ := min (δ / 2) Real.pi
    have hη_pos : 0 < η := lt_min (half_pos hδ_pos) Real.pi_pos
    let a₁ : ℝ := max 0 (t - η)
    let b₁ : ℝ := min (2 * Real.pi) (t + η)
    have hab₁ : a₁ < b₁ := by
      have hη_le : η ≤ Real.pi := min_le_right _ _
      simp only [a₁, b₁, lt_min_iff, max_lt_iff]
      refine ⟨⟨by positivity, by linarith [ht.2, Real.pi_pos]⟩,
        ⟨by linarith [ht.1], by linarith⟩⟩
    have hsub₁ : Set.Icc a₁ b₁ ⊆ Set.Icc (0 : ℝ) (2 * Real.pi) := fun s hs ↦
      ⟨le_trans (le_max_left _ _) hs.1, le_trans hs.2 (min_le_left _ _)⟩
    have hlow₁ : ∀ s ∈ Set.Icc a₁ b₁, g t / 2 ≤ g s := by
      intro s hs
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        have hs1 : t - η ≤ s := le_trans (le_max_right _ _) hs.1
        have hs2 : s ≤ t + η := le_trans hs.2 (min_le_right _ _)
        have hηδ : η ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith
      have hgs := hδ s hdist
      rw [Real.dist_eq, abs_sub_lt_iff] at hgs
      linarith
    have hint1 : (g t / 2) * (b₁ - a₁) ≤ ∫ s in a₁..b₁, g s := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) hab₁.le
        (continuous_const.intervalIntegrable a₁ b₁) (hg_cont.intervalIntegrable a₁ b₁) hlow₁
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hm
      exact hm
    have hint0a : 0 ≤ ∫ s in (0 : ℝ)..a₁, g s :=
      intervalIntegral.integral_nonneg (μ := volume) (le_max_left _ _) fun s hs ↦
        hg_nonneg s ⟨hs.1, hs.2.trans (le_trans hab₁.le (min_le_left _ _))⟩
    have hintb2 : 0 ≤ ∫ s in b₁..(2 * Real.pi), g s :=
      intervalIntegral.integral_nonneg (μ := volume) (min_le_left _ _) fun s hs ↦
        hg_nonneg s ⟨le_trans (le_trans (le_max_left _ _) hab₁.le) hs.1, hs.2⟩
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 a₁)
      (hg_cont.intervalIntegrable (μ := volume) a₁ b₁)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 b₁)
      (hg_cont.intervalIntegrable (μ := volume) b₁ (2 * Real.pi))
    have hpos_int : 0 < (g t / 2) * (b₁ - a₁) := mul_pos (half_pos hpos) (sub_pos.mpr hab₁)
    linarith
  ext t
  obtain ⟨s, hs, hst⟩ := hx_per.exists_mem_Ico hT t 0
  rw [zero_add] at hs
  rw [hst]
  have hgs := hg_eq_zero s (Ico_subset_Icc_self hs)
  have hfac : 0 < 2 * (1 + Real.sin s * x s) := by linarith [hpos_factor s]
  have hsq : x s ^ 2 = 0 := by
    have : (2 * (1 + Real.sin s * x s)) * x s ^ 2 = 0 := by
      have : g s = (2 * (1 + Real.sin s * x s)) * x s ^ 2 := by simp only [g]; ring
      rwa [← this]
    exact (mul_eq_zero.mp this).resolve_left hfac.ne'
  exact sq_eq_zero_iff.mp hsq

/-! ### 2. Banach Space of Continuous `T`-Periodic Functions and Fredholm Setup -/

section PeriodicBanachSetup

variable (T : ℝ)

private noncomputable abbrev PerSpace : Type := AddCircle T →ᵇ ℝ

private def evalReal (F : PerSpace T) (t : ℝ) : ℝ :=
  F (t : AddCircle T)

private lemma continuous_evalReal (F : PerSpace T) : Continuous (evalReal T F) :=
  F.continuous.comp (AddCircle.continuous_mk' T)

private lemma periodic_evalReal (F : PerSpace T) : Function.Periodic (evalReal T F) T :=
  fun t ↦ by simp [evalReal]

private noncomputable def ofPeriodic [Fact (0 < T)] (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_per : Function.Periodic f T) : PerSpace T :=
  BoundedContinuousFunction.mkOfCompact
    ⟨@Quotient.lift ℝ ℝ (QuotientAddGroup.leftRel (AddSubgroup.zmultiples T)) f fun x y h ↦ by
      change (QuotientAddGroup.leftRel (AddSubgroup.zmultiples T)) x y at h
      rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff] at h
      obtain ⟨n, hn⟩ := h
      have hy : y = x + n • T := by linarith
      rw [hy, hf_per.zsmul n x],
    @Continuous.quotient_lift ℝ ℝ _ _ (QuotientAddGroup.leftRel (AddSubgroup.zmultiples T)) f
      hf_cont _⟩

private lemma evalReal_ofPeriodic [Fact (0 < T)] (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_per : Function.Periodic f T) (t : ℝ) :
    evalReal T (ofPeriodic T f hf_cont hf_per) t = f t := rfl

private lemma abs_evalReal_le_norm (F : PerSpace T) (t : ℝ) :
    |evalReal T F t| ≤ ‖F‖ :=
  Real.norm_eq_abs _ ▸ F.norm_coe_le_norm (t : AddCircle T)

private lemma norm_le_of_forall_Icc [Fact (0 < T)] {F : PerSpace T} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) T, |evalReal T F t| ≤ C) : ‖F‖ ≤ C := by
  refine (BoundedContinuousFunction.norm_le hC).mpr fun q ↦ ?_
  have hmem : q ∈ ((↑) : ℝ → AddCircle T) '' Set.Icc (0 : ℝ) (0 + T) := by
    rw [AddCircle.coe_image_Icc_eq T 0]
    exact mem_univ q
  obtain ⟨t, ht, rfl⟩ := hmem
  rw [zero_add] at ht
  rw [Real.norm_eq_abs]
  exact h t ht

private lemma exists_mem_Icc_abs_evalReal_eq_norm [Fact (0 < T)] (F : PerSpace T) :
    ∃ t ∈ Set.Icc (0 : ℝ) T, |evalReal T F t| = ‖F‖ := by
  have hT : 0 < T := Fact.out
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr hT.le⟩ (continuous_evalReal T F).abs.continuousOn
  refine ⟨t₀, ht₀, le_antisymm (abs_evalReal_le_norm T F t₀) ?_⟩
  exact norm_le_of_forall_Icc T (abs_nonneg _) fun t ht ↦ hmax ht

private lemma periodic_deriv_of_diff {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f)
    (hf_per : Function.Periodic f T) : Function.Periodic (deriv f) T := by
  intro t
  have hcomp : (fun s ↦ f (s + T)) = f := funext hf_per
  have hd : deriv (fun s ↦ f (s + T)) t = deriv f (t + T) := by
    have h1 := ((hf_diff (t + T)).hasDerivAt.comp t ((hasDerivAt_id t).add_const T)).deriv
    change deriv (f ∘ fun s ↦ s + T) t = deriv f (t + T) * 1 at h1
    simpa only [Function.comp_def, mul_one] using h1
  rw [← hd, hcomp]

private noncomputable def perDomL : Submodule ℝ (PerSpace T) where
  carrier := { F | Differentiable ℝ (evalReal T F) ∧ Continuous (deriv (evalReal T F)) }
  zero_mem' := ⟨differentiable_const 0, by
    change Continuous (deriv fun _ : ℝ ↦ (0 : ℝ))
    rw [deriv_const']
    exact continuous_const⟩
  add_mem' {F G} hF hG := by
    have heq : evalReal T (F + G) = evalReal T F + evalReal T G := rfl
    refine ⟨heq ▸ hF.1.add hG.1, ?_⟩
    have hd : deriv (evalReal T (F + G)) = deriv (evalReal T F) + deriv (evalReal T G) := by
      ext t; exact deriv_add (hF.1 t) (hG.1 t)
    rw [hd]; exact hF.2.add hG.2
  smul_mem' r {F} hF := by
    have heq : evalReal T (r • F) = r • evalReal T F := rfl
    refine ⟨heq ▸ hF.1.const_smul r, ?_⟩
    have hd : deriv (evalReal T (r • F)) = r • deriv (evalReal T F) := by
      ext t; exact deriv_const_smul r (hF.1 t)
    rw [hd]; exact continuous_const.mul hF.2

private noncomputable def perL [Fact (0 < T)] : perDomL T →ₗ[ℝ] PerSpace T where
  toFun u := ofPeriodic T (deriv (evalReal T u.1)) u.2.2
    (periodic_deriv_of_diff T u.2.1 (periodic_evalReal T u.1))
  map_add' u v := by
    ext q
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
    change deriv (evalReal T (u.1 + v.1)) t =
      deriv (evalReal T u.1) t + deriv (evalReal T v.1) t
    exact deriv_add (u.2.1 t) (v.2.1 t)
  map_smul' r u := by
    ext q
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
    change deriv (evalReal T (r • u.1)) t = r * deriv (evalReal T u.1) t
    have hsm : evalReal T (r • u.1) = r • evalReal T u.1 := rfl
    rw [hsm]
    exact deriv_const_smul r (u.2.1 t)

private lemma evalReal_perL [Fact (0 < T)] (u : perDomL T) (t : ℝ) :
    evalReal T (perL T u) t = deriv (evalReal T u.1) t := rfl

private noncomputable def perP [Fact (0 < T)] : PerSpace T →L[ℝ] PerSpace T :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ BoundedContinuousFunction.const (AddCircle T) (evalReal T F 0)
      map_add' := fun F G ↦ by ext q; rfl
      map_smul' := fun r F ↦ by ext q; rfl }
    1
    (fun F ↦ by
      rw [one_mul]
      exact norm_le_of_forall_Icc T (norm_nonneg F) fun _ _ ↦ abs_evalReal_le_norm T F 0)

private lemma perP_apply [Fact (0 < T)] (F : PerSpace T) :
    perP T F = BoundedContinuousFunction.const (AddCircle T) (evalReal T F 0) := rfl

private lemma perP_comp [Fact (0 < T)] : (perP T).comp (perP T) = perP T := by
  ext F q; rfl

private lemma mem_kerSubmodule_perL_iff [Fact (0 < T)] (x : PerSpace T) :
    x ∈ kerSubmodule (perL T) ↔
      x = BoundedContinuousFunction.const (AddCircle T) (evalReal T x 0) := by
  rw [mem_kerSubmodule_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hLu, rfl⟩
    have hd0 : ∀ t : ℝ, deriv (evalReal T u.1) t = 0 := fun t ↦
      congrArg (fun F : PerSpace T ↦ evalReal T F t) hLu
    have hconst : ∀ t : ℝ, evalReal T u.1 t = evalReal T u.1 0 := fun t ↦
      is_const_of_deriv_eq_zero u.2.1 hd0 t 0
    ext q
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact hconst t
  · intro hx
    have hmem : BoundedContinuousFunction.const (AddCircle T) (evalReal T x 0) ∈ perDomL T :=
      ⟨differentiable_const _, by
        change Continuous (deriv fun _ : ℝ ↦ evalReal T x 0)
        rw [deriv_const']
        exact continuous_const⟩
    refine ⟨⟨BoundedContinuousFunction.const (AddCircle T) (evalReal T x 0), hmem⟩, ?_, hx.symm⟩
    ext q
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
    change deriv (fun _ : ℝ ↦ evalReal T x 0) t = 0
    simp

private lemma range_perP_eq_kerSubmodule [Fact (0 < T)] :
    LinearMap.range ((perP T : PerSpace T →L[ℝ] PerSpace T) : PerSpace T →ₗ[ℝ] PerSpace T) =
      kerSubmodule (perL T) := by
  ext x
  rw [LinearMap.mem_range, mem_kerSubmodule_perL_iff]
  refine ⟨?_, fun hx ↦ ⟨x, hx.symm⟩⟩
  rintro ⟨F, rfl⟩
  rfl

private noncomputable def perQ [Fact (0 < T)] : PerSpace T →L[ℝ] PerSpace T :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ BoundedContinuousFunction.const (AddCircle T)
        (T⁻¹ * ∫ s in (0 : ℝ)..T, evalReal T F s)
      map_add' := fun F G ↦ by
        ext q
        change T⁻¹ * ∫ s in (0 : ℝ)..T, (evalReal T F s + evalReal T G s) =
          T⁻¹ * (∫ s in (0 : ℝ)..T, evalReal T F s) + T⁻¹ * (∫ s in (0 : ℝ)..T, evalReal T G s)
        rw [intervalIntegral.integral_add
          ((continuous_evalReal T F).intervalIntegrable _ _)
          ((continuous_evalReal T G).intervalIntegrable _ _), mul_add]
      map_smul' := fun r F ↦ by
        ext q
        change T⁻¹ * ∫ s in (0 : ℝ)..T, r * evalReal T F s =
          r * (T⁻¹ * ∫ s in (0 : ℝ)..T, evalReal T F s)
        rw [intervalIntegral.integral_const_mul]
        ring }
    1
    (fun F ↦ by
      have hT : 0 < T := Fact.out
      rw [one_mul]
      refine norm_le_of_forall_Icc T (norm_nonneg F) fun _ _ ↦ ?_
      change |T⁻¹ * ∫ s in (0 : ℝ)..T, evalReal T F s| ≤ ‖F‖
      rw [abs_mul, abs_of_pos (inv_pos.mpr hT)]
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖F‖)
        (a := (0 : ℝ)) (b := T) fun s _ ↦ by
          rw [Real.norm_eq_abs]; exact abs_evalReal_le_norm T F s
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hint
      calc T⁻¹ * |∫ s in (0 : ℝ)..T, evalReal T F s| ≤ T⁻¹ * (‖F‖ * T) :=
            mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hT.le)
        _ = ‖F‖ := by field_simp [hT.ne'])

private lemma perQ_apply [Fact (0 < T)] (F : PerSpace T) :
    perQ T F = BoundedContinuousFunction.const (AddCircle T)
      (T⁻¹ * ∫ s in (0 : ℝ)..T, evalReal T F s) := rfl

private lemma perQ_comp [Fact (0 < T)] : (perQ T).comp (perQ T) = perQ T := by
  have hT : 0 < T := Fact.out
  ext F q
  change T⁻¹ * ∫ _ in (0 : ℝ)..T, (T⁻¹ * ∫ s in (0 : ℝ)..T, evalReal T F s) =
    T⁻¹ * ∫ s in (0 : ℝ)..T, evalReal T F s
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  field_simp [hT.ne']

private lemma perQ_eq_zero_iff [Fact (0 < T)] (F : PerSpace T) :
    perQ T F = 0 ↔ ∫ s in (0 : ℝ)..T, evalReal T F s = 0 := by
  have hT : 0 < T := Fact.out
  refine ⟨fun h0 ↦ ?_, fun hint ↦ ?_⟩
  · have hval : T⁻¹ * ∫ s in (0 : ℝ)..T, evalReal T F s = 0 :=
      congrArg (fun G : PerSpace T ↦ evalReal T G 0) h0
    exact (mul_eq_zero.mp hval).resolve_left (inv_ne_zero hT.ne')
  · ext q
    change T⁻¹ * ∫ s in (0 : ℝ)..T, evalReal T F s = 0
    rw [hint, mul_zero]

private lemma periodic_primitive_of_mean_zero {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f T) (hf_mean : ∫ s in (0 : ℝ)..T, f s = 0) :
    Function.Periodic (fun t ↦ ∫ s in (0 : ℝ)..t, f s) T := by
  intro t
  dsimp only
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) (0 : ℝ) T)
    (hf_cont.intervalIntegrable (μ := volume) T (t + T))
  have hshift : ∫ s in T..(t + T), f s = ∫ s in (0 : ℝ)..t, f s := by
    have hcomp := intervalIntegral.integral_comp_add_right f T (a := 0) (b := t)
    have hfeq : (fun s ↦ f (s + T)) = f := funext hf_per
    rw [zero_add, hfeq] at hcomp
    exact hcomp.symm
  rw [← hadj, hf_mean, zero_add, hshift]

private lemma ker_perQ_eq_range [Fact (0 < T)] :
    LinearMap.ker ((perQ T : PerSpace T →L[ℝ] PerSpace T) : PerSpace T →ₗ[ℝ] PerSpace T) =
      LinearMap.range (perL T) := by
  ext y
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, perQ_eq_zero_iff, LinearMap.mem_range]
  refine ⟨fun hmean ↦ ?_, ?_⟩
  · let g : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, evalReal T y s
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (evalReal T y t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right
        ((continuous_evalReal T y).intervalIntegrable 0 t)
        ((continuous_evalReal T y).stronglyMeasurableAtFilter _ _)
        (continuous_evalReal T y).continuousAt
    have hg_diff : Differentiable ℝ g := fun t ↦ (hg_deriv t).differentiableAt
    have hg_deriv_eq : deriv g = evalReal T y := funext fun t ↦ (hg_deriv t).deriv
    have hg_per : Function.Periodic g T :=
      periodic_primitive_of_mean_zero T (continuous_evalReal T y) (periodic_evalReal T y) hmean
    have hdg_eq : deriv (evalReal T (ofPeriodic T g hg_diff.continuous hg_per)) = evalReal T y :=
      hg_deriv_eq
    have hu_mem : ofPeriodic T g hg_diff.continuous hg_per ∈ perDomL T :=
      ⟨hg_diff, by rw [hdg_eq]; exact continuous_evalReal T y⟩
    refine ⟨⟨ofPeriodic T g hg_diff.continuous hg_per, hu_mem⟩, ?_⟩
    ext q
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
    change deriv g t = evalReal T y t
    rw [hg_deriv_eq]
  · rintro ⟨u, rfl⟩
    change ∫ s in (0 : ℝ)..T, deriv (evalReal T u.1) s = 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (u.2.1 t).hasDerivAt)
      (u.2.2.intervalIntegrable (0 : ℝ) T)]
    have hper0 : evalReal T u.1 T = evalReal T u.1 0 := by
      simpa using periodic_evalReal T u.1 0
    rw [hper0, sub_self]

private noncomputable def perKP [Fact (0 < T)] : LinearMap.range (perL T) →ₗ[ℝ] perDomL T where
  toFun y :=
    have hy_mean : ∫ s in (0 : ℝ)..T, evalReal T y.1 s = 0 := by
      rw [← perQ_eq_zero_iff T y.1]
      change (perQ T : PerSpace T →ₗ[ℝ] PerSpace T) y.1 = 0
      rw [← LinearMap.mem_ker, ker_perQ_eq_range]
      exact y.2
    let g : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, evalReal T y.1 s
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (evalReal T y.1 t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right
        ((continuous_evalReal T y.1).intervalIntegrable 0 t)
        ((continuous_evalReal T y.1).stronglyMeasurableAtFilter _ _)
        (continuous_evalReal T y.1).continuousAt
    have hg_diff : Differentiable ℝ g := fun t ↦ (hg_deriv t).differentiableAt
    have hg_deriv_eq : deriv g = evalReal T y.1 := funext fun t ↦ (hg_deriv t).deriv
    have hg_per : Function.Periodic g T :=
      periodic_primitive_of_mean_zero T (continuous_evalReal T y.1)
        (periodic_evalReal T y.1) hy_mean
    have hdg_eq : deriv (evalReal T (ofPeriodic T g hg_diff.continuous hg_per)) = evalReal T y.1 :=
      hg_deriv_eq
    ⟨ofPeriodic T g hg_diff.continuous hg_per,
      ⟨hg_diff, by rw [hdg_eq]; exact continuous_evalReal T y.1⟩⟩
  map_add' y₁ y₂ := by
    apply Subtype.ext; ext q
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
    change ∫ s in (0 : ℝ)..t, (evalReal T y₁.1 s + evalReal T y₂.1 s) =
      (∫ s in (0 : ℝ)..t, evalReal T y₁.1 s) + (∫ s in (0 : ℝ)..t, evalReal T y₂.1 s)
    exact intervalIntegral.integral_add
      ((continuous_evalReal T y₁.1).intervalIntegrable _ _)
      ((continuous_evalReal T y₂.1).intervalIntegrable _ _)
  map_smul' r y := by
    apply Subtype.ext; ext q
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
    change ∫ s in (0 : ℝ)..t, r * evalReal T y.1 s = r * ∫ s in (0 : ℝ)..t, evalReal T y.1 s
    exact intervalIntegral.integral_const_mul r _

private lemma evalReal_perKP [Fact (0 < T)] (y : LinearMap.range (perL T)) (t : ℝ) :
    evalReal T (perKP T y : PerSpace T) t = ∫ s in (0 : ℝ)..t, evalReal T y.1 s := rfl

private lemma perL_perKP [Fact (0 < T)] (y : LinearMap.range (perL T)) :
    perL T (perKP T y) = y.1 := by
  ext q
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hg_deriv : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, evalReal T y.1 s) (evalReal T y.1 t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_evalReal T y.1).intervalIntegrable 0 t)
      ((continuous_evalReal T y.1).stronglyMeasurableAtFilter _ _)
      (continuous_evalReal T y.1).continuousAt
  exact hg_deriv.deriv

private lemma perP_perKP [Fact (0 < T)] (y : LinearMap.range (perL T)) :
    perP T (perKP T y : PerSpace T) = 0 := by
  ext q
  change ∫ s in (0 : ℝ)..(0 : ℝ), evalReal T y.1 s = 0
  simp

private lemma perKP_perL [Fact (0 < T)] (u : perDomL T) :
    (perKP T ⟨perL T u, LinearMap.mem_range_self (perL T) u⟩ : PerSpace T) =
      (u : PerSpace T) - perP T (u : PerSpace T) := by
  ext q
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
  change ∫ s in (0 : ℝ)..t, deriv (evalReal T u.1) s = evalReal T u.1 t - evalReal T u.1 0
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (u.2.1 s).hasDerivAt)
    (u.2.2.intervalIntegrable (0 : ℝ) t)

private noncomputable def realEquivKerPerL [Fact (0 < T)] : ℝ ≃ₗ[ℝ] LinearMap.ker (perL T) where
  toFun c :=
    ⟨⟨BoundedContinuousFunction.const (AddCircle T) c,
      ⟨differentiable_const _, by
        change Continuous (deriv fun _ : ℝ ↦ c)
        rw [deriv_const']
        exact continuous_const⟩⟩, by
      rw [LinearMap.mem_ker]; ext q
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
      change deriv (fun _ : ℝ ↦ c) t = 0; simp⟩
  invFun u := evalReal T (u.1 : PerSpace T) 0
  left_inv c := rfl
  right_inv u := by
    apply Subtype.ext; apply Subtype.ext
    have hmem : (u.1 : PerSpace T) ∈ kerSubmodule (perL T) :=
      (mem_kerSubmodule_iff (perL T) _).mpr ⟨u.1, u.2, rfl⟩
    exact ((mem_kerSubmodule_perL_iff T _).mp hmem).symm
  map_add' c₁ c₂ := by apply Subtype.ext; apply Subtype.ext; ext q; rfl
  map_smul' r c := by apply Subtype.ext; apply Subtype.ext; ext q; rfl

private noncomputable def realEquivRangePerQ [Fact (0 < T)] :
    ℝ ≃ₗ[ℝ]
      LinearMap.range ((perQ T : PerSpace T →L[ℝ] PerSpace T) : PerSpace T →ₗ[ℝ] PerSpace T) where
  toFun c :=
    ⟨BoundedContinuousFunction.const (AddCircle T) c,
      ⟨BoundedContinuousFunction.const (AddCircle T) c, by
        have hT : 0 < T := Fact.out
        ext q
        change T⁻¹ * ∫ _ in (0 : ℝ)..T, c = c
        rw [intervalIntegral.integral_const]
        simp only [sub_zero, smul_eq_mul]
        field_simp [hT.ne']⟩⟩
  invFun y := evalReal T y.1 0
  left_inv c := rfl
  right_inv y := by
    apply Subtype.ext
    rcases y.2 with ⟨F, hF⟩
    change BoundedContinuousFunction.const (AddCircle T) (evalReal T y.1 0) = y.1
    rw [← hF]
    rfl
  map_add' c₁ c₂ := by apply Subtype.ext; ext q; rfl
  map_smul' r c := by apply Subtype.ext; ext q; rfl

private lemma isFredholmIndexZero_perL [Fact (0 < T)] : IsFredholmIndexZero (perL T) := by
  have hclosed : IsClosed (LinearMap.range (perL T) : Set (PerSpace T)) := by
    rw [← ker_perQ_eq_range]
    exact isClosed_singleton.preimage (perQ T).continuous
  have hfin_ker : FiniteDimensional ℝ (LinearMap.ker (perL T)) :=
    (realEquivKerPerL T).finiteDimensional
  have hquot_equiv : (PerSpace T ⧸ LinearMap.range (perL T)) ≃ₗ[ℝ]
      LinearMap.range ((perQ T : PerSpace T →L[ℝ] PerSpace T) : PerSpace T →ₗ[ℝ] PerSpace T) :=
    (Submodule.quotEquivOfEq _ _ (ker_perQ_eq_range T).symm).trans
      ((perQ T : PerSpace T →ₗ[ℝ] PerSpace T).quotKerEquivRange)
  have _ : FiniteDimensional ℝ
      (LinearMap.range ((perQ T : PerSpace T →L[ℝ] PerSpace T) : PerSpace T →ₗ[ℝ] PerSpace T)) :=
    (realEquivRangePerQ T).finiteDimensional
  have hfin_quot : FiniteDimensional ℝ (PerSpace T ⧸ LinearMap.range (perL T)) :=
    hquot_equiv.symm.finiteDimensional
  refine ⟨hclosed, hfin_ker, hfin_quot, ?_⟩
  rw [← (realEquivKerPerL T).finrank_eq, hquot_equiv.finrank_eq,
    ← (realEquivRangePerQ T).finrank_eq]

private noncomputable def perJ [Fact (0 < T)] :
    LinearMap.range ((perQ T : PerSpace T →L[ℝ] PerSpace T) : PerSpace T →ₗ[ℝ] PerSpace T) ≃L[ℝ]
      kerSubmodule (perL T) :=
  have h_eq :
      LinearMap.range ((perQ T : PerSpace T →L[ℝ] PerSpace T) : PerSpace T →ₗ[ℝ] PerSpace T) =
        kerSubmodule (perL T) := by
    ext x
    rw [mem_kerSubmodule_perL_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨F, rfl⟩
      rfl
    · intro hx
      refine ⟨BoundedContinuousFunction.const (AddCircle T) (evalReal T x 0), ?_⟩
      have hT : 0 < T := Fact.out
      ext q
      change T⁻¹ * ∫ _ in (0 : ℝ)..T, evalReal T x 0 = x q
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        show T⁻¹ * (T * evalReal T x 0) = evalReal T x 0 by field_simp [hT.ne']]
      exact congrArg (fun F : PerSpace T ↦ F q) hx.symm
  have _ : FiniteDimensional ℝ
      (LinearMap.range ((perQ T : PerSpace T →L[ℝ] PerSpace T) : PerSpace T →ₗ[ℝ] PerSpace T)) :=
    (realEquivRangePerQ T).finiteDimensional
  (LinearEquiv.ofEq _ _ h_eq).toContinuousLinearEquiv

private lemma perJ_coe [Fact (0 < T)] (z : LinearMap.range
    ((perQ T : PerSpace T →L[ℝ] PerSpace T) : PerSpace T →ₗ[ℝ] PerSpace T)) :
    (perJ T z : PerSpace T) = z.1 := rfl

private noncomputable def riccatiOp [Fact (0 < T)] (a b c : ℝ → ℝ) (ha_cont : Continuous a)
    (hb_cont : Continuous b) (hc_cont : Continuous c) (ha_per : Function.Periodic a T)
    (hb_per : Function.Periodic b T) (hc_per : Function.Periodic c T)
    (F : PerSpace T) : PerSpace T :=
  ofPeriodic T (fun t ↦ c t + b t * evalReal T F t + a t * evalReal T F t ^ 2)
    ((hc_cont.add (hb_cont.mul (continuous_evalReal T F))).add
      (ha_cont.mul ((continuous_evalReal T F).pow 2)))
    (fun t ↦ by simp [hc_per t, hb_per t, ha_per t, periodic_evalReal T F t])

private lemma evalReal_riccatiOp [Fact (0 < T)] (a b c : ℝ → ℝ) (ha_cont : Continuous a)
    (hb_cont : Continuous b) (hc_cont : Continuous c) (ha_per : Function.Periodic a T)
    (hb_per : Function.Periodic b T) (hc_per : Function.Periodic c T)
    (F : PerSpace T) (t : ℝ) :
    evalReal T (riccatiOp T a b c ha_cont hb_cont hc_cont ha_per hb_per hc_per F) t =
      c t + b t * evalReal T F t + a t * evalReal T F t ^ 2 := rfl

private lemma continuous_riccatiOp [Fact (0 < T)] (a b c : ℝ → ℝ) (ha_cont : Continuous a)
    (hb_cont : Continuous b) (hc_cont : Continuous c) (ha_per : Function.Periodic a T)
    (hb_per : Function.Periodic b T) (hc_per : Function.Periodic c T) :
    Continuous (riccatiOp T a b c ha_cont hb_cont hc_cont ha_per hb_per hc_per) := by
  let Ma : ℝ := ‖ofPeriodic T a ha_cont ha_per‖
  let Mb : ℝ := ‖ofPeriodic T b hb_cont hb_per‖
  rw [Metric.continuous_iff]
  intro F₀ ε hε
  let L₀ : ℝ := Mb + Ma * (2 * ‖F₀‖ + 1) + 1
  have hL₀ : 0 < L₀ := by positivity
  refine ⟨min 1 (ε / L₀), lt_min zero_lt_one (div_pos hε hL₀), fun F hF ↦ ?_⟩
  rw [dist_eq_norm] at hF ⊢
  have hF1 : ‖F - F₀‖ < 1 := lt_of_lt_of_le hF (min_le_left _ _)
  have hF_norm : ‖F‖ ≤ ‖F₀‖ + 1 := by
    calc ‖F‖ = ‖(F - F₀) + F₀‖ := by abel_nf
      _ ≤ ‖F - F₀‖ + ‖F₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖F₀‖ := add_le_add_left hF1.le _
      _ = ‖F₀‖ + 1 := add_comm _ _
  have hbound : ‖riccatiOp T a b c ha_cont hb_cont hc_cont ha_per hb_per hc_per F -
      riccatiOp T a b c ha_cont hb_cont hc_cont ha_per hb_per hc_per F₀‖ ≤ L₀ * ‖F - F₀‖ := by
    refine norm_le_of_forall_Icc T (mul_nonneg hL₀.le (norm_nonneg _)) fun t _ ↦ ?_
    change |(c t + b t * evalReal T F t + a t * evalReal T F t ^ 2) -
      (c t + b t * evalReal T F₀ t + a t * evalReal T F₀ t ^ 2)| ≤ L₀ * ‖F - F₀‖
    have hdiff_eq : (c t + b t * evalReal T F t + a t * evalReal T F t ^ 2) -
        (c t + b t * evalReal T F₀ t + a t * evalReal T F₀ t ^ 2) =
        (b t + a t * (evalReal T F t + evalReal T F₀ t)) *
          (evalReal T F t - evalReal T F₀ t) := by ring
    rw [hdiff_eq, abs_mul]
    have ha_t : |a t| ≤ Ma := abs_evalReal_le_norm T (ofPeriodic T a ha_cont ha_per) t
    have hb_t : |b t| ≤ Mb := abs_evalReal_le_norm T (ofPeriodic T b hb_cont hb_per) t
    have hsum_t : |evalReal T F t + evalReal T F₀ t| ≤ 2 * ‖F₀‖ + 1 := by
      calc |evalReal T F t + evalReal T F₀ t|
          ≤ |evalReal T F t| + |evalReal T F₀ t| := abs_add_le _ _
        _ ≤ ‖F‖ + ‖F₀‖ := add_le_add (abs_evalReal_le_norm T F t) (abs_evalReal_le_norm T F₀ t)
        _ ≤ (‖F₀‖ + 1) + ‖F₀‖ := add_le_add_left hF_norm _
        _ = 2 * ‖F₀‖ + 1 := by ring
    have hfac : |b t + a t * (evalReal T F t + evalReal T F₀ t)| ≤ L₀ := by
      calc |b t + a t * (evalReal T F t + evalReal T F₀ t)|
          ≤ |b t| + |a t| * |evalReal T F t + evalReal T F₀ t| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ Mb + Ma * (2 * ‖F₀‖ + 1) :=
            add_le_add hb_t (mul_le_mul ha_t hsum_t (abs_nonneg _) (norm_nonneg _))
        _ ≤ L₀ := by simp only [L₀]; linarith
    have hpt : |evalReal T F t - evalReal T F₀ t| ≤ ‖F - F₀‖ :=
      abs_evalReal_le_norm T (F - F₀) t
    exact mul_le_mul hfac hpt (abs_nonneg _) hL₀.le
  calc ‖riccatiOp T a b c ha_cont hb_cont hc_cont ha_per hb_per hc_per F -
        riccatiOp T a b c ha_cont hb_cont hc_cont ha_per hb_per hc_per F₀‖
      ≤ L₀ * ‖F - F₀‖ := hbound
    _ < L₀ * (ε / L₀) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hF (min_le_right _ _)) hL₀
    _ = ε := mul_div_cancel₀ ε hL₀.ne'

private lemma isLCompactOn_riccatiOp [Fact (0 < T)] (a b c : ℝ → ℝ) (ha_cont : Continuous a)
    (hb_cont : Continuous b) (hc_cont : Continuous c) (ha_per : Function.Periodic a T)
    (hb_per : Function.Periodic b T) (hc_per : Function.Periodic c T) {R : ℝ} (hR : 0 < R) :
    IsLCompactOn (perL T) (perQ T) (perQ_comp T) (ker_perQ_eq_range T) (perKP T)
      (riccatiOp T a b c ha_cont hb_cont hc_cont ha_per hb_per hc_per)
      (Metric.ball (0 : PerSpace T) R) := by
  have hT : 0 < T := Fact.out
  let N := riccatiOp T a b c ha_cont hb_cont hc_cont ha_per hb_per hc_per
  let Ω := Metric.ball (0 : PerSpace T) R
  let Ma : ℝ := ‖ofPeriodic T a ha_cont ha_per‖
  let Mb : ℝ := ‖ofPeriodic T b hb_cont hb_per‖
  let Mc : ℝ := ‖ofPeriodic T c hc_cont hc_per‖
  let K₀ : ℝ := Mc + Mb * R + Ma * R ^ 2
  have hK₀ : 0 ≤ K₀ := by positivity
  have hN_bound : ∀ F ∈ closure Ω, ‖N F‖ ≤ K₀ := by
    intro F hF
    have hF_norm : ‖F‖ ≤ R := by
      have hcl : closure Ω ⊆ Metric.closedBall (0 : PerSpace T) R :=
        Metric.closure_ball_subset_closedBall
      simpa using hcl hF
    refine norm_le_of_forall_Icc T hK₀ fun t _ ↦ ?_
    change |c t + b t * evalReal T F t + a t * evalReal T F t ^ 2| ≤ K₀
    have hFt : |evalReal T F t| ≤ R := (abs_evalReal_le_norm T F t).trans hF_norm
    calc |c t + b t * evalReal T F t + a t * evalReal T F t ^ 2|
        ≤ |c t| + |b t| * |evalReal T F t| + |a t| * |evalReal T F t| ^ 2 := by
          have h1 := abs_add_le (c t + b t * evalReal T F t) (a t * evalReal T F t ^ 2)
          have h2 := abs_add_le (c t) (b t * evalReal T F t)
          rw [abs_mul, abs_pow] at h1
          rw [abs_mul] at h2
          linarith
      _ ≤ Mc + Mb * R + Ma * R ^ 2 := by
          refine add_le_add (add_le_add
            (abs_evalReal_le_norm T (ofPeriodic T c hc_cont hc_per) t)
            (mul_le_mul (abs_evalReal_le_norm T (ofPeriodic T b hb_cont hb_per) t)
              hFt (abs_nonneg _) (norm_nonneg _)))
            (mul_le_mul (abs_evalReal_le_norm T (ofPeriodic T a ha_cont ha_per) t)
              (pow_le_pow_left₀ (abs_nonneg _) hFt 2) (by positivity) (norm_nonneg _))
  have hperQ_norm : ‖perQ T‖ ≤ 1 := by
    refine LinearMap.mkContinuous_norm_le _ zero_le_one _
  let Kop := rightInvComplComp (perL T) (perQ T) (perQ_comp T) (ker_perQ_eq_range T) (perKP T) N
  have hKop_lip : ∀ F₁ F₂ : PerSpace T, ‖Kop F₁ - Kop F₂‖ ≤ 2 * T * ‖N F₁ - N F₂‖ := by
    intro F₁ F₂
    refine norm_le_of_forall_Icc T (by positivity) fun t ht ↦ ?_
    have hdiff : evalReal T (Kop F₁ - Kop F₂) t =
        ∫ s in (0 : ℝ)..t, evalReal T ((N F₁ - perQ T (N F₁)) - (N F₂ - perQ T (N F₂))) s := by
      simp only [Kop, rightInvComplComp_apply]
      change (∫ s in (0 : ℝ)..t, evalReal T (N F₁ - perQ T (N F₁)) s) -
        (∫ s in (0 : ℝ)..t, evalReal T (N F₂ - perQ T (N F₂)) s) = _
      rw [← intervalIntegral.integral_sub
        ((continuous_evalReal T _).intervalIntegrable _ _)
        ((continuous_evalReal T _).intervalIntegrable _ _)]
      rfl
    rw [hdiff]
    have hnorm_sub : ‖(N F₁ - perQ T (N F₁)) - (N F₂ - perQ T (N F₂))‖ ≤ 2 * ‖N F₁ - N F₂‖ := by
      have heq : (N F₁ - perQ T (N F₁)) - (N F₂ - perQ T (N F₂)) =
          (N F₁ - N F₂) - perQ T (N F₁ - N F₂) := by rw [map_sub]; abel
      rw [heq]
      have hQle : ‖perQ T (N F₁ - N F₂)‖ ≤ ‖N F₁ - N F₂‖ :=
        ((perQ T).le_opNorm (N F₁ - N F₂)).trans
          (by simpa [one_mul] using mul_le_mul_of_nonneg_right hperQ_norm (norm_nonneg _))
      have htri := norm_sub_le (N F₁ - N F₂) (perQ T (N F₁ - N F₂))
      linarith
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * ‖N F₁ - N F₂‖)
      (a := (0 : ℝ)) (b := t) (f := evalReal T ((N F₁ - perQ T (N F₁)) - (N F₂ - perQ T (N F₂))))
      fun s _ ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_evalReal_le_norm T _ s).trans hnorm_sub
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hint
    calc |∫ s in (0 : ℝ)..t, evalReal T ((N F₁ - perQ T (N F₁)) - (N F₂ - perQ T (N F₂))) s|
        ≤ 2 * ‖N F₁ - N F₂‖ * t := hint
      _ ≤ 2 * ‖N F₁ - N F₂‖ * T :=
          mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ = 2 * T * ‖N F₁ - N F₂‖ := by ring
  refine ⟨?_, ?_, ?_⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨K₀, ?_⟩
    rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
    calc ‖perQ T (N F)‖ ≤ ‖perQ T‖ * ‖N F‖ := (perQ T).le_opNorm _
      _ ≤ 1 * ‖N F‖ := mul_le_mul_of_nonneg_right hperQ_norm (norm_nonneg _)
      _ ≤ K₀ := by rw [one_mul]; exact hN_bound F hF
  · refine Continuous.continuousOn ?_
    rw [Metric.continuous_iff]
    intro F₀ ε hε
    obtain ⟨δ, hδ, hN_cont⟩ := Metric.continuous_iff.mp
      (continuous_riccatiOp T a b c ha_cont hb_cont hc_cont ha_per hb_per hc_per)
      F₀ (ε / (2 * T + 1)) (div_pos hε (by positivity))
    refine ⟨δ, hδ, fun F hF ↦ ?_⟩
    have hNF := hN_cont F hF
    rw [dist_eq_norm] at hNF
    rw [dist_eq_norm]
    calc ‖Kop F - Kop F₀‖ ≤ 2 * T * ‖N F - N F₀‖ := hKop_lip F F₀
      _ ≤ (2 * T + 1) * ‖N F - N F₀‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (2 * T + 1) * (ε / (2 * T + 1)) := mul_lt_mul_of_pos_left hNF (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  · refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-(2 * T * K₀)) (2 * T * K₀))
      isCompact_Icc (Kop '' closure Ω) ?_ ?_
    · rintro _ q ⟨F, hF, rfl⟩
      have hmem : q ∈ ((↑) : ℝ → AddCircle T) '' Set.Icc (0 : ℝ) (0 + T) := by
        rw [AddCircle.coe_image_Icc_eq T 0]; exact mem_univ q
      obtain ⟨t, ht, rfl⟩ := hmem
      rw [zero_add] at ht
      have hsub_norm : ‖N F - perQ T (N F)‖ ≤ 2 * K₀ := by
        have hQle : ‖perQ T (N F)‖ ≤ ‖N F‖ :=
          ((perQ T).le_opNorm (N F)).trans
            (by simpa [one_mul] using mul_le_mul_of_nonneg_right hperQ_norm (norm_nonneg _))
        have htri := norm_sub_le (N F) (perQ T (N F))
        have hNF := hN_bound F hF
        linarith
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * K₀)
        (a := (0 : ℝ)) (b := t) (f := evalReal T (N F - perQ T (N F))) fun s _ ↦ by
          rw [Real.norm_eq_abs]; exact (abs_evalReal_le_norm T _ s).trans hsub_norm
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hint
      have habs : |evalReal T (Kop F) t| ≤ 2 * T * K₀ := by
        change |∫ s in (0 : ℝ)..t, evalReal T (N F - perQ T (N F)) s| ≤ 2 * T * K₀
        calc |∫ s in (0 : ℝ)..t, evalReal T (N F - perQ T (N F)) s|
            ≤ 2 * K₀ * t := hint
          _ ≤ 2 * K₀ * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
          _ = 2 * T * K₀ := by ring
      exact abs_le.mp habs
    · intro q₀
      rw [Metric.equicontinuousAt_iff_pair]
      intro ε hε
      obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective q₀
      let δ : ℝ := ε / (4 * K₀ + 2)
      have hδ : 0 < δ := div_pos hε (by positivity)
      let U : Set (AddCircle T) := ((↑) : ℝ → AddCircle T) '' Metric.ball t₀ δ
      have hU_open : IsOpen U :=
        QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball
      refine ⟨U, hU_open.mem_nhds ⟨t₀, Metric.mem_ball_self hδ, rfl⟩, ?_⟩
      rintro q₁ ⟨t₁, ht₁, rfl⟩ q₂ ⟨t₂, ht₂, rfl⟩ ⟨_, F, hF, rfl⟩
      rw [Real.dist_eq]
      have hsub_norm : ‖N F - perQ T (N F)‖ ≤ 2 * K₀ := by
        have hQle : ‖perQ T (N F)‖ ≤ ‖N F‖ :=
          ((perQ T).le_opNorm (N F)).trans
            (by simpa [one_mul] using mul_le_mul_of_nonneg_right hperQ_norm (norm_nonneg _))
        have htri := norm_sub_le (N F) (perQ T (N F))
        have hNF := hN_bound F hF
        linarith
      have hdiff_int : evalReal T (Kop F) t₁ - evalReal T (Kop F) t₂ =
          ∫ s in t₂..t₁, evalReal T (N F - perQ T (N F)) s := by
        change (∫ s in (0 : ℝ)..t₁, evalReal T (N F - perQ T (N F)) s) -
          (∫ s in (0 : ℝ)..t₂, evalReal T (N F - perQ T (N F)) s) = _
        have h := intervalIntegral.integral_add_adjacent_intervals
          ((continuous_evalReal T (N F - perQ T (N F))).intervalIntegrable (μ := volume) 0 t₂)
          ((continuous_evalReal T (N F - perQ T (N F))).intervalIntegrable (μ := volume) t₂ t₁)
        linarith
      change |evalReal T (Kop F) t₁ - evalReal T (Kop F) t₂| < ε
      rw [hdiff_int]
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * K₀)
        (a := t₂) (b := t₁) (f := evalReal T (N F - perQ T (N F))) fun s _ ↦ by
          rw [Real.norm_eq_abs]; exact (abs_evalReal_le_norm T _ s).trans hsub_norm
      rw [Real.norm_eq_abs] at hint
      rw [Metric.mem_ball, Real.dist_eq] at ht₁ ht₂
      have hdist12 : |t₁ - t₂| < 2 * δ := by
        have htri : |t₁ - t₂| ≤ |t₁ - t₀| + |t₂ - t₀| := by
          simpa [abs_sub_comm] using abs_sub_le t₁ t₀ t₂
        linarith
      calc |∫ s in t₂..t₁, evalReal T (N F - perQ T (N F)) s|
          ≤ 2 * K₀ * |t₁ - t₂| := hint
        _ ≤ (2 * K₀ + 1) * |t₁ - t₂| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (2 * K₀ + 1) * (2 * δ) := mul_lt_mul_of_pos_left hdist12 (by positivity)
        _ = ε := by simp only [δ]; field_simp; ring

end PeriodicBanachSetup

/-! ### 3. Repaired Theorem 1.4 via Mawhin's Continuation Theorem -/

/-- **Repaired Theorem 1.4 via Mawhin's continuation theorem**:
given `0 < T`, continuous `T`-periodic functions `a, b, c : ℝ → ℝ`, `0 < A`, `0 < b₀` with
`|a(t)| ≤ A`, `b₀ ≤ b(t)`, `∫_0^T c(t) dt = 0`, and the sharp forcing bound
`|c(t)| < b₀ ^ 2 / (4 * A)` on `[0, T]`, there exists a global `T`-periodic solution `x` of
`x' = c(t) + b(t) x + a(t) x ^ 2` satisfying:
1. `|x(t)| ≤ b₀ / (2 * A)` for all `t ∈ [0, T]`,
2. `(∃ t, c(t) ≠ 0) → (∃ t, x(t) ≠ 0)`, and
3. `(∀ t, a(t) = 0) ∨ (∀ t, c(t) = 0) → ∫_0^T a(t) x(t) dt = 0`. -/
theorem thm1_4_repaired_mawhin {T A b₀ : ℝ} {a b c : ℝ → ℝ}
    (hT : 0 < T) (ha_cont : Continuous a) (hb_cont : Continuous b) (hc_cont : Continuous c)
    (ha_per : Function.Periodic a T) (hb_per : Function.Periodic b T)
    (hc_per : Function.Periodic c T)
    (hA : 0 < A) (hb₀ : 0 < b₀)
    (ha_bd : ∀ t, |a t| ≤ A) (hb_bd : ∀ t, b₀ ≤ b t)
    (hc_mean : ∫ t in (0 : ℝ)..T, c t = 0)
    (hc_bd : ∀ t ∈ Set.Icc (0 : ℝ) T, |c t| < b₀ ^ 2 / (4 * A)) :
    ∃ x : ℝ → ℝ, ODE.IsRiccatiSol c b a x ∧ Function.Periodic x T ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, |x t| ≤ b₀ / (2 * A)) ∧
      ((∃ t, c t ≠ 0) → ∃ t, x t ≠ 0) ∧
      ((∀ t, a t = 0) ∨ (∀ t, c t = 0) → ∫ t in (0 : ℝ)..T, a t * x t = 0) := by
  by_cases hc_zero : ∀ t, c t = 0
  · refine ⟨fun _ ↦ 0, ?_, fun _ ↦ rfl, ?_, ?_, ?_⟩
    · rw [ODE.isRiccatiSol_iff]
      intro t
      simpa [hc_zero t] using hasDerivAt_const t (0 : ℝ)
    · intro _ _
      rw [abs_zero]
      positivity
    · rintro ⟨t, ht⟩
      exact absurd (hc_zero t) ht
    · intro _
      simp
  · have hT_fact : Fact (0 < T) := ⟨hT⟩
    let R : ℝ := b₀ / (2 * A)
    have hR : 0 < R := div_pos hb₀ (by positivity)
    let Ω : Set (PerSpace T) := Metric.ball 0 R
    let N := riccatiOp T a b c ha_cont hb_cont hc_cont ha_per hb_per hc_per
    have h_homotopy : ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ u : perDomL T,
        (u : PerSpace T) ∈ frontier Ω → perL T u ≠ lam • N (u : PerSpace T) := by
      intro lam hlam u hu_fr hEq
      have hu_norm : ‖(u : PerSpace T)‖ = R := by
        have hsp := Metric.frontier_ball_subset_sphere (x := (0 : PerSpace T)) (ε := R) hu_fr
        simpa [Metric.mem_sphere] using hsp
      obtain ⟨t_star, ht_star, habs_star⟩ := exists_mem_Icc_abs_evalReal_eq_norm T (u : PerSpace T)
      rw [hu_norm] at habs_star
      have hmax : IsMaxOn (fun t ↦ evalReal T (u : PerSpace T) t ^ 2) univ t_star := by
        intro t _
        have hle : |evalReal T (u : PerSpace T) t| ≤ R :=
          (abs_evalReal_le_norm T (u : PerSpace T) t).trans hu_norm.le
        calc evalReal T (u : PerSpace T) t ^ 2 = |evalReal T (u : PerSpace T) t| ^ 2 :=
              (sq_abs _).symm
          _ ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
          _ = |evalReal T (u : PerSpace T) t_star| ^ 2 := by rw [habs_star]
          _ = evalReal T (u : PerSpace T) t_star ^ 2 := sq_abs _
      have hsq_deriv : HasDerivAt (fun t ↦ evalReal T (u : PerSpace T) t ^ 2)
          (2 * evalReal T (u : PerSpace T) t_star * deriv (evalReal T (u : PerSpace T)) t_star)
          t_star := by
        simpa [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_assoc] using
          ((u.2.1 t_star).hasDerivAt.fun_pow 2)
      have hderiv_zero :
          2 * evalReal T (u : PerSpace T) t_star * deriv (evalReal T (u : PerSpace T)) t_star = 0 :=
        (hmax.isLocalMax Filter.univ_mem).hasDerivAt_eq_zero hsq_deriv
      have hu_star_ne : evalReal T (u : PerSpace T) t_star ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at habs_star
        linarith
      have hdu_zero : deriv (evalReal T (u : PerSpace T)) t_star = 0 :=
        (mul_eq_zero.mp hderiv_zero).resolve_left (mul_ne_zero two_ne_zero hu_star_ne)
      have hode_star : deriv (evalReal T (u : PerSpace T)) t_star =
          lam * (c t_star + b t_star * evalReal T (u : PerSpace T) t_star +
            a t_star * evalReal T (u : PerSpace T) t_star ^ 2) :=
        congrArg (fun F : PerSpace T ↦ evalReal T F t_star) hEq
      rw [hdu_zero] at hode_star
      have hquad_zero : c t_star + b t_star * evalReal T (u : PerSpace T) t_star +
          a t_star * evalReal T (u : PerSpace T) t_star ^ 2 = 0 :=
        (mul_eq_zero.mp hode_star.symm).resolve_left hlam.1.ne'
      have hbal : b t_star * evalReal T (u : PerSpace T) t_star =
          -(c t_star + a t_star * evalReal T (u : PerSpace T) t_star ^ 2) := by
        linarith
      have hlower : b₀ * R ≤ |b t_star * evalReal T (u : PerSpace T) t_star| := by
        rw [abs_mul, habs_star, abs_of_pos (lt_of_lt_of_le hb₀ (hb_bd t_star))]
        exact mul_le_mul_of_nonneg_right (hb_bd t_star) hR.le
      have hupper : |b t_star * evalReal T (u : PerSpace T) t_star| <
          b₀ ^ 2 / (4 * A) + A * R ^ 2 := by
        rw [hbal, abs_neg]
        calc |c t_star + a t_star * evalReal T (u : PerSpace T) t_star ^ 2|
            ≤ |c t_star| + |a t_star| * |evalReal T (u : PerSpace T) t_star| ^ 2 := by
              have h := abs_add_le (c t_star) (a t_star * evalReal T (u : PerSpace T) t_star ^ 2)
              rwa [abs_mul, abs_pow] at h
          _ < b₀ ^ 2 / (4 * A) + A * R ^ 2 := by
              rw [habs_star]
              exact add_lt_add_of_lt_of_le (hc_bd t_star ht_star)
                (mul_le_mul_of_nonneg_right (ha_bd t_star) (sq_nonneg R))
      have hident : b₀ * R = b₀ ^ 2 / (4 * A) + A * R ^ 2 := by
        simp only [R]; field_simp [hA.ne']; ring
      linarith
    have hker_eval : ∀ r : ℝ,
        evalReal T (perQ T (N (BoundedContinuousFunction.const (AddCircle T) r))) 0 =
          T⁻¹ * (r * ∫ s in (0 : ℝ)..T, (b s + a s * r)) := by
      intro r
      change T⁻¹ * ∫ s in (0 : ℝ)..T, (c s + b s * r + a s * r ^ 2) =
        T⁻¹ * (r * ∫ s in (0 : ℝ)..T, (b s + a s * r))
      have hint1 := intervalIntegral.integral_add (μ := volume)
        (hc_cont.intervalIntegrable 0 T)
        (((hb_cont.mul (continuous_const (y := r))).add
          (ha_cont.mul (continuous_const (y := r ^ 2)))).intervalIntegrable 0 T)
      change ∫ s in (0 : ℝ)..T, (c s + (b s * r + a s * r ^ 2)) =
        (∫ s in (0 : ℝ)..T, c s) + ∫ s in (0 : ℝ)..T, (b s * r + a s * r ^ 2) at hint1
      have hrew : (fun s ↦ c s + b s * r + a s * r ^ 2) =
          (fun s ↦ c s + (b s * r + a s * r ^ 2)) := by ext s; ring
      rw [hrew, hint1, hc_mean, zero_add]
      have hfac : (fun s ↦ b s * r + a s * r ^ 2) = (fun s ↦ r * (b s + a s * r)) := by
        ext s; ring
      rw [hfac, intervalIntegral.integral_const_mul]
    have hker_pos : 0 <
        evalReal T (perQ T (N (BoundedContinuousFunction.const (AddCircle T) R))) 0 := by
      rw [hker_eval R]
      have hint_pos : 0 < ∫ s in (0 : ℝ)..T, (b s + a s * R) := by
        have hlow : ∀ s ∈ Set.Icc (0 : ℝ) T, b₀ / 2 ≤ b s + a s * R := by
          intro s _
          have habs : |a s * R| ≤ A * R := by
            rw [abs_mul, abs_of_pos hR]
            exact mul_le_mul_of_nonneg_right (ha_bd s) hR.le
          have hAR : A * R = b₀ / 2 := by simp only [R]; field_simp [hA.ne']
          linarith [hb_bd s, (abs_le.mp habs).1]
        have hmono := intervalIntegral.integral_mono_on (μ := volume) hT.le
          ((continuous_const (y := b₀ / 2)).intervalIntegrable 0 T)
          ((hb_cont.add (ha_cont.mul (continuous_const (y := R)))).intervalIntegrable 0 T) hlow
        change (∫ _ in (0 : ℝ)..T, b₀ / 2) ≤ ∫ s in (0 : ℝ)..T, (b s + a s * R) at hmono
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
        linarith [mul_pos hT (half_pos hb₀)]
      exact mul_pos (inv_pos.mpr hT) (mul_pos hR hint_pos)
    have hker_neg :
        evalReal T (perQ T (N (BoundedContinuousFunction.const (AddCircle T) (-R)))) 0 < 0 := by
      rw [hker_eval (-R)]
      have hint_pos : 0 < ∫ s in (0 : ℝ)..T, (b s + a s * (-R)) := by
        have hlow : ∀ s ∈ Set.Icc (0 : ℝ) T, b₀ / 2 ≤ b s + a s * (-R) := by
          intro s _
          have habs : |a s * (-R)| ≤ A * R := by
            rw [abs_mul, abs_neg, abs_of_pos hR]
            exact mul_le_mul_of_nonneg_right (ha_bd s) hR.le
          have hAR : A * R = b₀ / 2 := by simp only [R]; field_simp [hA.ne']
          linarith [hb_bd s, (abs_le.mp habs).1]
        have hmono := intervalIntegral.integral_mono_on (μ := volume) hT.le
          ((continuous_const (y := b₀ / 2)).intervalIntegrable 0 T)
          ((hb_cont.add (ha_cont.mul (continuous_const (y := -R)))).intervalIntegrable 0 T) hlow
        change (∫ _ in (0 : ℝ)..T, b₀ / 2) ≤ ∫ s in (0 : ℝ)..T, (b s + a s * (-R)) at hmono
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
        linarith [mul_pos hT (half_pos hb₀)]
      have hneg_mul : (-R) * ∫ s in (0 : ℝ)..T, (b s + a s * (-R)) < 0 :=
        mul_neg_of_neg_of_pos (neg_lt_zero.mpr hR) hint_pos
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hT) hneg_mul
    have hker_boundary : ∀ z : kerSubmodule (perL T), (z : PerSpace T) ∈ frontier Ω →
        evalReal T (z : PerSpace T) 0 = R ∨ evalReal T (z : PerSpace T) 0 = -R := by
      intro z hz_fr
      have hz_norm : ‖(z : PerSpace T)‖ = R := by
        have hsp := Metric.frontier_ball_subset_sphere (x := (0 : PerSpace T)) (ε := R) hz_fr
        simpa [Metric.mem_sphere] using hsp
      have hz_const := (mem_kerSubmodule_perL_iff T (z : PerSpace T)).mp z.2
      have habs_r : |evalReal T (z : PerSpace T) 0| = R := by
        refine le_antisymm ((abs_evalReal_le_norm T _ 0).trans hz_norm.le) ?_
        rw [← hz_norm]
        refine norm_le_of_forall_Icc T (abs_nonneg _) fun t _ ↦ ?_
        have heq : evalReal T (z : PerSpace T) t = evalReal T (z : PerSpace T) 0 :=
          congrArg (fun F : PerSpace T ↦ evalReal T F t) hz_const
        rw [heq]
      exact abs_eq hR.le |>.mp habs_r
    have h_ker_ne : ∀ x ∈ (kerSubmodule (perL T) : Set (PerSpace T)) ∩ frontier Ω,
        perQ T (N x) ≠ 0 := by
      rintro x ⟨hx_ker, hx_fr⟩ hQ0
      have hx_const := (mem_kerSubmodule_perL_iff T x).mp hx_ker
      rcases hker_boundary ⟨x, hx_ker⟩ hx_fr with hr | hr
      · have hxeq : x = BoundedContinuousFunction.const (AddCircle T) R := by
          rw [hx_const, hr]
        rw [hxeq] at hQ0
        have hval :
            evalReal T (perQ T (N (BoundedContinuousFunction.const (AddCircle T) R))) 0 = 0 :=
          congrArg (fun F : PerSpace T ↦ evalReal T F 0) hQ0
        linarith
      · have hxeq : x = BoundedContinuousFunction.const (AddCircle T) (-R) := by
          rw [hx_const, hr]
        rw [hxeq] at hQ0
        have hval :
            evalReal T (perQ T (N (BoundedContinuousFunction.const (AddCircle T) (-R)))) 0 = 0 :=
          congrArg (fun F : PerSpace T ↦ evalReal T F 0) hQ0
        linarith
    have _ : FiniteDimensional ℝ (kerSubmodule (perL T)) :=
      (isFredholmIndexZero_perL T).finiteDimensional_kerSubmodule
    let Ωker : Set (kerSubmodule (perL T)) := {z | (z : PerSpace T) ∈ Ω}
    have hΩker_eq : Ωker = Metric.ball (0 : kerSubmodule (perL T)) R := by
      ext z; simp [Ωker, Ω, Submodule.norm_coe]
    let fKer : kerSubmodule (perL T) → kerSubmodule (perL T) := fun z ↦
      perJ T ⟨perQ T (N (z : PerSpace T)),
        LinearMap.mem_range_self
          ((perQ T : PerSpace T →L[ℝ] PerSpace T) : PerSpace T →ₗ[ℝ] PerSpace T)
          (N (z : PerSpace T))⟩
    let H : ℝ → kerSubmodule (perL T) → kerSubmodule (perL T) :=
      fun μ z ↦ (1 - μ) • z + μ • fKer z
    have hH_cont : ContinuousOn (fun p : ℝ × kerSubmodule (perL T) ↦ H p.1 p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ closure Ωker) := by
      have hfKer_cont : Continuous fKer :=
        (perJ T).continuous.comp (Topology.IsInducing.subtypeVal.continuous_iff.mpr
          ((perQ T).continuous.comp
            ((continuous_riccatiOp T a b c ha_cont hb_cont hc_cont ha_per hb_per hc_per).comp
              continuous_subtype_val)))
      refine (((continuous_const.sub continuous_fst).smul continuous_snd).add
        (continuous_fst.smul (hfKer_cont.comp continuous_snd))).continuousOn
    have hH_fr : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ frontier Ωker, H μ z ≠ 0 := by
      intro μ hμ z hz_fr hH0
      rw [hΩker_eq] at hz_fr
      have hz_fr_full : (z : PerSpace T) ∈ frontier Ω := by
        have hsp := Metric.frontier_ball_subset_sphere
          (x := (0 : kerSubmodule (perL T))) (ε := R) hz_fr
        have hnorm : ‖(z : PerSpace T)‖ = R := by
          simpa [Metric.mem_sphere, Submodule.norm_coe] using hsp
        rw [frontier_ball (0 : PerSpace T) hR.ne', Metric.mem_sphere, dist_zero_right]
        exact hnorm
      have hval0 : (1 - μ) * evalReal T (z : PerSpace T) 0 +
          μ * evalReal T (perQ T (N (z : PerSpace T))) 0 = 0 :=
        congrArg (fun w : kerSubmodule (perL T) ↦ evalReal T (w : PerSpace T) 0) hH0
      have hz_const := (mem_kerSubmodule_perL_iff T (z : PerSpace T)).mp z.2
      rcases hker_boundary z hz_fr_full with hr | hr
      · have hzeq : (z : PerSpace T) = BoundedContinuousFunction.const (AddCircle T) R := by
          rw [hz_const, hr]
        rw [hr, hzeq] at hval0
        have h1 : 0 ≤ (1 - μ) * R := mul_nonneg (sub_nonneg.mpr hμ.2) hR.le
        have h2 :
            0 ≤ μ * evalReal T (perQ T (N (BoundedContinuousFunction.const (AddCircle T) R))) 0 :=
          mul_nonneg hμ.1 hker_pos.le
        rcases eq_or_lt_of_le hμ.1 with rfl | hμ_pos
        · linarith
        · linarith [mul_pos hμ_pos hker_pos]
      · have hzeq : (z : PerSpace T) = BoundedContinuousFunction.const (AddCircle T) (-R) := by
          rw [hz_const, hr]
        rw [hr, hzeq] at hval0
        rcases eq_or_lt_of_le hμ.1 with rfl | hμ_pos
        · linarith
        · have h1 : (1 - μ) * (-R) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hμ.2) (neg_nonpos.mpr hR.le)
          have h2 :
              μ *
                evalReal T (perQ T (N (BoundedContinuousFunction.const (AddCircle T) (-R)))) 0 <
                0 :=
            mul_neg_of_pos_of_neg hμ_pos hker_neg
          linarith
    have hH0 : H 0 = id := by ext z : 1; simp [H]
    have hH1 : H 1 = fKer := by ext z : 1; simp [H]
    have h_deg : brouwerDegreeKer fKer Ωker ≠ 0 := by
      rw [← hH1, ← brouwerDegreeKer_homotopy
        (hΩker_eq ▸ Metric.isOpen_ball) (hΩker_eq ▸ Metric.isBounded_ball) hH_cont hH_fr,
        hH0, hΩker_eq, brouwerDegreeKer_id_ball hR]
      exact one_ne_zero
    obtain ⟨u, hu_cl, hu_eq⟩ := mawhin_continuation_theorem
      (isFredholmIndexZero_perL T) (perP_comp T) (range_perP_eq_kerSubmodule T)
      (perQ_comp T) (ker_perQ_eq_range T)
      (perL_perKP T) (perP_perKP T) (perKP_perL T) (perJ T)
      Metric.isOpen_ball Metric.isBounded_ball
      (continuous_riccatiOp T a b c ha_cont hb_cont hc_cont ha_per hb_per hc_per).continuousOn
      (isLCompactOn_riccatiOp T a b c ha_cont hb_cont hc_cont ha_per hb_per hc_per hR)
      h_homotopy h_ker_ne h_deg
    let x : ℝ → ℝ := evalReal T (u : PerSpace T)
    have hx_sol : ODE.IsRiccatiSol c b a x := by
      rw [ODE.isRiccatiSol_iff]
      intro t
      have hdt : deriv x t = c t + b t * x t + a t * x t ^ 2 :=
        congrArg (fun F : PerSpace T ↦ evalReal T F t) hu_eq
      rw [← hdt]
      exact (u.2.1 t).hasDerivAt
    have hx_bd : ∀ t ∈ Set.Icc (0 : ℝ) T, |x t| ≤ b₀ / (2 * A) := by
      intro t _
      have hu_norm : ‖(u : PerSpace T)‖ ≤ R := by
        simpa [Ω, Metric.mem_closedBall] using Metric.closure_ball_subset_closedBall hu_cl
      exact (abs_evalReal_le_norm T (u : PerSpace T) t).trans hu_norm
    refine ⟨x, hx_sol, periodic_evalReal T (u : PerSpace T), hx_bd, ?_, ?_⟩
    · intro _
      by_contra hx_all0
      push Not at hx_all0
      apply hc_zero
      intro t
      have hd0 : deriv x t = 0 := by
        have hxeq : x = fun _ ↦ 0 := funext hx_all0
        rw [hxeq]; simp
      have hode : deriv x t = c t + b t * x t + a t * x t ^ 2 :=
        congrArg (fun F : PerSpace T ↦ evalReal T F t) hu_eq
      rw [hd0, hx_all0 t] at hode
      linarith
    · rintro (ha_all0 | hc_all0)
      · simp [ha_all0]
      · exact absurd hc_all0 hc_zero

end Papers.arxiv_1705_02373
