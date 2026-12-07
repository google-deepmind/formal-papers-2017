module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson L. A. de Araujo, Abílio Lemos,
   Alexandre Miranda Alves, Kennedy Martins Pedroso, "Some results on Ricatti Equations, Floquet
   Theory and Applications", arXiv:1705.02373v3, https://arxiv.org/abs/1705.02373v3. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1705_02373.OrthogonalRiccatiMultipliers
public import Papers.arxiv_1705_02373.FloquetStability

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Planar Periodic Linear System Example (Example 1)

This module formalizes Example 1 (system Eq. (24)) of Araujo, Lemos, Alves, and Pedroso
(`arXiv:1705.02373v3`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1705_02373.ex1Coef`: the periodic off-diagonal coupling
  `a(t) = ((α + 1) sin t) / (β + cos t)`.
* `Papers.arxiv_1705_02373.ex1_literal_counterexample`: counterexample refuting the literal
  claims of Example 1 (`A = 500`, `B = 1`, `α = 39999`, `β = 2`, `m = 0`), showing a real Floquet
  multiplier `> 1`, failure of uniform asymptotic stability, and failure of both claimed
  multipliers `exp(-2π A) exp(∫ m)` and `exp(-2π B) exp(∫ m)`.
* `Papers.arxiv_1705_02373.ex1_alpha_neg_one`: unconditional exact specialization at `α = -1`,
  where `a ≡ 0`, the associated Riccati equation has an explicit `2π`-periodic solution, the
  paper's multiplier formulas hold for all `β > 1`, `A - B > 0`, and continuous `2π`-periodic `m`,
  and uniform asymptotic stability is characterized by `∫_0^{2π} m < 2π B` (and `< 2π A`).
* `Papers.arxiv_1705_02373.ex1_repaired`: sharp general-`α` repair via `thm1_5_repaired` under
  `4 * |α + 1| / (β - 1) < (A - B) ^ 2`, giving a `2π`-periodic solution of the swapped
  associated Riccati equation, exact Floquet multiplier factorization, two-sided multiplier
  bounds, exact reduction when `∫_0^{2π} sin t * ρ(t) dt = 0` or `α = -1`, and uniform asymptotic
  stability under the strengthened threshold.

## Source correspondence

- Specification file: `arXiv:1705.02373v3` (`main.tex`, Section 4, Example 1, Eq. (24),
  lines 626–660).

## Formalization notes

- Because Example 1 applies Theorems 1.4 and 1.5 without a smallness hypothesis on `|α + 1|`
  relative to `(A - B)^2`, and also writes `+(A - B) y` in the associated Riccati equation instead
  of `(m(t) - A) - (m(t) - B) = B - A`, the literal multiplier formulas and stability claim fail for
  large positive `α` (`ex1_literal_counterexample`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Polynomial Real Set Topology
open scoped Matrix Matrix.Norms.Operator

namespace Papers.arxiv_1705_02373

/-! ### 1. Coupling Coefficient and Shared Helpers -/

/-- Periodic off-diagonal coupling `a(t) = ((α + 1) * sin t) / (β + cos t)` of Example 1. -/
@[expose] noncomputable def ex1Coef (α β : ℝ) (t : ℝ) : ℝ :=
  (α + 1) * Real.sin t / (β + Real.cos t)

/-- Unfolded formula for `ex1Coef`. -/
theorem ex1Coef_def (α β t : ℝ) :
    ex1Coef α β t = (α + 1) * Real.sin t / (β + Real.cos t) := rfl

/-- At `α = -1`, the coupling `ex1Coef (-1) β t` vanishes identically. -/
@[simp, grind =] theorem ex1Coef_neg_one (β t : ℝ) : ex1Coef (-1) β t = 0 := by
  simp [ex1Coef]

/-- Odd symmetry `ex1Coef α β (-t) = -ex1Coef α β t`. -/
theorem ex1Coef_neg (α β t : ℝ) : ex1Coef α β (-t) = -ex1Coef α β t := by
  simp only [ex1Coef, Real.sin_neg, Real.cos_neg]
  ring

/-- Continuity of `ex1Coef α β` for `1 < β`. -/
theorem continuous_ex1Coef {α β : ℝ} (hβ : 1 < β) : Continuous (ex1Coef α β) := by
  refine (continuous_const.mul Real.continuous_sin).div (continuous_const.add Real.continuous_cos)
    fun t ↦ ?_
  linarith [Real.neg_one_le_cos t]

/-- `2π`-periodicity of `ex1Coef α β`. -/
theorem periodic_ex1Coef (α β : ℝ) : Function.Periodic (ex1Coef α β) (2 * Real.pi) := fun t ↦ by
  simp [ex1Coef, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Zero-mean property `∫_0^{2π} ex1Coef α β t dt = 0` for `1 < β`. -/
theorem integral_ex1Coef_two_pi {α β : ℝ} (hβ : 1 < β) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), ex1Coef α β t = 0 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ -((α + 1) * Real.log (β + Real.cos s)))
      (ex1Coef α β t) t := by
    intro t
    have hpos : 0 < β + Real.cos t := by linarith [Real.neg_one_le_cos t]
    have hcos : HasDerivAt (fun s ↦ β + Real.cos s) (-Real.sin t) t :=
      ((hasDerivAt_const t β).add (Real.hasDerivAt_cos t)).congr_deriv (by ring)
    refine ((hcos.log hpos.ne').const_mul (α + 1)).neg.congr_deriv ?_
    simp only [ex1Coef]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((continuous_ex1Coef hβ).intervalIntegrable 0 (2 * Real.pi))]
  simp [Real.cos_two_pi]

/-- Uniform pointwise bound `|ex1Coef α β t| ≤ |α + 1| / (β - 1)` for `1 < β`. -/
theorem abs_ex1Coef_le {α β : ℝ} (hβ : 1 < β) (t : ℝ) :
    |ex1Coef α β t| ≤ |α + 1| / (β - 1) := by
  have hden : β - 1 ≤ β + Real.cos t := by linarith [Real.neg_one_le_cos t]
  have hden_pos : 0 < β - 1 := sub_pos.mpr hβ
  rw [ex1Coef, abs_div, abs_mul, abs_of_pos (lt_of_lt_of_le hden_pos hden)]
  calc |α + 1| * |Real.sin t| / (β + Real.cos t)
      ≤ |α + 1| * 1 / (β + Real.cos t) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) (abs_nonneg _))
          (lt_of_lt_of_le hden_pos hden).le
    _ ≤ |α + 1| / (β - 1) := by
        rw [mul_one]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hden

private lemma integral_abs_sin_two_pi :
    ∫ t in (0 : ℝ)..(2 * Real.pi), |Real.sin t| = 4 := by
  have h1 : ∫ t in (0 : ℝ)..Real.pi, |Real.sin t| = 2 := by
    have heq : EqOn (fun t ↦ |Real.sin t|) Real.sin (Set.uIcc 0 Real.pi) := fun t ht ↦ by
      rw [Set.uIcc_of_le Real.pi_pos.le] at ht
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
    rw [intervalIntegral.integral_congr heq, integral_sin, Real.cos_zero, Real.cos_pi]
    norm_num
  have h2 : ∫ t in Real.pi..(2 * Real.pi), |Real.sin t| = 2 := by
    have heq : EqOn (fun t ↦ |Real.sin t|) (fun t ↦ -Real.sin t)
        (Set.uIcc Real.pi (2 * Real.pi)) := fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
      have hneg : Real.sin t ≤ 0 := by
        have hsin : Real.sin t = -Real.sin (t - Real.pi) := by rw [Real.sin_sub_pi, neg_neg]
        rw [hsin, neg_nonpos]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
      exact abs_of_nonpos hneg
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_neg, integral_sin,
      Real.cos_pi, Real.cos_two_pi]
    norm_num
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (Real.continuous_sin.abs.intervalIntegrable 0 Real.pi)
    (Real.continuous_sin.abs.intervalIntegrable Real.pi (2 * Real.pi))
  rw [← hadj, h1, h2]
  norm_num

private lemma charpoly_of_periodic_assocRiccatiSol {T : ℝ} {p₁₁ p₁₂ p₂₁ p₂₂ σ : ℝ → ℝ}
    (hT : 0 < T) (hp₁₁ : Continuous p₁₁) (hp₁₂ : Continuous p₁₂)
    (hp₂₁ : Continuous p₂₁) (hp₂₂ : Continuous p₂₂)
    (hp₁₁_per : Function.Periodic p₁₁ T) (hp₁₂_per : Function.Periodic p₁₂ T)
    (hp₂₁_per : Function.Periodic p₂₁ T) (hp₂₂_per : Function.Periodic p₂₂ T)
    (hσ_sol : IsAssocRiccatiSol p₁₁ p₁₂ p₂₁ p₂₂ σ) (hσ_per : Function.Periodic σ T) :
    let lam₁ : ℝ := Real.exp (∫ t in (0 : ℝ)..T, (p₂₂ t + p₂₁ t * σ t))
    let lam₂ : ℝ := Real.exp (∫ t in (0 : ℝ)..T, (p₁₁ t - p₂₁ t * σ t))
    (Polynomial.X - Polynomial.C (lam₁ : ℂ)) * (Polynomial.X - Polynomial.C (lam₂ : ℂ)) =
      ((TauCeti.monodromyOp (planarMatrix p₁₁ p₁₂ p₂₁ p₂₂) T 0).map
        Complex.ofReal).charpoly := by
  dsimp only
  set lam₁ : ℝ := Real.exp (∫ t in (0 : ℝ)..T, (p₂₂ t + p₂₁ t * σ t))
  set lam₂ : ℝ := Real.exp (∫ t in (0 : ℝ)..T, (p₁₁ t - p₂₁ t * σ t))
  let P := planarMatrix p₁₁ p₁₂ p₂₁ p₂₂
  have hP_cont : Continuous P := continuous_planarMatrix hp₁₁ hp₁₂ hp₂₁ hp₂₂
  have hP_per : Function.Periodic P T := periodic_planarMatrix hp₁₁_per hp₁₂_per hp₂₁_per hp₂₂_per
  have hσ_cont : Continuous σ := hσ_sol.continuous
  have hprod_real : lam₁ * lam₂ = Real.exp (∫ t in (0 : ℝ)..T, (p₁₁ t + p₂₂ t)) := by
    simp only [lam₁, lam₂, ← Real.exp_add]
    congr 1
    rw [← intervalIntegral.integral_add (μ := volume)
      (f := fun t ↦ p₂₂ t + p₂₁ t * σ t) (g := fun t ↦ p₁₁ t - p₂₁ t * σ t)
      ((hp₂₂.add (hp₂₁.mul hσ_cont)).intervalIntegrable 0 T)
      ((hp₁₁.sub (hp₂₁.mul hσ_cont)).intervalIntegrable 0 T)]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hmult1 : IsFloquetMultiplier p₁₁ p₁₂ p₂₁ p₂₂ T (lam₁ : ℂ) := by
    have hp3 := prop1_1_part3 hp₁₁ hp₁₂ hp₂₁ hp₂₂ hT zero_lt_one hp₂₁_per hp₂₂_per
      hσ_sol (by simpa using hσ_per)
    have hmult' := hp3.2
    rw [Nat.cast_one, one_mul, mul_inv_cancel_left₀ hT.ne'] at hmult'
    have hexp_eq : Real.exp (∫ s in (0 : ℝ)..T, (p₂₁ s * σ s + p₂₂ s)) = lam₁ := by
      simp only [lam₁]
      congr 1
      exact intervalIntegral.integral_congr fun s _ ↦ add_comm _ _
    rwa [hexp_eq] at hmult'
  let tr : ℂ := ((TauCeti.monodromyOp P T 0).map Complex.ofReal).trace
  let det : ℂ := ((TauCeti.monodromyOp P T 0).map Complex.ofReal).det
  have heval1 : (lam₁ : ℂ) ^ 2 - tr * (lam₁ : ℂ) + det = 0 := by
    have h := isFloquetMultiplier_iff.mp hmult1
    rw [Matrix.charpoly_fin_two] at h
    simpa [tr, det] using h
  have hdet_eq : det = (lam₁ : ℂ) * (lam₂ : ℂ) := by
    have hdet_map : det = Complex.ofReal (TauCeti.monodromyOp P T 0).det := by
      simp [det, Matrix.det_fin_two]
    rw [hdet_map, TauCeti.det_monodromyOp_eq_exp_integral_trace hP_cont hP_per 0]
    simp only [P, trace_planarMatrix]
    rw [← Complex.ofReal_mul, hprod_real]
  have hlam1_ne : (lam₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have htr_eq : tr = (lam₁ : ℂ) + (lam₂ : ℂ) := by
    have hdiff : ((lam₁ : ℂ) + (lam₂ : ℂ) - tr) * (lam₁ : ℂ) = 0 := by
      linear_combination heval1 - hdet_eq
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hlam1_ne)).symm
  rw [Matrix.charpoly_fin_two]
  change (Polynomial.X - Polynomial.C (lam₁ : ℂ)) * (Polynomial.X - Polynomial.C (lam₂ : ℂ)) =
    Polynomial.X ^ 2 - Polynomial.C tr * Polynomial.X + Polynomial.C det
  rw [htr_eq, hdet_eq, map_add, map_mul]
  ring

/-! ### 2. Counterexample to Literal Example 1 -/

private lemma half_period_cone_invariant {q u v : ℝ → ℝ}
    (hq_cont : Continuous q)
    (hq_bd : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ q s ∧ q s ≤ 40000 * Real.sin s)
    (hu : ∀ s : ℝ, HasDerivAt u (-500 * u s + Real.sin s * v s) s)
    (hv : ∀ s : ℝ, HasDerivAt v (q s * u s - v s) s)
    (hv0 : 0 < v 0) (hu0 : |u 0| ≤ (1 / 250 : ℝ) * v 0) :
    ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, 0 < v s ∧ |u s| ≤ (1 / 250 : ℝ) * v s := by
  let P := planarMatrix (fun _ ↦ (-500 : ℝ)) Real.sin q (fun _ ↦ (-1 : ℝ))
  have hP_cont : Continuous P :=
    continuous_planarMatrix continuous_const Real.continuous_sin hq_cont continuous_const
  let x : ℝ → Fin 2 → ℝ := fun s i ↦ if i = 0 then u s else v s
  have hx_deriv : ∀ s : ℝ, HasDerivAt x (P s *ᵥ x s) s :=
    isPlanarLinearSol_iff_hasDerivAt_mulVec.mp fun s ↦
      ⟨hu s, by convert hv s using 2; ring⟩
  have hstrict : ∀ n : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) Real.pi,
      let δ : ℝ := 1 / ((n : ℝ) + 1)
      let xₙ : ℝ → Fin 2 → ℝ := fun t ↦
        TauCeti.dysonSeriesLeft P t *ᵥ fun i : Fin 2 ↦ if i = 0 then u 0 else v 0 + δ
      0 < (1 / 250 : ℝ) * xₙ s 1 - xₙ s 0 ∧ 0 < (1 / 250 : ℝ) * xₙ s 1 + xₙ s 0 := by
    intro n
    dsimp only
    set δ : ℝ := 1 / ((n : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    let w : Fin 2 → ℝ := fun i ↦ if i = 0 then u 0 else v 0 + δ
    let xₙ : ℝ → Fin 2 → ℝ := fun t ↦ TauCeti.dysonSeriesLeft P t *ᵥ w
    let uₙ : ℝ → ℝ := fun t ↦ xₙ t 0
    let vₙ : ℝ → ℝ := fun t ↦ xₙ t 1
    let f₁ : ℝ → ℝ := fun t ↦ (1 / 250 : ℝ) * vₙ t - uₙ t
    let f₂ : ℝ → ℝ := fun t ↦ (1 / 250 : ℝ) * vₙ t + uₙ t
    have hxₙ_deriv : ∀ t : ℝ, HasDerivAt xₙ (P t *ᵥ xₙ t) t :=
      fun t ↦ TauCeti.hasDerivAt_dysonSeriesLeft_mulVec hP_cont w t
    have huₙ_deriv : ∀ t : ℝ, HasDerivAt uₙ (-500 * uₙ t + Real.sin t * vₙ t) t := fun t ↦ by
      have hp :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt
          t (hxₙ_deriv t)
      change HasDerivAt ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) ∘ xₙ)
        (-500 * uₙ t + Real.sin t * vₙ t) t
      refine hp.congr_deriv ?_
      simp [uₙ, vₙ, P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hvₙ_deriv : ∀ t : ℝ, HasDerivAt vₙ (q t * uₙ t - vₙ t) t := fun t ↦ by
      have hp :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt
          t (hxₙ_deriv t)
      change HasDerivAt ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) ∘ xₙ)
        (q t * uₙ t - vₙ t) t
      refine hp.congr_deriv ?_
      simp [uₙ, vₙ, P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
    have hf₁_deriv : ∀ t : ℝ,
        HasDerivAt f₁ ((1 / 250 : ℝ) * (q t * uₙ t - vₙ t) - (-500 * uₙ t + Real.sin t * vₙ t))
          t := fun t ↦ ((hvₙ_deriv t).const_mul (1 / 250 : ℝ)).sub (huₙ_deriv t)
    have hf₂_deriv : ∀ t : ℝ,
        HasDerivAt f₂ ((1 / 250 : ℝ) * (q t * uₙ t - vₙ t) + (-500 * uₙ t + Real.sin t * vₙ t))
          t := fun t ↦ ((hvₙ_deriv t).const_mul (1 / 250 : ℝ)).add (huₙ_deriv t)
    have hf₁_cont : Continuous f₁ :=
      continuous_iff_continuousAt.mpr fun t ↦ (hf₁_deriv t).continuousAt
    have hf₂_cont : Continuous f₂ :=
      continuous_iff_continuousAt.mpr fun t ↦ (hf₂_deriv t).continuousAt
    have hf₁0 : 0 < f₁ 0 := by
      have hu0' : uₙ 0 = u 0 := by simp [uₙ, xₙ, TauCeti.dysonSeriesLeft_zero, w]
      have hv0' : vₙ 0 = v 0 + δ := by simp [vₙ, xₙ, TauCeti.dysonSeriesLeft_zero, w]
      simp only [f₁, hu0', hv0']
      linarith [(abs_le.mp hu0).2]
    have hf₂0 : 0 < f₂ 0 := by
      have hu0' : uₙ 0 = u 0 := by simp [uₙ, xₙ, TauCeti.dysonSeriesLeft_zero, w]
      have hv0' : vₙ 0 = v 0 + δ := by simp [vₙ, xₙ, TauCeti.dysonSeriesLeft_zero, w]
      simp only [f₂, hu0', hv0']
      linarith [(abs_le.mp hu0).1]
    by_contra hbad
    push Not at hbad
    let S : Set ℝ := Set.Icc (0 : ℝ) Real.pi ∩ ({t | f₁ t ≤ 0} ∪ {t | f₂ t ≤ 0})
    have hS_ne : S.Nonempty := by
      obtain ⟨s, hs, hsbad⟩ := hbad
      refine ⟨s, hs, ?_⟩
      by_cases hf1 : f₁ s ≤ 0
      · exact Or.inl hf1
      · exact Or.inr (hsbad (lt_of_not_ge hf1))
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter ((isClosed_le hf₁_cont continuous_const).union
        (isClosed_le hf₂_cont continuous_const))
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
    let sStar : ℝ := sInf S
    have hsStar_mem : sStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hsStar_Icc : sStar ∈ Set.Icc (0 : ℝ) Real.pi := hsStar_mem.1
    have hsStar_pos : 0 < sStar := lt_of_le_of_ne hsStar_Icc.1 fun h0 ↦ by
      rw [← h0] at hsStar_mem
      rcases hsStar_mem.2 with h1 | h2
      · change f₁ 0 ≤ 0 at h1; linarith
      · change f₂ 0 ≤ 0 at h2; linarith
    have hpos_lt : ∀ t ∈ Set.Ico (0 : ℝ) sStar, 0 < f₁ t ∧ 0 < f₂ t := by
      intro t ht
      have ht_not : t ∉ S := fun hmem ↦ (not_lt_of_ge (csInf_le hS_bdd hmem)) ht.2
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) Real.pi := ⟨ht.1, ht.2.le.trans hsStar_Icc.2⟩
      by_contra hnot
      have hmem : t ∈ S := ⟨ht_Icc, by
        by_cases h1 : f₁ t ≤ 0
        · exact Or.inl h1
        · exact Or.inr (by_contra fun h2 ↦ hnot ⟨lt_of_not_ge h1, lt_of_not_ge h2⟩)⟩
      exact ht_not hmem
    have hf₁_nn : 0 ≤ f₁ sStar := by
      have hev : ∀ᶠ r in 𝓝[<] 0, 0 ≤ f₁ (sStar + r) := by
        filter_upwards [Ico_mem_nhdsLT (neg_lt_zero.mpr hsStar_pos)] with r hr
        exact (hpos_lt (sStar + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩).1.le
      have htend : Tendsto (fun r ↦ f₁ (sStar + r)) (𝓝[<] 0) (𝓝 (f₁ (sStar + 0))) :=
        ((hf₁_cont.comp (continuous_const.add continuous_id)).tendsto (0 : ℝ)).mono_left
          nhdsWithin_le_nhds
      rw [add_zero] at htend
      exact ge_of_tendsto htend hev
    have hf₂_nn : 0 ≤ f₂ sStar := by
      have hev : ∀ᶠ r in 𝓝[<] 0, 0 ≤ f₂ (sStar + r) := by
        filter_upwards [Ico_mem_nhdsLT (neg_lt_zero.mpr hsStar_pos)] with r hr
        exact (hpos_lt (sStar + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩).2.le
      have htend : Tendsto (fun r ↦ f₂ (sStar + r)) (𝓝[<] 0) (𝓝 (f₂ (sStar + 0))) :=
        ((hf₂_cont.comp (continuous_const.add continuous_id)).tendsto (0 : ℝ)).mono_left
          nhdsWithin_le_nhds
      rw [add_zero] at htend
      exact ge_of_tendsto htend hev
    have hx_ne : xₙ sStar ≠ 0 := by
      intro hx0
      have hunit := TauCeti.isUnit_dysonSeriesLeft hP_cont sStar
      have hw0 : w = 0 := by
        rw [← Matrix.one_mulVec w, ← hunit.unit.inv_mul, ← Matrix.mulVec_mulVec,
          hunit.unit_spec]
        change (↑hunit.unit⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ xₙ sStar = 0
        rw [hx0, Matrix.mulVec_zero]
      have hw1 : v 0 + δ = 0 := by simpa [w] using congrFun hw0 1
      linarith
    have hnot_both0 : ¬ (f₁ sStar = 0 ∧ f₂ sStar = 0) := by
      rintro ⟨h1, h2⟩
      apply hx_ne
      ext i
      fin_cases i
      · change uₙ sStar = 0; dsimp only [f₁, f₂] at h1 h2; linarith
      · change vₙ sStar = 0; dsimp only [f₁, f₂] at h1 h2; linarith
    rcases hsStar_mem.2 with h1_le | h2_le
    · change f₁ sStar ≤ 0 at h1_le
      have h1_eq : f₁ sStar = 0 := le_antisymm h1_le hf₁_nn
      have h2_pos : 0 < f₂ sStar :=
        lt_of_le_of_ne hf₂_nn fun h2_eq ↦ hnot_both0 ⟨h1_eq, h2_eq.symm⟩
      have hv_pos : 0 < vₙ sStar := by dsimp only [f₁, f₂] at h1_eq h2_pos; linarith
      have hu_eq : uₙ sStar = (1 / 250 : ℝ) * vₙ sStar := by dsimp only [f₁] at h1_eq; linarith
      have hd_pos : 0 < (1 / 250 : ℝ) * (q sStar * uₙ sStar - vₙ sStar) -
          (-500 * uₙ sStar + Real.sin sStar * vₙ sStar) := by
        have hrew : (1 / 250 : ℝ) * (q sStar * uₙ sStar - vₙ sStar) -
            (-500 * uₙ sStar + Real.sin sStar * vₙ sStar) =
            ((499 / 250 : ℝ) + (1 / 250) ^ 2 * q sStar - Real.sin sStar) * vₙ sStar := by
          rw [hu_eq]; ring
        rw [hrew]
        have hcoef : 0 < (499 / 250 : ℝ) + (1 / 250) ^ 2 * q sStar - Real.sin sStar := by
          linarith [(hq_bd sStar hsStar_Icc).1, Real.sin_le_one sStar]
        exact mul_pos hcoef hv_pos
      have hev : ∀ᶠ r in 𝓝[<] 0, r⁻¹ * (f₁ (sStar + r) - f₁ sStar) ≤ 0 := by
        filter_upwards [Ico_mem_nhdsLT (neg_lt_zero.mpr hsStar_pos)] with r hr
        have hfr := (hpos_lt (sStar + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩).1
        rw [h1_eq, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hr.2.le) hfr.le
      exact absurd (le_of_tendsto (hf₁_deriv sStar).tendsto_slope_zero_left hev)
        (not_le_of_gt hd_pos)
    · change f₂ sStar ≤ 0 at h2_le
      have h2_eq : f₂ sStar = 0 := le_antisymm h2_le hf₂_nn
      have h1_pos : 0 < f₁ sStar :=
        lt_of_le_of_ne hf₁_nn fun h1_eq ↦ hnot_both0 ⟨h1_eq.symm, h2_eq⟩
      have hv_pos : 0 < vₙ sStar := by dsimp only [f₁, f₂] at h2_eq h1_pos; linarith
      have hu_eq : uₙ sStar = -(1 / 250 : ℝ) * vₙ sStar := by dsimp only [f₂] at h2_eq; linarith
      have hd_pos : 0 < (1 / 250 : ℝ) * (q sStar * uₙ sStar - vₙ sStar) +
          (-500 * uₙ sStar + Real.sin sStar * vₙ sStar) := by
        have hrew : (1 / 250 : ℝ) * (q sStar * uₙ sStar - vₙ sStar) +
            (-500 * uₙ sStar + Real.sin sStar * vₙ sStar) =
            ((499 / 250 : ℝ) + Real.sin sStar - (1 / 250) ^ 2 * q sStar) * vₙ sStar := by
          rw [hu_eq]; ring
        rw [hrew]
        have hsin_nn : 0 ≤ Real.sin sStar :=
          Real.sin_nonneg_of_nonneg_of_le_pi hsStar_Icc.1 hsStar_Icc.2
        have hq_le : (1 / 250 : ℝ) ^ 2 * q sStar ≤ Real.sin sStar := by
          calc (1 / 250 : ℝ) ^ 2 * q sStar
              ≤ (1 / 250 : ℝ) ^ 2 * (40000 * Real.sin sStar) := by
                gcongr; exact (hq_bd sStar hsStar_Icc).2
            _ = (16 / 25 : ℝ) * Real.sin sStar := by ring
            _ ≤ Real.sin sStar := by linarith
        have hcoef : 0 < (499 / 250 : ℝ) + Real.sin sStar - (1 / 250) ^ 2 * q sStar := by linarith
        exact mul_pos hcoef hv_pos
      have hev : ∀ᶠ r in 𝓝[<] 0, r⁻¹ * (f₂ (sStar + r) - f₂ sStar) ≤ 0 := by
        filter_upwards [Ico_mem_nhdsLT (neg_lt_zero.mpr hsStar_pos)] with r hr
        have hfr := (hpos_lt (sStar + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩).2
        rw [h2_eq, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hr.2.le) hfr.le
      exact absurd (le_of_tendsto (hf₂_deriv sStar).tendsto_slope_zero_left hev)
        (not_le_of_gt hd_pos)
  intro s hs
  have hx_eq : x s = TauCeti.dysonSeriesLeft P s *ᵥ x 0 :=
    TauCeti.eq_dysonSeriesLeft_mulVec hP_cont hx_deriv s
  have hlim1 : 0 ≤ (1 / 250 : ℝ) * v s - u s := by
    have htend : Tendsto (fun n : ℕ ↦ (1 / 250 : ℝ) *
        ((TauCeti.dysonSeriesLeft P s *ᵥ
          fun i : Fin 2 ↦ if i = 0 then u 0 else v 0 + 1 / ((n : ℝ) + 1)) 1) -
        (TauCeti.dysonSeriesLeft P s *ᵥ
          fun i : Fin 2 ↦ if i = 0 then u 0 else v 0 + 1 / ((n : ℝ) + 1)) 0)
        atTop (𝓝 ((1 / 250 : ℝ) * v s - u s)) := by
      have h0 : x s 0 = u s := rfl
      have h1 : x s 1 = v s := rfl
      rw [← h0, ← h1, hx_eq]
      have hdecomp : ∀ n : ℕ,
          (fun i : Fin 2 ↦ if i = 0 then u 0 else v 0 + 1 / ((n : ℝ) + 1)) =
            x 0 + (1 / ((n : ℝ) + 1)) • (fun i : Fin 2 ↦ if i = 0 then 0 else 1) := by
        intro n; ext i; fin_cases i <;> simp [x]
      simp_rw [hdecomp, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      have ht' : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hc1 : Tendsto (fun _ : ℕ ↦ (TauCeti.dysonSeriesLeft P s *ᵥ x 0) 1) atTop
          (𝓝 ((TauCeti.dysonSeriesLeft P s *ᵥ x 0) 1)) := tendsto_const_nhds
      have hc0 : Tendsto (fun _ : ℕ ↦ (TauCeti.dysonSeriesLeft P s *ᵥ x 0) 0) atTop
          (𝓝 ((TauCeti.dysonSeriesLeft P s *ᵥ x 0) 0)) := tendsto_const_nhds
      have hd1 : Tendsto (fun _ : ℕ ↦ (TauCeti.dysonSeriesLeft P s *ᵥ
          fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) 1) atTop
          (𝓝 ((TauCeti.dysonSeriesLeft P s *ᵥ
            fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) 1)) := tendsto_const_nhds
      have hd0 : Tendsto (fun _ : ℕ ↦ (TauCeti.dysonSeriesLeft P s *ᵥ
          fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) 0) atTop
          (𝓝 ((TauCeti.dysonSeriesLeft P s *ᵥ
            fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) 0)) := tendsto_const_nhds
      have hA := ((hc1.add (ht'.mul hd1)).const_mul (1 / 250 : ℝ)).sub (hc0.add (ht'.mul hd0))
      simpa using hA
    exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ (hstrict n s hs).1.le)
  have hlim2 : 0 ≤ (1 / 250 : ℝ) * v s + u s := by
    have htend : Tendsto (fun n : ℕ ↦ (1 / 250 : ℝ) *
        ((TauCeti.dysonSeriesLeft P s *ᵥ
          fun i : Fin 2 ↦ if i = 0 then u 0 else v 0 + 1 / ((n : ℝ) + 1)) 1) +
        (TauCeti.dysonSeriesLeft P s *ᵥ
          fun i : Fin 2 ↦ if i = 0 then u 0 else v 0 + 1 / ((n : ℝ) + 1)) 0)
        atTop (𝓝 ((1 / 250 : ℝ) * v s + u s)) := by
      have h0 : x s 0 = u s := rfl
      have h1 : x s 1 = v s := rfl
      rw [← h0, ← h1, hx_eq]
      have hdecomp : ∀ n : ℕ,
          (fun i : Fin 2 ↦ if i = 0 then u 0 else v 0 + 1 / ((n : ℝ) + 1)) =
            x 0 + (1 / ((n : ℝ) + 1)) • (fun i : Fin 2 ↦ if i = 0 then 0 else 1) := by
        intro n; ext i; fin_cases i <;> simp [x]
      simp_rw [hdecomp, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      have ht' : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hc1 : Tendsto (fun _ : ℕ ↦ (TauCeti.dysonSeriesLeft P s *ᵥ x 0) 1) atTop
          (𝓝 ((TauCeti.dysonSeriesLeft P s *ᵥ x 0) 1)) := tendsto_const_nhds
      have hc0 : Tendsto (fun _ : ℕ ↦ (TauCeti.dysonSeriesLeft P s *ᵥ x 0) 0) atTop
          (𝓝 ((TauCeti.dysonSeriesLeft P s *ᵥ x 0) 0)) := tendsto_const_nhds
      have hd1 : Tendsto (fun _ : ℕ ↦ (TauCeti.dysonSeriesLeft P s *ᵥ
          fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) 1) atTop
          (𝓝 ((TauCeti.dysonSeriesLeft P s *ᵥ
            fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) 1)) := tendsto_const_nhds
      have hd0 : Tendsto (fun _ : ℕ ↦ (TauCeti.dysonSeriesLeft P s *ᵥ
          fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) 0) atTop
          (𝓝 ((TauCeti.dysonSeriesLeft P s *ᵥ
            fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) 0)) := tendsto_const_nhds
      have hA := ((hc1.add (ht'.mul hd1)).const_mul (1 / 250 : ℝ)).add (hc0.add (ht'.mul hd0))
      simpa using hA
    exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ (hstrict n s hs).2.le)
  have hv_nn : 0 ≤ v s := by linarith
  have habs : |u s| ≤ (1 / 250 : ℝ) * v s := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨lt_of_le_of_ne hv_nn fun hv_eq ↦ ?_, habs⟩
  have hu_eq : u s = 0 := by
    rw [← hv_eq, mul_zero] at habs
    exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
  have hx0 : x s = 0 := by ext i; fin_cases i <;> simp [x, hu_eq, ← hv_eq]
  have hunit := TauCeti.isUnit_dysonSeriesLeft hP_cont s
  have hx00 : x 0 = 0 := by
    rw [← Matrix.one_mulVec (x 0), ← hunit.unit.inv_mul, ← Matrix.mulVec_mulVec, hunit.unit_spec,
      ← hx_eq, hx0, Matrix.mulVec_zero]
  have hv0_eq : v 0 = 0 := by simpa [x] using congrFun hx00 1
  linarith

private lemma half_period_growth {q u v : ℝ → ℝ}
    (hq_cont : Continuous q)
    (hq_bd : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi,
      (40000 / 3 : ℝ) * Real.sin s ≤ q s ∧ q s ≤ 40000 * Real.sin s)
    (hu : ∀ s : ℝ, HasDerivAt u (-500 * u s + Real.sin s * v s) s)
    (hv : ∀ s : ℝ, HasDerivAt v (q s * u s - v s) s)
    (hv0 : 0 < v 0) (hu0 : |u 0| ≤ (1 / 250 : ℝ) * v 0) :
    2 * v 0 ≤ v Real.pi ∧ |u Real.pi| ≤ (1 / 250 : ℝ) * v Real.pi := by
  have hcone := half_period_cone_invariant hq_cont
    (fun s hs ↦ ⟨le_trans (mul_nonneg (by positivity)
      (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2)) (hq_bd s hs).1, (hq_bd s hs).2⟩)
    hu hv hv0 hu0
  have hv_pos : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, 0 < v s := fun s hs ↦ (hcone s hs).1
  have hpi_mem : Real.pi ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  refine ⟨?_, (hcone Real.pi hpi_mem).2⟩
  let y : ℝ → ℝ := fun s ↦ u s / v s
  have hy_bd : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, |y s| ≤ 1 / 250 := fun s hs ↦ by
    rw [abs_div, abs_of_pos (hv_pos s hs), div_le_iff₀ (hv_pos s hs)]
    exact (hcone s hs).2
  have hy_deriv : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi,
      HasDerivAt y (Real.sin s - 499 * y s - q s * y s ^ 2) s := by
    intro s hs
    refine ((hu s).div (hv s) (hv_pos s hs).ne').congr_deriv ?_
    simp only [y]; field_simp [(hv_pos s hs).ne']; ring
  have hy_cont : ContinuousOn y (Set.Icc (0 : ℝ) Real.pi) :=
    fun s hs ↦ (hy_deriv s hs).continuousAt.continuousWithinAt
  have hy_exp : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi,
      -(1 / 250 : ℝ) * Real.exp (-499 * s) ≤ y s := by
    let h : ℝ → ℝ := fun s ↦ Real.exp (499 * s) * y s + 1 / 250
    have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) Real.pi) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        hy_cont).add continuousOn_const
    have hh_mono : MonotoneOn h (Set.Icc (0 : ℝ) Real.pi) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hh_cont
        (f' := fun s ↦ Real.exp (499 * s) * (Real.sin s - q s * y s ^ 2)) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        have hexp : HasDerivAt (fun t ↦ Real.exp (499 * t)) (499 * Real.exp (499 * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul (499 : ℝ)).exp
        refine ((hexp.mul (hy_deriv s (Ioo_subset_Icc_self hs))).add_const
          (1 / 250 : ℝ)).hasDerivWithinAt.congr_deriv ?_
        ring
      · intro s hs
        rw [interior_Icc] at hs
        have hs' := Ioo_subset_Icc_self hs
        have hsin_nn : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs'.1 hs'.2
        have hq_le : q s * y s ^ 2 ≤ Real.sin s := by
          calc q s * y s ^ 2 ≤ (40000 * Real.sin s) * (1 / 250 : ℝ) ^ 2 := by
                refine mul_le_mul (hq_bd s hs').2 ?_ (sq_nonneg _) (by positivity)
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hy_bd s hs') 2
            _ = (16 / 25 : ℝ) * Real.sin s := by ring
            _ ≤ Real.sin s := by linarith
        exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hq_le)
    intro s hs
    have h0_le : 0 ≤ h 0 := by
      simp only [h, mul_zero, Real.exp_zero, one_mul]
      linarith [(abs_le.mp (hy_bd 0 ⟨le_rfl, Real.pi_pos.le⟩)).1]
    have hle := h0_le.trans (hh_mono ⟨le_rfl, Real.pi_pos.le⟩ hs hs.1)
    have hmul := mul_le_mul_of_nonneg_left (show -(1 / 250 : ℝ) ≤ Real.exp (499 * s) * y s by
      dsimp only [h] at hle; linarith) (Real.exp_pos (-499 * s)).le
    have hexp_mul : Real.exp (-499 * s) * (Real.exp (499 * s) * y s) = y s := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    calc -(1 / 250 : ℝ) * Real.exp (-499 * s) = Real.exp (-499 * s) * (-(1 / 250 : ℝ)) := by ring
      _ ≤ Real.exp (-499 * s) * (Real.exp (499 * s) * y s) := hmul
      _ = y s := hexp_mul
  have hsin_half : ∀ s ∈ Set.Icc (Real.pi / 6) (5 * Real.pi / 6), (1 / 2 : ℝ) ≤ Real.sin s := by
    intro s hs
    rcases le_total s (Real.pi / 2) with hle | hge
    · rw [← Real.sin_pi_div_six]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos, hs.1], hle⟩ hs.1
    · rw [← Real.sin_pi_sub, ← Real.sin_pi_div_six]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos, hs.2], by linarith⟩ (by linarith [hs.2])
  have hy_slope : ∀ s ∈ Set.Icc (Real.pi / 6) (5 * Real.pi / 6), y s ≤ 1 / 2000 →
      (9 / 50 : ℝ) ≤ Real.sin s - 499 * y s - q s * y s ^ 2 := by
    intro s hs hyle
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by linarith [Real.pi_pos, hs.1], by linarith [Real.pi_pos, hs.2]⟩
    have hsin := hsin_half s hs
    rcases le_total (y s) 0 with hy0 | hy0
    · have hq_le : q s * y s ^ 2 ≤ (16 / 25 : ℝ) * Real.sin s := by
        calc q s * y s ^ 2 ≤ (40000 * Real.sin s) * (1 / 250 : ℝ) ^ 2 := by
              refine mul_le_mul (hq_bd s hs_Icc).2 ?_ (sq_nonneg _) (by positivity)
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hy_bd s hs_Icc) 2
          _ = (16 / 25 : ℝ) * Real.sin s := by ring
      linarith
    · have hq_le : q s * y s ^ 2 ≤ 40000 * (1 / 2000 : ℝ) ^ 2 := by
        refine mul_le_mul ((hq_bd s hs_Icc).2.trans
          (mul_le_of_le_one_right (by positivity) (Real.sin_le_one s)))
          (pow_le_pow_left₀ hy0 hyle 2) (sq_nonneg _) (by positivity)
      linarith
  have hmid_mem : ∃ s₀ ∈ Set.Icc (Real.pi / 6) (Real.pi / 3), (1 / 2000 : ℝ) ≤ y s₀ := by
    by_contra hnone
    push Not at hnone
    have hsub : Set.Icc (Real.pi / 6) (Real.pi / 3) ⊆ Set.Icc (0 : ℝ) Real.pi :=
      fun s hs ↦ ⟨by linarith [Real.pi_pos, hs.1], by linarith [Real.pi_pos, hs.2]⟩
    have hy'_cont : ContinuousOn (fun s ↦ Real.sin s - 499 * y s - q s * y s ^ 2)
        (Set.Icc (Real.pi / 6) (Real.pi / 3)) :=
      ((Real.continuous_sin.continuousOn.sub (continuousOn_const.mul (hy_cont.mono hsub))).sub
        (hq_cont.continuousOn.mul ((hy_cont.mono hsub).pow 2)))
    have hftc : y (Real.pi / 3) - y (Real.pi / 6) =
        ∫ s in (Real.pi / 6)..(Real.pi / 3), (Real.sin s - 499 * y s - q s * y s ^ 2) := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith [Real.pi_pos])
        (hy_cont.mono hsub) (fun s hs ↦ hy_deriv s (hsub (Ioo_subset_Icc_self hs)))
        (hy'_cont.intervalIntegrable_of_Icc (by linarith [Real.pi_pos]))).symm
    have hlow := intervalIntegral.integral_mono_on (μ := volume) (by linarith [Real.pi_pos])
      (continuous_const.intervalIntegrable (Real.pi / 6) (Real.pi / 3))
      (hy'_cont.intervalIntegrable_of_Icc (by linarith [Real.pi_pos]))
      fun s hs ↦ hy_slope s ⟨hs.1, by linarith [Real.pi_pos, hs.2]⟩ (hnone s hs).le
    rw [intervalIntegral.integral_const, smul_eq_mul, ← hftc] at hlow
    have hpi6 := Real.pi_gt_three
    have hy_diff_lt : y (Real.pi / 3) - y (Real.pi / 6) < 9 / 100 := by
      have h1 := hnone (Real.pi / 3) ⟨by linarith [Real.pi_pos], le_rfl⟩
      have h2 := (abs_le.mp (hy_bd (Real.pi / 6) (hsub ⟨le_rfl, by linarith [Real.pi_pos]⟩))).1
      linarith
    nlinarith
  have hy_eta : ∀ s ∈ Set.Icc (Real.pi / 3) (5 * Real.pi / 6), (1 / 2000 : ℝ) ≤ y s := by
    obtain ⟨s₀, hs₀, hy₀⟩ := hmid_mem
    intro s₁ hs₁
    by_contra hlt
    push Not at hlt
    have hs₀₁ : s₀ < s₁ := lt_of_le_of_ne (hs₀.2.trans hs₁.1) fun h01 ↦ by
      rw [← h01] at hlt; linarith
    let S : Set ℝ := Set.Icc s₀ s₁ ∩ y ⁻¹' Set.Ici (1 / 2000 : ℝ)
    have hS_ne : S.Nonempty := ⟨s₀, ⟨le_rfl, hs₀₁.le⟩, hy₀⟩
    have hsub₀₁ : Set.Icc s₀ s₁ ⊆ Set.Icc (0 : ℝ) Real.pi :=
      fun s hs ↦ ⟨by linarith [Real.pi_pos, hs₀.1, hs.1], by linarith [Real.pi_pos, hs₁.2, hs.2]⟩
    have hS_closed : IsClosed S :=
      (hy_cont.mono hsub₀₁).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_Ici (a := (1 / 2000 : ℝ)))
    have hS_bdd : BddAbove S := ⟨s₁, fun s hs ↦ hs.1.2⟩
    let sStar : ℝ := sSup S
    have hsStar_mem : sStar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hsStar_lt : sStar < s₁ := lt_of_le_of_ne hsStar_mem.1.2 fun hEq ↦ by
      have hmem := hsStar_mem.2
      change (1 / 2000 : ℝ) ≤ y sStar at hmem
      rw [hEq] at hmem; linarith
    have hy_le_on : ∀ s ∈ Set.Icc sStar s₁, y s ≤ 1 / 2000 := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · by_contra hgt_eta
        push Not at hgt_eta
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
          ((hy_cont.mono hsub₀₁) sStar hsStar_mem.1) (y sStar - 1 / 2000) (by linarith)
        let s' := min s₁ (sStar + δ / 2)
        have hs'_gt : sStar < s' := lt_min hsStar_lt (by linarith)
        have hs'_mem : s' ∈ Set.Icc s₀ s₁ := ⟨hsStar_mem.1.1.trans hs'_gt.le, min_le_left _ _⟩
        have hdist : dist s' sStar < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_gt)]
          have : s' ≤ sStar + δ / 2 := min_le_right _ _
          linarith
        have hy_s' : (1 / 2000 : ℝ) ≤ y s' := by
          have hd := hδ hs'_mem hdist
          rw [Real.dist_eq, abs_sub_lt_iff] at hd
          linarith
        exact not_lt_of_ge (le_csSup hS_bdd ⟨hs'_mem, hy_s'⟩) hs'_gt
      · by_contra hgt_eta
        push Not at hgt_eta
        exact not_lt_of_ge (le_csSup hS_bdd
          ⟨⟨hsStar_mem.1.1.trans hgt.le, hs.2⟩, hgt_eta.le⟩) hgt
    have hsub_st : Set.Icc sStar s₁ ⊆ Set.Icc (0 : ℝ) Real.pi :=
      fun s hs ↦ hsub₀₁ ⟨hsStar_mem.1.1.trans hs.1, hs.2⟩
    have hy'_cont : ContinuousOn (fun s ↦ Real.sin s - 499 * y s - q s * y s ^ 2)
        (Set.Icc sStar s₁) :=
      ((Real.continuous_sin.continuousOn.sub (continuousOn_const.mul (hy_cont.mono hsub_st))).sub
        (hq_cont.continuousOn.mul ((hy_cont.mono hsub_st).pow 2)))
    have hftc : y s₁ - y sStar =
        ∫ s in sStar..s₁, (Real.sin s - 499 * y s - q s * y s ^ 2) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsStar_lt.le
        (hy_cont.mono hsub_st) (fun s hs ↦ hy_deriv s (hsub_st (Ioo_subset_Icc_self hs)))
        (hy'_cont.intervalIntegrable_of_Icc hsStar_lt.le)).symm
    have hlow := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hsStar_lt.le
      (continuous_const.intervalIntegrable sStar s₁)
      (hy'_cont.intervalIntegrable_of_Icc hsStar_lt.le)
      fun s hs ↦ (by norm_num : (0 : ℝ) ≤ 9 / 50).trans
        (hy_slope s ⟨hs₀.1.trans (hsStar_mem.1.1.trans hs.1), hs.2.trans hs₁.2⟩
          (hy_le_on s hs))
    rw [intervalIntegral.integral_const, smul_eq_mul, ← hftc] at hlow
    have hmem_st := hsStar_mem.2
    change (1 / 2000 : ℝ) ≤ y sStar at hmem_st
    nlinarith [sub_pos.mpr hsStar_lt]
  have hlog_deriv : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi,
      HasDerivAt (fun t ↦ Real.log (v t)) (q s * y s - 1) s := by
    intro s hs
    refine ((hv s).log (hv_pos s hs).ne').congr_deriv ?_
    simp only [y]; field_simp [(hv_pos s hs).ne']
  have hlog_cont : ContinuousOn (fun t ↦ Real.log (v t)) (Set.Icc (0 : ℝ) Real.pi) :=
    fun s hs ↦ (hlog_deriv s hs).continuousAt.continuousWithinAt
  have hqy_cont : ContinuousOn (fun s ↦ q s * y s - 1) (Set.Icc (0 : ℝ) Real.pi) :=
    (hq_cont.continuousOn.mul hy_cont).sub continuousOn_const
  have hint_log (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
      Real.log (v b) - Real.log (v a) = ∫ s in a..b, (q s * y s - 1) := by
    have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) Real.pi :=
      fun s hs ↦ ⟨ha.trans hs.1, hs.2.trans hb⟩
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hlog_cont.mono hsub)
      (fun s hs ↦ hlog_deriv s (hsub (Ioo_subset_Icc_self hs)))
      ((hqy_cont.mono hsub).intervalIntegrable_of_Icc hab)).symm
  have hbound_tail (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
      (-160 / 499 : ℝ) - (b - a) ≤ Real.log (v b) - Real.log (v a) := by
    have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) Real.pi :=
      fun s hs ↦ ⟨ha.trans hs.1, hs.2.trans hb⟩
    have hlow_fun : ∀ s ∈ Set.Icc a b,
        -160 * Real.exp (-499 * s) - 1 ≤ q s * y s - 1 := by
      intro s hs
      have hs' := hsub hs
      have hq_nn : 0 ≤ q s := le_trans (mul_nonneg (by positivity)
        (Real.sin_nonneg_of_nonneg_of_le_pi hs'.1 hs'.2)) (hq_bd s hs').1
      have hq_le : q s ≤ 40000 := (hq_bd s hs').2.trans
        (mul_le_of_le_one_right (by positivity) (Real.sin_le_one s))
      have hy_low := hy_exp s hs'
      have hmul : -160 * Real.exp (-499 * s) ≤ q s * y s := by
        rcases le_total 0 (y s) with hy0 | hy0
        · have h1 : -160 * Real.exp (-499 * s) ≤ 0 := by
            have := Real.exp_pos (-499 * s); nlinarith
          exact h1.trans (mul_nonneg hq_nn hy0)
        · calc -160 * Real.exp (-499 * s)
              = 40000 * (-(1 / 250 : ℝ) * Real.exp (-499 * s)) := by ring
            _ ≤ 40000 * y s := mul_le_mul_of_nonneg_left hy_low (by positivity)
            _ ≤ q s * y s := mul_le_mul_of_nonpos_right hq_le hy0
      linarith
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
      (((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).sub continuous_const).intervalIntegrable a b)
      ((hqy_cont.mono hsub).intervalIntegrable_of_Icc hab) hlow_fun
    change (∫ s in a..b, (-160 * Real.exp (-499 * s) - 1)) ≤ ∫ s in a..b, (q s * y s - 1) at hmono
    have hd_ant : ∀ s : ℝ, HasDerivAt (fun t ↦ (160 / 499 : ℝ) * Real.exp (-499 * t) - t)
        (-160 * Real.exp (-499 * s) - 1) s := by
      intro s
      have hexp : HasDerivAt (fun t ↦ Real.exp (-499 * t)) (-499 * Real.exp (-499 * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-499 : ℝ)).exp
      refine ((hexp.const_mul (160 / 499 : ℝ)).sub (hasDerivAt_id s)).congr_deriv ?_
      ring
    have hint_ant : ∫ s in a..b, (-160 * Real.exp (-499 * s) - 1) =
        ((160 / 499 : ℝ) * Real.exp (-499 * b) - b) -
          ((160 / 499 : ℝ) * Real.exp (-499 * a) - a) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd_ant s)
        (((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).sub continuous_const).intervalIntegrable a b)
    rw [hint_ant, ← hint_log a b ha hab hb] at hmono
    have hexp_b : 0 ≤ (160 / 499 : ℝ) * Real.exp (-499 * b) := by positivity
    have hexp_a : (160 / 499 : ℝ) * Real.exp (-499 * a) ≤ 160 / 499 := by
      have hle1 : Real.exp (-499 * a) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith
    linarith
  have hmid_log : (7 * Real.pi / 6 : ℝ) ≤ Real.log (v (5 * Real.pi / 6)) -
      Real.log (v (Real.pi / 3)) := by
    have hsub : Set.Icc (Real.pi / 3) (5 * Real.pi / 6) ⊆ Set.Icc (0 : ℝ) Real.pi :=
      fun s hs ↦ ⟨by linarith [Real.pi_pos, hs.1], by linarith [Real.pi_pos, hs.2]⟩
    have hlow_mid : ∀ s ∈ Set.Icc (Real.pi / 3) (5 * Real.pi / 6),
        (7 / 3 : ℝ) ≤ q s * y s - 1 := by
      intro s hs
      have hsin := hsin_half s ⟨by linarith [Real.pi_pos, hs.1], hs.2⟩
      have hq_ge : (20000 / 3 : ℝ) ≤ q s := by
        linarith [(hq_bd s (hsub hs)).1]
      have hy_ge : (1 / 2000 : ℝ) ≤ y s := hy_eta s hs
      nlinarith
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (by linarith [Real.pi_pos])
      (continuous_const.intervalIntegrable (Real.pi / 3) (5 * Real.pi / 6))
      ((hqy_cont.mono hsub).intervalIntegrable_of_Icc (by linarith [Real.pi_pos])) hlow_mid
    rw [intervalIntegral.integral_const, smul_eq_mul,
      ← hint_log (Real.pi / 3) (5 * Real.pi / 6) (by positivity)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hmono
    linarith
  have h1 := hbound_tail 0 (Real.pi / 3) le_rfl (by positivity) (by linarith [Real.pi_pos])
  have h3 := hbound_tail (5 * Real.pi / 6) Real.pi (by positivity)
    (by linarith [Real.pi_pos]) le_rfl
  have hpi3 := Real.pi_gt_three
  have hlog_ge_one : 1 ≤ Real.log (v Real.pi) - Real.log (v 0) := by linarith
  have hexp_ge := Real.exp_le_exp.mpr hlog_ge_one
  rw [Real.exp_sub, Real.exp_log (hv_pos Real.pi hpi_mem),
    Real.exp_log (hv_pos 0 ⟨le_rfl, Real.pi_pos.le⟩),
    le_div_iff₀ (hv_pos 0 ⟨le_rfl, Real.pi_pos.le⟩)] at hexp_ge
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  nlinarith

/-- **Counterexample to the literal statements of Example 1**:
for `T = 2π`, `A = 500`, `B = 1`, `α = 39999`, `β = 2`, and `m(t) = 0`, all standing hypotheses of
Example 1 hold (`m` continuous `2π`-periodic, `β > 1`, `A - B > 0`, `∫_0^{2π} m < 2π A`, and
`∫_0^{2π} m < 2π B`), yet:
1. `p₁₁(t) - p₂₂(t) = B - A = -499 < 0` (opposite sign to `+(A - B)` in the paper's Riccati
   equation),
2. neither `lam₁ = exp(-2π A) exp(∫ m)` nor `lam₂ = exp(-2π B) exp(∫ m)` is a Floquet multiplier,
3. the planar system possesses a real Floquet multiplier `lam > 1`, and
4. the planar system is not uniformly asymptotically stable. -/
theorem ex1_literal_counterexample :
    let T : ℝ := 2 * Real.pi
    let A : ℝ := 500
    let B : ℝ := 1
    let α : ℝ := 39999
    let β : ℝ := 2
    let m : ℝ → ℝ := fun _ ↦ 0
    let p₁₁ : ℝ → ℝ := fun t ↦ m t - A
    let p₁₂ : ℝ → ℝ := Real.sin
    let p₂₁ : ℝ → ℝ := ex1Coef α β
    let p₂₂ : ℝ → ℝ := fun t ↦ m t - B
    0 < T ∧ Continuous m ∧ Function.Periodic m T ∧ 1 < β ∧ 0 < A - B ∧
      ((∫ t in (0 : ℝ)..T, m t) < 2 * Real.pi * A) ∧
      ((∫ t in (0 : ℝ)..T, m t) < 2 * Real.pi * B) ∧
      (∀ t, p₁₁ t - p₂₂ t < 0) ∧
      let lam₁ : ℝ := Real.exp (-2 * Real.pi * A) * Real.exp (∫ t in (0 : ℝ)..T, m t)
      let lam₂ : ℝ := Real.exp (-2 * Real.pi * B) * Real.exp (∫ t in (0 : ℝ)..T, m t)
      ¬ IsFloquetMultiplier p₁₁ p₁₂ p₂₁ p₂₂ T (lam₁ : ℂ) ∧
      ¬ IsFloquetMultiplier p₁₁ p₁₂ p₂₁ p₂₂ T (lam₂ : ℂ) ∧
      (∃ lam : ℂ, IsFloquetMultiplier p₁₁ p₁₂ p₂₁ p₂₂ T lam ∧ 1 < ‖lam‖) ∧
      ¬ IsUniformlyAsymptoticallyStableNonaut
        (linearField (planarMatrix p₁₁ p₁₂ p₂₁ p₂₂)) 0 := by
  dsimp only
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨hT, continuous_const, fun _ ↦ rfl, by norm_num, by norm_num,
    by simp only [intervalIntegral.integral_zero]; positivity,
    by simp only [intervalIntegral.integral_zero]; positivity, fun _ ↦ by norm_num, ?_⟩
  let p₁₁ : ℝ → ℝ := fun _ ↦ 0 - 500
  let p₁₂ : ℝ → ℝ := Real.sin
  let p₂₁ : ℝ → ℝ := ex1Coef 39999 2
  let p₂₂ : ℝ → ℝ := fun _ ↦ 0 - 1
  let P := planarMatrix p₁₁ p₁₂ p₂₁ p₂₂
  have hP_cont : Continuous P := continuous_planarMatrix continuous_const Real.continuous_sin
    (continuous_ex1Coef (by norm_num : (1 : ℝ) < 2)) continuous_const
  have hP_per : Function.Periodic P (2 * Real.pi) :=
    periodic_planarMatrix (fun _ ↦ rfl) Real.sin_periodic (periodic_ex1Coef 39999 2)
      (fun _ ↦ rfl)
  let M : Matrix (Fin 2) (Fin 2) ℝ := TauCeti.dysonSeriesLeft P (2 * Real.pi)
  have hcone2pi : ∀ r ∈ Set.Icc (-(1 / 250 : ℝ)) (1 / 250),
      4 ≤ (M *ᵥ ![r, 1]) 1 ∧ |(M *ᵥ ![r, 1]) 0| ≤ (1 / 250 : ℝ) * (M *ᵥ ![r, 1]) 1 := by
    intro r hr
    let x : ℝ → Fin 2 → ℝ := fun t ↦ TauCeti.dysonSeriesLeft P t *ᵥ ![r, 1]
    let u : ℝ → ℝ := fun t ↦ x t 0
    let v : ℝ → ℝ := fun t ↦ x t 1
    have hx_deriv : ∀ t : ℝ, HasDerivAt x (P t *ᵥ x t) t :=
      fun t ↦ TauCeti.hasDerivAt_dysonSeriesLeft_mulVec hP_cont ![r, 1] t
    have hu_deriv : ∀ t : ℝ, HasDerivAt u (-500 * u t + Real.sin t * v t) t := fun t ↦ by
      have hp :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt
          t (hx_deriv t)
      change HasDerivAt ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) ∘ x)
        (-500 * u t + Real.sin t * v t) t
      refine hp.congr_deriv ?_
      simp only [ContinuousLinearMap.proj_apply, P, p₁₁, p₁₂, u, v, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, planarMatrix_apply_zero_zero, planarMatrix_apply_zero_one]
      ring
    have hv_deriv : ∀ t : ℝ, HasDerivAt v (p₂₁ t * u t - v t) t := fun t ↦ by
      have hp :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt
          t (hx_deriv t)
      change HasDerivAt ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) ∘ x)
        (p₂₁ t * u t - v t) t
      refine hp.congr_deriv ?_
      simp only [ContinuousLinearMap.proj_apply, P, p₂₁, p₂₂, u, v, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, planarMatrix_apply_one_zero, planarMatrix_apply_one_one]
      ring
    have hu0 : u 0 = r := by simp [u, x, TauCeti.dysonSeriesLeft_zero]
    have hv0 : v 0 = 1 := by simp [v, x, TauCeti.dysonSeriesLeft_zero]
    have hq1_bd : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi,
        (40000 / 3 : ℝ) * Real.sin s ≤ p₂₁ s ∧ p₂₁ s ≤ 40000 * Real.sin s := by
      intro s hs
      have hsin_nn : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2
      have hden1 : (1 : ℝ) ≤ 2 + Real.cos s := by linarith [Real.neg_one_le_cos s]
      have hden3 : 2 + Real.cos s ≤ 3 := by linarith [Real.cos_le_one s]
      have hval : p₂₁ s = 40000 * Real.sin s / (2 + Real.cos s) := by
        simp only [p₂₁, ex1Coef]; norm_num
      rw [hval]
      refine ⟨?_, ?_⟩
      · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith
      · rw [div_le_iff₀ (by linarith)]
        nlinarith
    have hhalf1 := half_period_growth (continuous_ex1Coef (by norm_num : (1 : ℝ) < 2))
      hq1_bd hu_deriv hv_deriv (by linarith) (by rw [hu0, hv0, mul_one]; exact abs_le.mpr hr)
    let q₂ : ℝ → ℝ := fun s ↦ -p₂₁ (Real.pi + s)
    let u₂ : ℝ → ℝ := fun s ↦ -u (Real.pi + s)
    let v₂ : ℝ → ℝ := fun s ↦ v (Real.pi + s)
    have hq2_cont : Continuous q₂ :=
      ((continuous_ex1Coef (by norm_num : (1 : ℝ) < 2)).comp
        (continuous_const.add continuous_id)).neg
    have hq2_bd : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi,
        (40000 / 3 : ℝ) * Real.sin s ≤ q₂ s ∧ q₂ s ≤ 40000 * Real.sin s := by
      intro s hs
      have hsin_nn : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2
      have hden1 : (1 : ℝ) ≤ 2 - Real.cos s := by linarith [Real.cos_le_one s]
      have hden3 : 2 - Real.cos s ≤ 3 := by linarith [Real.neg_one_le_cos s]
      have hval : q₂ s = 40000 * Real.sin s / (2 - Real.cos s) := by
        have hsin_pi : Real.sin (Real.pi + s) = -Real.sin s := by
          rw [add_comm, Real.sin_add_pi]
        have hcos_pi : Real.cos (Real.pi + s) = -Real.cos s := by
          rw [add_comm, Real.cos_add_pi]
        simp only [q₂, p₂₁, ex1Coef, hsin_pi, hcos_pi]
        ring
      rw [hval]
      refine ⟨?_, ?_⟩
      · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith
      · rw [div_le_iff₀ (by linarith)]
        nlinarith
    have hu2_deriv : ∀ s : ℝ, HasDerivAt u₂ (-500 * u₂ s + Real.sin s * v₂ s) s := by
      intro s
      have hd := (hu_deriv (Real.pi + s)).comp s ((hasDerivAt_id s).const_add Real.pi)
      have hsin_pi : Real.sin (Real.pi + s) = -Real.sin s := by
        rw [add_comm, Real.sin_add_pi]
      refine hd.neg.congr_deriv ?_
      simp only [u₂, v₂, hsin_pi]; ring
    have hv2_deriv : ∀ s : ℝ, HasDerivAt v₂ (q₂ s * u₂ s - v₂ s) s := by
      intro s
      have hd := (hv_deriv (Real.pi + s)).comp s ((hasDerivAt_id s).const_add Real.pi)
      refine hd.congr_deriv ?_
      simp only [q₂, u₂, v₂]; ring
    have hhalf2 := half_period_growth hq2_cont hq2_bd hu2_deriv hv2_deriv
      (by dsimp only [v₂]; rw [add_zero]; linarith [hhalf1.1, hv0])
      (by dsimp only [u₂, v₂]; rw [add_zero, abs_neg]; exact hhalf1.2)
    have h2pi_eq : Real.pi + Real.pi = 2 * Real.pi := by ring
    dsimp only [u₂, v₂] at hhalf2
    rw [h2pi_eq, add_zero, abs_neg] at hhalf2
    have hv2pi : 4 ≤ v (2 * Real.pi) := by linarith [hhalf1.1, hhalf2.1, hv0]
    exact ⟨hv2pi, hhalf2.2⟩
  let g : ℝ → ℝ := fun r ↦ ((M *ᵥ ![r, 1]) 0) / ((M *ᵥ ![r, 1]) 1) - r
  have hg_cont : ContinuousOn g (Set.Icc (-(1 / 250 : ℝ)) (1 / 250)) := by
    have hnum : Continuous fun r : ℝ ↦ (M *ᵥ ![r, 1]) 0 := by
      have heq : (fun r : ℝ ↦ (M *ᵥ ![r, 1]) 0) = fun r : ℝ ↦ M 0 0 * r + M 0 1 := by
        ext r; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [heq]; fun_prop
    have hden : Continuous fun r : ℝ ↦ (M *ᵥ ![r, 1]) 1 := by
      have heq : (fun r : ℝ ↦ (M *ᵥ ![r, 1]) 1) = fun r : ℝ ↦ M 1 0 * r + M 1 1 := by
        ext r; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [heq]; fun_prop
    exact (hnum.continuousOn.div hden.continuousOn
      fun r hr ↦ by linarith [(hcone2pi r hr).1]).sub continuousOn_id
  have hg_left : 0 ≤ g (-(1 / 250 : ℝ)) := by
    have hc := hcone2pi (-(1 / 250 : ℝ)) ⟨le_rfl, by norm_num⟩
    have hdiv : -(1 / 250 : ℝ) ≤ ((M *ᵥ ![-(1 / 250 : ℝ), 1]) 0) /
        ((M *ᵥ ![-(1 / 250 : ℝ), 1]) 1) := by
      rw [le_div_iff₀ (by linarith [hc.1])]
      linarith [(abs_le.mp hc.2).1]
    dsimp only [g]; linarith
  have hg_right : g (1 / 250 : ℝ) ≤ 0 := by
    have hc := hcone2pi (1 / 250 : ℝ) ⟨by norm_num, le_rfl⟩
    have hdiv : ((M *ᵥ ![1 / 250, 1]) 0) / ((M *ᵥ ![1 / 250, 1]) 1) ≤ 1 / 250 := by
      rw [div_le_iff₀ (by linarith [hc.1])]
      exact (abs_le.mp hc.2).2
    dsimp only [g]; linarith
  obtain ⟨rStar, hrStar_mem, hg_zero⟩ := intermediate_value_Icc'
    (by norm_num : -(1 / 250 : ℝ) ≤ 1 / 250) hg_cont ⟨hg_right, hg_left⟩
  set μ : ℝ := (M *ᵥ ![rStar, 1]) 1
  have hμ_ge : 4 ≤ μ := (hcone2pi rStar hrStar_mem).1
  have hμ_zero : (M *ᵥ ![rStar, 1]) 0 = μ * rStar := by
    have hdiv : ((M *ᵥ ![rStar, 1]) 0) / μ = rStar := sub_eq_zero.mp hg_zero
    rw [mul_comm]
    exact (div_eq_iff (by linarith : μ ≠ 0)).mp hdiv
  have heig : M *ᵥ ![rStar, 1] = μ • ![rStar, 1] := by
    ext i; fin_cases i
    · simpa [μ] using hμ_zero
    · simp [μ]
  have hw_ne : (![rStar, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 1; simp at h1
  have hdet0 : (M - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨![rStar, 1], hw_ne, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]
  have hquad_μ : μ ^ 2 - M.trace * μ + M.det = 0 := by
    have hp := TauCeti.Matrix.det_smul_sub_smul_one_fin_two M 1 μ
    simp only [one_smul, one_pow, one_mul] at hp
    linarith
  have hmult_μ : IsFloquetMultiplier p₁₁ p₁₂ p₂₁ p₂₂ (2 * Real.pi) (μ : ℂ) := by
    have htr_map : (M.map Complex.ofReal).trace = Complex.ofReal M.trace := by
      simp [Matrix.trace_fin_two]
    have hdet_map : (M.map Complex.ofReal).det = Complex.ofReal M.det := by
      simp [Matrix.det_fin_two]
    rw [isFloquetMultiplier_iff]
    change ((TauCeti.monodromyOp P (2 * Real.pi) 0).map Complex.ofReal).charpoly.eval (μ : ℂ) = 0
    rw [TauCeti.monodromyOp_zero_right]
    change ((M.map Complex.ofReal).charpoly).eval (μ : ℂ) = 0
    rw [Matrix.charpoly_fin_two]
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, htr_map, hdet_map]
    exact_mod_cast hquad_μ
  have hM_det : M.det = Real.exp (-2 * Real.pi * 500) * Real.exp (-2 * Real.pi * 1) := by
    have hd := TauCeti.det_monodromyOp_eq_exp_integral_trace hP_cont hP_per 0
    rw [TauCeti.monodromyOp_zero_right] at hd
    change M.det = _ at hd
    simp only [P, p₁₁, p₂₂, trace_planarMatrix, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul] at hd
    rw [hd, ← Real.exp_add]
    congr 1; ring
  have hnot_root : ∀ lam : ℝ, 0 < lam → lam < 1 → M.det ≤ lam →
      ¬ IsFloquetMultiplier p₁₁ p₁₂ p₂₁ p₂₂ (2 * Real.pi) (lam : ℂ) := by
    intro lam hlam_pos hlam_lt1 hlam_ge hmult
    have htr_map : (M.map Complex.ofReal).trace = Complex.ofReal M.trace := by
      simp [Matrix.trace_fin_two]
    have hdet_map : (M.map Complex.ofReal).det = Complex.ofReal M.det := by
      simp [Matrix.det_fin_two]
    rw [isFloquetMultiplier_iff] at hmult
    change ((TauCeti.monodromyOp P (2 * Real.pi) 0).map Complex.ofReal).charpoly.eval (lam : ℂ) = 0
      at hmult
    rw [TauCeti.monodromyOp_zero_right] at hmult
    change ((M.map Complex.ofReal).charpoly).eval (lam : ℂ) = 0 at hmult
    rw [Matrix.charpoly_fin_two] at hmult
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, htr_map, hdet_map] at hmult
    have hquad_lam : lam ^ 2 - M.trace * lam + M.det = 0 := by exact_mod_cast hmult
    have hfac : (lam - μ) * (lam + μ - M.trace) = 0 := by linear_combination hquad_lam - hquad_μ
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · have hprod : lam * μ = M.det := by linear_combination μ * h2 - hquad_μ
      nlinarith
  have hnot_uas : ¬ IsUniformlyAsymptoticallyStableNonaut (linearField P) 0 := by
    intro huas
    have hlt := (thm4_1_part2 hP_cont hT hP_per).mp huas (μ : ℂ) hmult_μ
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hlt
    linarith
  refine ⟨?_, ?_, ⟨(μ : ℂ), hmult_μ, by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith⟩, hnot_uas⟩
  · rw [intervalIntegral.integral_zero, Real.exp_zero, mul_one]
    refine hnot_root (Real.exp (-2 * Real.pi * 500)) (Real.exp_pos _)
      (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])) ?_
    rw [hM_det]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos]))
  · rw [intervalIntegral.integral_zero, Real.exp_zero, mul_one]
    refine hnot_root (Real.exp (-2 * Real.pi * 1)) (Real.exp_pos _)
      (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])) ?_
    rw [hM_det]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos]))

/-! ### 3. Unconditional Specialization at `α = -1` -/

/-- **Exact specialization of Example 1 at `α = -1`**:
when `α = -1`, the off-diagonal coupling `ex1Coef (-1) β t` vanishes identically (`a ≡ 0`), so for
every `β > 1`, `A - B > 0`, and continuous `2π`-periodic `m : ℝ → ℝ`:
1. the true associated Riccati equation `σ' = sin t + (B - A) σ` admits the explicit `2π`-periodic
   solution `σ(t) = ((A - B) sin t - cos t) / ((A - B)^2 + 1)` with `∫_0^{2π} a(t) σ(t) dt = 0`,
2. `lam₁ = exp(-2π A) exp(∫_0^{2π} m(t) dt)` and `lam₂ = exp(-2π B) exp(∫_0^{2π} m(t) dt)` are the
   exact Floquet multipliers of Eq. (24), and
3. the planar system Eq. (24) is uniformly asymptotically stable on `[0, ∞)` if and only if
   `∫_0^{2π} m(t) dt < 2π B` (which also implies `∫_0^{2π} m(t) dt < 2π A`). -/
theorem ex1_alpha_neg_one {A B β : ℝ} {m : ℝ → ℝ}
    (hβ : 1 < β) (hAB : 0 < A - B)
    (hm_cont : Continuous m) (hm_per : Function.Periodic m (2 * Real.pi)) :
    let _ := hβ
    let T : ℝ := 2 * Real.pi
    let p₁₁ : ℝ → ℝ := fun t ↦ m t - A
    let p₁₂ : ℝ → ℝ := Real.sin
    let p₂₁ : ℝ → ℝ := ex1Coef (-1) β
    let p₂₂ : ℝ → ℝ := fun t ↦ m t - B
    let lam₁ : ℝ := Real.exp (-2 * Real.pi * A) * Real.exp (∫ t in (0 : ℝ)..T, m t)
    let lam₂ : ℝ := Real.exp (-2 * Real.pi * B) * Real.exp (∫ t in (0 : ℝ)..T, m t)
    (∃ σ : ℝ → ℝ, IsAssocRiccatiSol p₁₁ p₁₂ p₂₁ p₂₂ σ ∧ Function.Periodic σ T ∧
      ∫ t in (0 : ℝ)..T, p₂₁ t * σ t = 0) ∧
    (Polynomial.X - Polynomial.C (lam₁ : ℂ)) * (Polynomial.X - Polynomial.C (lam₂ : ℂ)) =
      ((TauCeti.monodromyOp (planarMatrix p₁₁ p₁₂ p₂₁ p₂₂) T 0).map
        Complex.ofReal).charpoly ∧
    (IsUniformlyAsymptoticallyStableNonaut
        (linearField (planarMatrix p₁₁ p₁₂ p₂₁ p₂₂)) 0 ↔
      (∫ t in (0 : ℝ)..T, m t) < 2 * Real.pi * B ∧
        (∫ t in (0 : ℝ)..T, m t) < 2 * Real.pi * A) := by
  dsimp only
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  let p₁₁ : ℝ → ℝ := fun t ↦ m t - A
  let p₁₂ : ℝ → ℝ := Real.sin
  let p₂₁ : ℝ → ℝ := ex1Coef (-1) β
  let p₂₂ : ℝ → ℝ := fun t ↦ m t - B
  let σ : ℝ → ℝ := fun t ↦ ((A - B) * Real.sin t - Real.cos t) / ((A - B) ^ 2 + 1)
  have hden_pos : 0 < (A - B) ^ 2 + 1 := by positivity
  have hσ_sol : IsAssocRiccatiSol p₁₁ p₁₂ p₂₁ p₂₂ σ := by
    rw [isAssocRiccatiSol_iff]
    intro t
    have hd : HasDerivAt (fun s ↦ (A - B) * Real.sin s - Real.cos s)
        ((A - B) * Real.cos t - (-Real.sin t)) t :=
      ((Real.hasDerivAt_sin t).const_mul (A - B)).sub (Real.hasDerivAt_cos t)
    refine (hd.div_const ((A - B) ^ 2 + 1)).congr_deriv ?_
    simp only [σ, p₁₁, p₁₂, p₂₁, p₂₂, ex1Coef_neg_one]
    field_simp [hden_pos.ne']
    ring
  have hσ_per : Function.Periodic σ (2 * Real.pi) := fun t ↦ by
    simp [σ, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hp₁₁_cont : Continuous p₁₁ := hm_cont.sub continuous_const
  have hp₂₂_cont : Continuous p₂₂ := hm_cont.sub continuous_const
  have hp₁₁_per : Function.Periodic p₁₁ (2 * Real.pi) := fun t ↦ by simp [p₁₁, hm_per t]
  have hp₂₂_per : Function.Periodic p₂₂ (2 * Real.pi) := fun t ↦ by simp [p₂₂, hm_per t]
  have hcp := charpoly_of_periodic_assocRiccatiSol hT hp₁₁_cont Real.continuous_sin
    (continuous_ex1Coef hβ) hp₂₂_cont hp₁₁_per Real.sin_periodic (periodic_ex1Coef (-1) β)
    hp₂₂_per hσ_sol hσ_per
  dsimp only at hcp
  have hlam1_eq : Real.exp (∫ t in (0 : ℝ)..(2 * Real.pi), (p₂₂ t + p₂₁ t * σ t)) =
      Real.exp (-2 * Real.pi * B) * Real.exp (∫ t in (0 : ℝ)..(2 * Real.pi), m t) := by
    have hint : ∫ t in (0 : ℝ)..(2 * Real.pi), (p₂₂ t + p₂₁ t * σ t) =
        (∫ t in (0 : ℝ)..(2 * Real.pi), m t) + (-2 * Real.pi * B) := by
      have hrew : (fun t ↦ p₂₂ t + p₂₁ t * σ t) = fun t ↦ m t - B := by
        ext t; simp [p₂₂, p₂₁, ex1Coef_neg_one]
      rw [hrew, intervalIntegral.integral_sub (hm_cont.intervalIntegrable 0 (2 * Real.pi))
        (continuous_const.intervalIntegrable 0 (2 * Real.pi)), intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
      ring
    rw [hint, Real.exp_add, mul_comm]
  have hlam2_eq : Real.exp (∫ t in (0 : ℝ)..(2 * Real.pi), (p₁₁ t - p₂₁ t * σ t)) =
      Real.exp (-2 * Real.pi * A) * Real.exp (∫ t in (0 : ℝ)..(2 * Real.pi), m t) := by
    have hint : ∫ t in (0 : ℝ)..(2 * Real.pi), (p₁₁ t - p₂₁ t * σ t) =
        (∫ t in (0 : ℝ)..(2 * Real.pi), m t) + (-2 * Real.pi * A) := by
      have hrew : (fun t ↦ p₁₁ t - p₂₁ t * σ t) = fun t ↦ m t - A := by
        ext t; simp [p₁₁, p₂₁, ex1Coef_neg_one]
      rw [hrew, intervalIntegral.integral_sub (hm_cont.intervalIntegrable 0 (2 * Real.pi))
        (continuous_const.intervalIntegrable 0 (2 * Real.pi)), intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
      ring
    rw [hint, Real.exp_add, mul_comm]
  rw [hlam1_eq, hlam2_eq, mul_comm (Polynomial.X - _)] at hcp
  refine ⟨⟨σ, hσ_sol, hσ_per, by simp [ex1Coef_neg_one]⟩, hcp, ?_⟩
  let P := planarMatrix p₁₁ p₁₂ p₂₁ p₂₂
  have hP_cont : Continuous P := continuous_planarMatrix hp₁₁_cont Real.continuous_sin
    (continuous_ex1Coef hβ) hp₂₂_cont
  have hP_per : Function.Periodic P (2 * Real.pi) :=
    periodic_planarMatrix hp₁₁_per Real.sin_periodic (periodic_ex1Coef (-1) β) hp₂₂_per
  rw [thm4_1_part2 hP_cont hT hP_per]
  set lam₁ : ℝ := Real.exp (-2 * Real.pi * A) * Real.exp (∫ t in (0 : ℝ)..(2 * Real.pi), m t)
  set lam₂ : ℝ := Real.exp (-2 * Real.pi * B) * Real.exp (∫ t in (0 : ℝ)..(2 * Real.pi), m t)
  have hroots : ∀ z : ℂ, IsFloquetMultiplierN P (2 * Real.pi) z ↔
      z = (lam₁ : ℂ) ∨ z = (lam₂ : ℂ) := by
    intro z
    rw [isFloquetMultiplierN_iff, ← hcp, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C,
      mul_eq_zero, sub_eq_zero, sub_eq_zero]
  constructor
  · intro hlt
    have hlt₂ := hlt (lam₂ : ℂ) ((hroots (lam₂ : ℂ)).mpr (Or.inr rfl))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hlt₂
    have hsum_lt : -2 * Real.pi * B + ∫ t in (0 : ℝ)..(2 * Real.pi), m t < 0 := by
      rw [← Real.exp_lt_one_iff, Real.exp_add]
      exact hlt₂
    refine ⟨by linarith, by nlinarith [Real.pi_pos]⟩
  · rintro ⟨hmB, hmA⟩ z hz
    rcases (hroots z).mp hz with rfl | rfl
    · dsimp only [lam₁]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), ← Real.exp_add,
        Real.exp_lt_one_iff]
      linarith
    · dsimp only [lam₂]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), ← Real.exp_add,
        Real.exp_lt_one_iff]
      linarith

/-! ### 4. Repaired General-`α` Theorem for Example 1 -/

/-- **Repaired general-`α` theorem for Example 1**:
for `1 < β`, `0 < A - B`, continuous `2π`-periodic `m : ℝ → ℝ`, and the sharp small-coupling
condition `4 * |α + 1| / (β - 1) < (A - B) ^ 2`, there exists a `2π`-periodic global solution
`ρ` of the swapped associated Riccati equation `ρ' = a(t) + (A - B) ρ - sin t * ρ^2` with
`|ρ(t)| ≤ (A - B) / 2` on `[0, 2π]` such that:
1. `lam₁ := exp(∫_0^{2π} (m(t) - A + sin t * ρ(t)) dt)` and
   `lam₂ := exp(∫_0^{2π} (m(t) - B - sin t * ρ(t)) dt)` are the exact Floquet multipliers of
   Eq. (24) (factoring the monodromy characteristic polynomial),
2. `lam₁` and `lam₂` satisfy the two-sided bounds
   `exp(∫_0^{2π} m - 2π A - 2(A - B)) ≤ lam₁ ≤ exp(∫_0^{2π} m - 2π A + 2(A - B))` and
   `exp(∫_0^{2π} m - 2π B - 2(A - B)) ≤ lam₂ ≤ exp(∫_0^{2π} m - 2π B + 2(A - B))`,
3. whenever `∫_0^{2π} sin t * ρ(t) dt = 0` (in particular when `α = -1`),
   `lam₁ = exp(-2π A) exp(∫_0^{2π} m(t) dt)` and `lam₂ = exp(-2π B) exp(∫_0^{2π} m(t) dt)`, and
4. whenever `(∫_0^{2π} m(t) dt) + 2 (A - B) < 2π B`, the planar system Eq. (24) is
   uniformly asymptotically stable on `[0, ∞)`. -/
theorem ex1_repaired {A B α β : ℝ} {m : ℝ → ℝ}
    (hβ : 1 < β) (hAB : 0 < A - B)
    (hm_cont : Continuous m) (hm_per : Function.Periodic m (2 * Real.pi))
    (hsmall : 4 * |α + 1| / (β - 1) < (A - B) ^ 2) :
    let T : ℝ := 2 * Real.pi
    let p₁₁ : ℝ → ℝ := fun t ↦ m t - A
    let p₁₂ : ℝ → ℝ := Real.sin
    let p₂₁ : ℝ → ℝ := ex1Coef α β
    let p₂₂ : ℝ → ℝ := fun t ↦ m t - B
    ∃ ρ : ℝ → ℝ, IsAssocRiccatiSol p₂₂ p₂₁ p₁₂ p₁₁ ρ ∧ Function.Periodic ρ T ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, |ρ t| ≤ (A - B) / 2) ∧
      let lam₁ : ℝ := Real.exp (∫ t in (0 : ℝ)..T, (p₁₁ t + Real.sin t * ρ t))
      let lam₂ : ℝ := Real.exp (∫ t in (0 : ℝ)..T, (p₂₂ t - Real.sin t * ρ t))
      (Polynomial.X - Polynomial.C (lam₁ : ℂ)) * (Polynomial.X - Polynomial.C (lam₂ : ℂ)) =
        ((TauCeti.monodromyOp (planarMatrix p₁₁ p₁₂ p₂₁ p₂₂) T 0).map
          Complex.ofReal).charpoly ∧
      (Real.exp ((∫ t in (0 : ℝ)..T, m t) - 2 * Real.pi * A - 2 * (A - B)) ≤ lam₁ ∧
        lam₁ ≤ Real.exp ((∫ t in (0 : ℝ)..T, m t) - 2 * Real.pi * A + 2 * (A - B))) ∧
      (Real.exp ((∫ t in (0 : ℝ)..T, m t) - 2 * Real.pi * B - 2 * (A - B)) ≤ lam₂ ∧
        lam₂ ≤ Real.exp ((∫ t in (0 : ℝ)..T, m t) - 2 * Real.pi * B + 2 * (A - B))) ∧
      ((∫ t in (0 : ℝ)..T, Real.sin t * ρ t = 0) →
        lam₁ = Real.exp (-2 * Real.pi * A) * Real.exp (∫ t in (0 : ℝ)..T, m t) ∧
          lam₂ = Real.exp (-2 * Real.pi * B) * Real.exp (∫ t in (0 : ℝ)..T, m t)) ∧
      (α = -1 →
        lam₁ = Real.exp (-2 * Real.pi * A) * Real.exp (∫ t in (0 : ℝ)..T, m t) ∧
          lam₂ = Real.exp (-2 * Real.pi * B) * Real.exp (∫ t in (0 : ℝ)..T, m t)) ∧
      (((∫ t in (0 : ℝ)..T, m t) + 2 * (A - B) < 2 * Real.pi * B) →
        IsUniformlyAsymptoticallyStableNonaut
          (linearField (planarMatrix p₁₁ p₁₂ p₂₁ p₂₂)) 0) := by
  dsimp only
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  let p₁₁ : ℝ → ℝ := fun t ↦ m t - A
  let p₁₂ : ℝ → ℝ := Real.sin
  let p₂₁ : ℝ → ℝ := ex1Coef α β
  let p₂₂ : ℝ → ℝ := fun t ↦ m t - B
  have hp₁₁_cont : Continuous p₁₁ := hm_cont.sub continuous_const
  have hp₂₂_cont : Continuous p₂₂ := hm_cont.sub continuous_const
  have hp₁₁_per : Function.Periodic p₁₁ (2 * Real.pi) := fun t ↦ by simp [p₁₁, hm_per t]
  have hp₂₂_per : Function.Periodic p₂₂ (2 * Real.pi) := fun t ↦ by simp [p₂₂, hm_per t]
  obtain ⟨ρ, hρ_sol, hρ_per, hρ_bd, hcp_swap, hlam1_bd, hlam2_bd, horth, hzero_cases⟩ :=
    thm1_5_repaired (A := 1) (b₀ := A - B) hT hp₂₂_cont (continuous_ex1Coef hβ)
      Real.continuous_sin hp₁₁_cont hp₂₂_per (periodic_ex1Coef α β) Real.sin_periodic hp₁₁_per
      zero_lt_one hAB (by simp) (integral_ex1Coef_two_pi hβ)
      (fun t ↦ Real.abs_sin_le_one t) (fun t ↦ by simp [p₂₂, p₁₁])
      (fun t _ ↦ by
        have h1 := abs_ex1Coef_le (α := α) hβ t
        have h2 : |α + 1| / (β - 1) < (A - B) ^ 2 / (4 * 1) := by
          calc |α + 1| / (β - 1) = (4 * |α + 1| / (β - 1)) / (4 * 1) := by ring
            _ < (A - B) ^ 2 / (4 * 1) := div_lt_div_of_pos_right hsmall (by norm_num)
        exact h1.trans_lt h2)
  have hρ_bd' : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |ρ t| ≤ (A - B) / 2 := by
    intro t ht; simpa using hρ_bd t ht
  refine ⟨ρ, hρ_sol, hρ_per, hρ_bd', ?_⟩
  set lam₁ : ℝ := Real.exp (∫ t in (0 : ℝ)..(2 * Real.pi), (p₁₁ t + Real.sin t * ρ t))
  set lam₂ : ℝ := Real.exp (∫ t in (0 : ℝ)..(2 * Real.pi), (p₂₂ t - Real.sin t * ρ t))
  let P := planarMatrix p₁₁ p₁₂ p₂₁ p₂₂
  let Q := planarMatrix p₂₂ p₂₁ p₁₂ p₁₁
  have hP_cont : Continuous P :=
    continuous_planarMatrix hp₁₁_cont Real.continuous_sin (continuous_ex1Coef hβ) hp₂₂_cont
  have hQ_cont : Continuous Q :=
    continuous_planarMatrix hp₂₂_cont (continuous_ex1Coef hβ) Real.continuous_sin hp₁₁_cont
  have hP_per : Function.Periodic P (2 * Real.pi) :=
    periodic_planarMatrix hp₁₁_per Real.sin_periodic (periodic_ex1Coef α β) hp₂₂_per
  have hcp_eq : ((TauCeti.monodromyOp Q (2 * Real.pi) 0).map Complex.ofReal).charpoly =
      ((TauCeti.monodromyOp P (2 * Real.pi) 0).map Complex.ofReal).charpoly := by
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    have hS_sq : S * S = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
    have hconj : ∀ t : ℝ, S * P t * S = Q t := by
      intro t; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [S, P, Q, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have hprop_conj : ∀ t : ℝ,
        TauCeti.dysonSeriesLeft Q t = S * TauCeti.dysonSeriesLeft P t * S := by
      intro t
      let mulS_L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
        (LinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ) S).toContinuousLinearMap
      let mulS_R : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
        ((LinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ)).flip S).toContinuousLinearMap
      have hsol : ∀ s : ℝ, HasDerivAt (fun r ↦ S * TauCeti.dysonSeriesLeft P r * S)
          (Q s * (S * TauCeti.dysonSeriesLeft P s * S)) s := by
        intro s
        have h1 : HasDerivAt (fun r ↦ mulS_L (TauCeti.dysonSeriesLeft P r))
            (S * (P s * TauCeti.dysonSeriesLeft P s)) s :=
          mulS_L.hasFDerivAt.comp_hasDerivAt s (TauCeti.hasDerivAt_dysonSeriesLeft hP_cont s)
        have h2 : HasDerivAt (fun r ↦ mulS_R (S * TauCeti.dysonSeriesLeft P r))
            (S * (P s * TauCeti.dysonSeriesLeft P s) * S) s :=
          mulS_R.hasFDerivAt.comp_hasDerivAt s h1
        refine h2.congr_deriv ?_
        calc S * (P s * TauCeti.dysonSeriesLeft P s) * S
            = (S * P s * S) * (S * TauCeti.dysonSeriesLeft P s * S) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc S S, hS_sq, Matrix.one_mul]
          _ = Q s * (S * TauCeti.dysonSeriesLeft P s * S) := by rw [hconj s]
      ext i j
      have hvec : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ),
          M 0 j • (![1, 0] : Fin 2 → ℝ) + M 1 j • (![0, 1] : Fin 2 → ℝ) =
            M *ᵥ Pi.single j (1 : ℝ) := by
        intro M; ext k; fin_cases k <;> fin_cases j <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hmat_entry : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ),
          (M *ᵥ Pi.single j (1 : ℝ)) i = M i j := by
        intro M; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hcol_deriv : ∀ s : ℝ,
          HasDerivAt (fun r ↦ (S * TauCeti.dysonSeriesLeft P r * S) *ᵥ Pi.single j (1 : ℝ))
            (Q s *ᵥ ((S * TauCeti.dysonSeriesLeft P s * S) *ᵥ Pi.single j (1 : ℝ))) s := by
        intro s
        let eval_kj (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
          ({ toFun := fun M ↦ M k j
             map_add' := fun _ _ ↦ rfl
             map_smul' := fun _ _ ↦ rfl } :
            Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
        have hd0 := (eval_kj 0).hasFDerivAt.comp_hasDerivAt s (hsol s)
        have hd1 := (eval_kj 1).hasFDerivAt.comp_hasDerivAt s (hsol s)
        have hd := (hd0.smul_const (![1, 0] : Fin 2 → ℝ)).add (hd1.smul_const (![0, 1] : Fin 2 → ℝ))
        refine (hd.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun r ↦ (hvec _).symm)).congr_deriv ?_
        change (Q s * (S * TauCeti.dysonSeriesLeft P s * S)) 0 j • (![1, 0] : Fin 2 → ℝ) +
          (Q s * (S * TauCeti.dysonSeriesLeft P s * S)) 1 j • (![0, 1] : Fin 2 → ℝ) =
          Q s *ᵥ ((S * TauCeti.dysonSeriesLeft P s * S) *ᵥ Pi.single j (1 : ℝ))
        rw [hvec]
        ext k; fin_cases k <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hcol := congrFun (TauCeti.eq_dysonSeriesLeft_mulVec hQ_cont hcol_deriv t) i
      rw [TauCeti.dysonSeriesLeft_zero, Matrix.mul_one, hS_sq, Matrix.one_mulVec,
        hmat_entry, hmat_entry] at hcol
      exact hcol.symm
    have htr_eq : (TauCeti.monodromyOp Q (2 * Real.pi) 0).trace =
        (TauCeti.monodromyOp P (2 * Real.pi) 0).trace := by
      rw [TauCeti.monodromyOp_zero_right, TauCeti.monodromyOp_zero_right,
        hprop_conj (2 * Real.pi), Matrix.trace_mul_cycle, hS_sq, Matrix.one_mul]
    have hdet_eq : (TauCeti.monodromyOp Q (2 * Real.pi) 0).det =
        (TauCeti.monodromyOp P (2 * Real.pi) 0).det := by
      rw [TauCeti.monodromyOp_zero_right, TauCeti.monodromyOp_zero_right,
        hprop_conj (2 * Real.pi), Matrix.det_mul, Matrix.det_mul, mul_comm _ S.det,
        ← mul_assoc, ← Matrix.det_mul, hS_sq, Matrix.det_one, one_mul]
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two]
    have htr_c : ((TauCeti.monodromyOp Q (2 * Real.pi) 0).map Complex.ofReal).trace =
        ((TauCeti.monodromyOp P (2 * Real.pi) 0).map Complex.ofReal).trace := by
      have h1 : ((TauCeti.monodromyOp Q (2 * Real.pi) 0).map Complex.ofReal).trace =
          Complex.ofReal (TauCeti.monodromyOp Q (2 * Real.pi) 0).trace := by
        simp [Matrix.trace_fin_two]
      have h2 : ((TauCeti.monodromyOp P (2 * Real.pi) 0).map Complex.ofReal).trace =
          Complex.ofReal (TauCeti.monodromyOp P (2 * Real.pi) 0).trace := by
        simp [Matrix.trace_fin_two]
      rw [h1, h2, htr_eq]
    have hdet_c : ((TauCeti.monodromyOp Q (2 * Real.pi) 0).map Complex.ofReal).det =
        ((TauCeti.monodromyOp P (2 * Real.pi) 0).map Complex.ofReal).det := by
      have h1 : ((TauCeti.monodromyOp Q (2 * Real.pi) 0).map Complex.ofReal).det =
          Complex.ofReal (TauCeti.monodromyOp Q (2 * Real.pi) 0).det := by
        simp [Matrix.det_fin_two]
      have h2 : ((TauCeti.monodromyOp P (2 * Real.pi) 0).map Complex.ofReal).det =
          Complex.ofReal (TauCeti.monodromyOp P (2 * Real.pi) 0).det := by
        simp [Matrix.det_fin_two]
      rw [h1, h2, hdet_eq]
    rw [htr_c, hdet_c]
  have hcp : (Polynomial.X - Polynomial.C (lam₁ : ℂ)) * (Polynomial.X - Polynomial.C (lam₂ : ℂ)) =
      ((TauCeti.monodromyOp P (2 * Real.pi) 0).map Complex.ofReal).charpoly := by
    rw [← hcp_eq]; exact hcp_swap
  have hint_p11 : ∫ t in (0 : ℝ)..(2 * Real.pi), p₁₁ t =
      (∫ t in (0 : ℝ)..(2 * Real.pi), m t) - 2 * Real.pi * A := by
    rw [intervalIntegral.integral_sub (hm_cont.intervalIntegrable 0 (2 * Real.pi))
      (continuous_const.intervalIntegrable 0 (2 * Real.pi)), intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
  have hint_p22 : ∫ t in (0 : ℝ)..(2 * Real.pi), p₂₂ t =
      (∫ t in (0 : ℝ)..(2 * Real.pi), m t) - 2 * Real.pi * B := by
    rw [intervalIntegral.integral_sub (hm_cont.intervalIntegrable 0 (2 * Real.pi))
      (continuous_const.intervalIntegrable 0 (2 * Real.pi)), intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
  have herr_eq : ((A - B) / (2 * (1 : ℝ))) * ∫ t in (0 : ℝ)..(2 * Real.pi), |Real.sin t| =
      2 * (A - B) := by
    rw [integral_abs_sin_two_pi]; ring
  have hbd1 : Real.exp ((∫ t in (0 : ℝ)..(2 * Real.pi), m t) - 2 * Real.pi * A - 2 * (A - B)) ≤
      lam₁ ∧
      lam₁ ≤ Real.exp ((∫ t in (0 : ℝ)..(2 * Real.pi), m t) - 2 * Real.pi * A + 2 * (A - B)) := by
    simpa only [hint_p11, herr_eq] using hlam1_bd
  have hbd2 : Real.exp ((∫ t in (0 : ℝ)..(2 * Real.pi), m t) - 2 * Real.pi * B - 2 * (A - B)) ≤
      lam₂ ∧
      lam₂ ≤ Real.exp ((∫ t in (0 : ℝ)..(2 * Real.pi), m t) - 2 * Real.pi * B + 2 * (A - B)) := by
    simpa only [hint_p22, herr_eq] using hlam2_bd
  have horth' : (∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin t * ρ t = 0) →
      lam₁ = Real.exp (-2 * Real.pi * A) * Real.exp (∫ t in (0 : ℝ)..(2 * Real.pi), m t) ∧
        lam₂ = Real.exp (-2 * Real.pi * B) * Real.exp (∫ t in (0 : ℝ)..(2 * Real.pi), m t) := by
    intro h0
    obtain ⟨h1, h2⟩ := horth h0
    rw [hint_p11, sub_eq_add_neg, Real.exp_add, mul_comm, ← neg_mul, ← neg_mul] at h1
    rw [hint_p22, sub_eq_add_neg, Real.exp_add, mul_comm, ← neg_mul, ← neg_mul] at h2
    exact ⟨h1, h2⟩
  refine ⟨hcp, hbd1, hbd2, horth', fun hα ↦ ?_, fun hstab ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hzero_cases (Or.inr fun t ↦ by simp [hα])
    rw [hint_p11, sub_eq_add_neg, Real.exp_add, mul_comm, ← neg_mul, ← neg_mul] at h1
    rw [hint_p22, sub_eq_add_neg, Real.exp_add, mul_comm, ← neg_mul, ← neg_mul] at h2
    exact ⟨h1, h2⟩
  · rw [thm4_1_part2 hP_cont hT hP_per]
    intro z hz
    rw [isFloquetMultiplierN_iff, ← hcp, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C,
      mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
    rcases hz with rfl | rfl
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact hbd1.2.trans_lt (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact hbd2.2.trans_lt (Real.exp_lt_one_iff.mpr (by linarith))

end Papers.arxiv_1705_02373
