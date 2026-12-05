module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson L. A. de Araujo, Abílio Lemos,
   Alexandre M. Alves, "Conditions to the existence of center in planar systems and center for
   Abel equations", arXiv:1707.02664 (v1), https://arxiv.org/abs/1707.02664. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_1707_02664.AbelOperator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Parity Characterizations, Integral Criterion, and Centers for Abel Equations

This module formalizes under standard Lean axioms the parity characterizations of infinitely many
small closed even solutions, the integral criterion for a center at the origin, the odd-coefficient
center theorem, the composition condition of Alwash and Lloyd, and the trigonometric Abel family
for the cubic-quadratic Abel differential equation `x'(t) = f(t) x(t)^3 + g(t) x(t)^2`.

## Main declarations

* `Papers.arxiv_1707_02664.exists_closed_even_abelSolIcc_of_odd`,
  `Papers.arxiv_1707_02664.exists_closed_even_abelSolIcc_of_nonneg`,
  `Papers.arxiv_1707_02664.exists_closed_even_abelSolIcc_of_nonpos`: Schauder fixed-point
  existence of closed even solutions of `x' = f x^3 + g x^2` on `[-a, a]` for small positive and
  negative initial values `x(-a) = ρ` when `f` and `g` are odd.
* `Papers.arxiv_1707_02664.HasInfinitelyManySmallClosedEvenSols`,
  `Papers.arxiv_1707_02664.infinite_small_closed_even_abelSolIcc_iff_isOddIcc_right`,
  `Papers.arxiv_1707_02664.infinite_small_closed_even_abelSolIcc_iff_isOddIcc_left`,
  `Papers.arxiv_1707_02664.exists_closed_even_of_isAbelSolIcc_near_zero`: equivalence between
  infinitely many small closed even solutions and oddness of the remaining coefficient when one of
  `f, g` is odd, together with local evenness of all solutions near zero when both are odd.
* `Papers.arxiv_1707_02664.norm_le_two_abs_of_isAbelSolIcc`: a priori supremum bound
  `‖x‖ ≤ 2 |ρ|` for small-initial-value solutions of the Abel differential equation on `[a, b]`.
* `Papers.arxiv_1707_02664.integral_g_eq_zero_of_forall_pos_closed`,
  `Papers.arxiv_1707_02664.hasAbelCenterIcc_iff_exists_integral_eq_zero`,
  `Papers.arxiv_1707_02664.hasAbelCenterIcc_symm_iff_exists_integral_eq_zero`: necessary and
  sufficient integral conditions `∫ g = 0` and `∫ f x(·, ρ) = 0` for `x = 0` to be a center on
  `[a, b]` and `[-a, a]`.
* `Papers.arxiv_1707_02664.hasAbelCenterIcc_of_isOddIcc`: odd continuous coefficients `f, g` on
  `[-a, a]` ensure a center at `x = 0`.
* `Papers.arxiv_1707_02664.hasAbelCenterIcc_of_composition`,
  `Papers.arxiv_1707_02664.hasAbelCenterIcc_of_composition_icc`: composition criterion
  `f(t) = fHat(σ(t)) σ'(t)`, `g(t) = gHat(σ(t)) σ'(t)` with `σ(a) = σ(b)` for an Abel center.
* `Papers.arxiv_1707_02664.trigAbelCoeff`,
  `Papers.arxiv_1707_02664.hasAbelCenterIcc_trig_abel_of_det_eq_zero`,
  `Papers.arxiv_1707_02664.example1_9_converse_counterexample`,
  `Papers.arxiv_1707_02664.not_hasAbelCenterIcc_zero_one`: trigonometric Abel equations with a
  center, even-coefficient counterexample to the converse of the oddness criterion, and a negative
  benchmark with no center.

## Source correspondence

* Section 1.3, Theorem 1.6 (lines 350–352) and Section 2.2 (lines 575–622 of `arXiv:1707.02664v1`,
  including Remark 2.4): `exists_closed_even_abelSolIcc_of_odd`,
  `exists_closed_even_abelSolIcc_of_nonneg`, `exists_closed_even_abelSolIcc_of_nonpos`,
  `infinite_small_closed_even_abelSolIcc_iff_isOddIcc_right`.
* Section 1.3, Theorem 1.7 (lines 354–360) and Section 2.3 (lines 640–658):
  `infinite_small_closed_even_abelSolIcc_iff_isOddIcc_left`,
  `exists_closed_even_of_isAbelSolIcc_near_zero`.
* Section 2.3, Lemma 2.5 (Equation (2.8), lines 630–639):
  `integral_g_eq_zero_of_forall_pos_closed`, `hasAbelCenterIcc_iff_exists_integral_eq_zero`,
  `hasAbelCenterIcc_symm_iff_exists_integral_eq_zero`.
* Section 1.3, Theorem 1.8 (lines 363–365) and Section 2.3 (lines 656–665):
  `hasAbelCenterIcc_of_isOddIcc`.
* Section 1.3, Example 1.9, Equations (1.16)–(1.18), and Proposition 1.10 (lines 370–398):
  `hasAbelCenterIcc_of_composition`, `trigAbelCoeff`, `hasAbelCenterIcc_trig_abel_of_det_eq_zero`,
  `example1_9_converse_counterexample`, `not_hasAbelCenterIcc_zero_one`.

## Formalization notes

See `README.md` (`## Formalization Notes`).
-/

public section

open Filter Function MeasureTheory Metric Set Topology

namespace Papers.arxiv_1707_02664

/-! ### Schauder Fixed-Point Existence of Closed Even Solutions -/

/-- When `f` and `g` are odd continuous functions on `[-a, a]` (`0 < a`), `0 < M`, `|ρ| < M / 2`,
and `4 * a * (‖f‖ * M + ‖g‖) * |ρ| < 1`, there exists a closed even solution `x` of the Abel
equation `x' = f x^3 + g x^2` on `[-a, a]` satisfying `‖x‖ ≤ 2 * |ρ|` and `x(-a) = ρ`. -/
theorem exists_closed_even_abelSolIcc_of_odd {a M : ℝ} (ha : 0 < a) (hM : 0 < M)
    {f g : C(Set.Icc (-a) a, ℝ)} (hf : IsOddIcc f) (hg : IsOddIcc g) {ρ : ℝ}
    (hρM : |ρ| < M / 2) (hρ : 4 * a * (‖f‖ * M + ‖g‖) * |ρ| < 1) :
    ∃ x : C(Set.Icc (-a) a, ℝ),
      IsClosedAbelSolIcc f g x ∧ IsEvenIcc x ∧ ‖x‖ ≤ 2 * |ρ| ∧
        x ⟨-a, Set.left_mem_Icc.mpr (by linarith)⟩ = ρ := by
  have hab : -a ≤ a := by linarith
  have h2ρM : 2 * |ρ| ≤ M := by linarith
  let T : C(evenClosedBallIcc a M, evenClosedBallIcc a M) :=
    ⟨fun x ↦ ⟨abelEvenBallOp ha hM.le f g hρ x,
        abelEvenBallOp_mem_evenClosedBallIcc ha hM.le hf hg hρ h2ρM x⟩,
      Continuous.subtype_mk (continuous_abelEvenBallOp ha hM.le f g hρ) _⟩
  obtain ⟨x, hx_fix⟩ := TauCeti.schauderFixedPoint_closedConvex
    (isClosed_evenClosedBallIcc a M) (convex_evenClosedBallIcc a M)
    ⟨0, zero_mem_evenClosedBallIcc hM.le⟩ T
    (isCompact_closure_range_abelEvenBallOp ha hM.le f g hρ)
  have hx_eq : abelEvenBallOp ha hM.le f g hρ x = x.1 := congrArg Subtype.val hx_fix
  have hx_mem := mem_evenClosedBallIcc.mp x.2
  let xB : closedBallIcc a M := ⟨x.1, mem_closedBallIcc.mpr hx_mem.1⟩
  have hx_sol_init : IsAbelSolIcc f g x.1 ∧ x.1 ⟨-a, Set.left_mem_Icc.mpr hab⟩ = ρ := by
    rw [isAbelSolIcc_and_init_iff_integral_eq hab]
    intro t
    have hD : 1 / 2 < abelIntegralDenom hab f g ρ x.1 t :=
      one_half_lt_abelIntegralDenom ha hM.le f g hρ xB.2 t
    refine ⟨by linarith, ?_⟩
    have ht := DFunLike.congr_fun hx_eq.symm t
    rwa [abelEvenBallOp_apply] at ht
  have hx_norm : ‖x.1‖ ≤ 2 * |ρ| := by
    have hball : x.1 = abelBallOp ha hM.le f g hρ xB := by
      rw [← hx_eq, abelEvenBallOp_def]
    rw [hball]
    exact norm_abelBallOp_le_two_abs ha hM.le f g hρ xB
  have hx_closed : IsClosedAbelSolIcc f g x.1 := by
    rw [isClosedAbelSolIcc_iff]
    refine ⟨hab, hx_sol_init.1, ?_⟩
    let tR : Set.Icc (-a) a := ⟨a, Set.right_mem_Icc.mpr hab⟩
    have hsymm : symmIcc tR = ⟨-a, Set.left_mem_Icc.mpr hab⟩ := by ext; simp [tR]
    have hev := (isEvenIcc_iff x.1).mp hx_mem.2 tR
    rwa [hsymm] at hev
  exact ⟨x.1, hx_closed, hx_mem.2, hx_norm, hx_sol_init.2⟩

/-- For nonnegative initial values `0 ≤ ρ < min (M / 2) (1 / (4 a (‖f‖ M + ‖g‖)))` with odd
coefficients `f, g ∈ C([-a, a], ℝ)` (`0 < a`, `0 < M`, `0 < ‖f‖ M + ‖g‖`), there exists a closed
even solution `x` of the Abel equation with `‖x‖ ≤ 2 * |ρ|` and `x(-a) = ρ`. -/
theorem exists_closed_even_abelSolIcc_of_nonneg {a M : ℝ} (ha : 0 < a) (hM : 0 < M)
    {f g : C(Set.Icc (-a) a, ℝ)} (hf : IsOddIcc f) (hg : IsOddIcc g)
    (hFG : 0 < ‖f‖ * M + ‖g‖) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ < min (M / 2) (1 / (4 * a * (‖f‖ * M + ‖g‖)))) :
    ∃ x : C(Set.Icc (-a) a, ℝ),
      IsClosedAbelSolIcc f g x ∧ IsEvenIcc x ∧ ‖x‖ ≤ 2 * |ρ| ∧
        x ⟨-a, Set.left_mem_Icc.mpr (by linarith)⟩ = ρ := by
  obtain ⟨hρM', hρFG⟩ := lt_min_iff.mp hρ
  have hρM : |ρ| < M / 2 := by rwa [abs_of_nonneg hρ0]
  exact exists_closed_even_abelSolIcc_of_odd ha hM hf hg hρM
    (mul_lt_one_of_lt_inv_four ha f g hρ0 hFG hρFG)

/-- For nonpositive initial values `-min (M / 2) (1 / (4 a (‖f‖ M + ‖g‖))) < ρ ≤ 0` with odd
coefficients `f, g ∈ C([-a, a], ℝ)` (`0 < a`, `0 < M`, `0 < ‖f‖ M + ‖g‖`), there exists a closed
even solution `x` of the Abel equation with `‖x‖ ≤ 2 * |ρ|` and `x(-a) = ρ`. -/
theorem exists_closed_even_abelSolIcc_of_nonpos {a M : ℝ} (ha : 0 < a) (hM : 0 < M)
    {f g : C(Set.Icc (-a) a, ℝ)} (hf : IsOddIcc f) (hg : IsOddIcc g)
    (hFG : 0 < ‖f‖ * M + ‖g‖) {ρ : ℝ}
    (hρ : -min (M / 2) (1 / (4 * a * (‖f‖ * M + ‖g‖))) < ρ) (hρ0 : ρ ≤ 0) :
    ∃ x : C(Set.Icc (-a) a, ℝ),
      IsClosedAbelSolIcc f g x ∧ IsEvenIcc x ∧ ‖x‖ ≤ 2 * |ρ| ∧
        x ⟨-a, Set.left_mem_Icc.mpr (by linarith)⟩ = ρ := by
  obtain ⟨hρM', hρFG⟩ := lt_min_iff.mp (neg_lt.mp hρ)
  have hneg0 : 0 ≤ -ρ := neg_nonneg.mpr hρ0
  have hρM : |ρ| < M / 2 := by rwa [← abs_neg, abs_of_nonneg hneg0]
  have hρ_mul : 4 * a * (‖f‖ * M + ‖g‖) * |ρ| < 1 := by
    rw [← abs_neg]
    exact mul_lt_one_of_lt_inv_four ha f g hneg0 hFG hρFG
  exact exists_closed_even_abelSolIcc_of_odd ha hM hf hg hρM hρ_mul

/-! ### Parity Characterizations of Infinitely Many Small Closed Even Solutions -/

/-- The Abel differential equation `x' = f x^3 + g x^2` on `[-a, a]` has infinitely many closed
even solutions near the zero solution if every open ball `{x | ‖x‖ < ε}` (`ε > 0`) in
`C([-a, a], ℝ)` contains infinitely many closed even solutions. -/
def HasInfinitelyManySmallClosedEvenSols {a : ℝ} (f g : C(Set.Icc (-a) a, ℝ)) : Prop :=
  ∀ ε > 0, {x : C(Set.Icc (-a) a, ℝ) |
    IsClosedAbelSolIcc f g x ∧ IsEvenIcc x ∧ ‖x‖ < ε}.Infinite

theorem hasInfinitelyManySmallClosedEvenSols_def {a : ℝ} (f g : C(Set.Icc (-a) a, ℝ)) :
    HasInfinitelyManySmallClosedEvenSols f g =
      (∀ ε > 0, {x : C(Set.Icc (-a) a, ℝ) |
        IsClosedAbelSolIcc f g x ∧ IsEvenIcc x ∧ ‖x‖ < ε}.Infinite) := by
  rfl

@[simp, grind =]
theorem hasInfinitelyManySmallClosedEvenSols_iff {a : ℝ} (f g : C(Set.Icc (-a) a, ℝ)) :
    HasInfinitelyManySmallClosedEvenSols f g ↔
      ∀ ε > 0, {x : C(Set.Icc (-a) a, ℝ) |
        IsClosedAbelSolIcc f g x ∧ IsEvenIcc x ∧ ‖x‖ < ε}.Infinite := by
  rfl

private theorem infinite_small_closed_even_of_odd {a : ℝ} (ha : 0 < a)
    {f g : C(Set.Icc (-a) a, ℝ)} (hf : IsOddIcc f) (hg : IsOddIcc g) :
    ∀ ε > 0, {x : C(Set.Icc (-a) a, ℝ) |
      IsClosedAbelSolIcc f g x ∧ IsEvenIcc x ∧ ‖x‖ < ε}.Infinite := by
  intro ε hε
  have hab : -a ≤ a := by linarith
  let C : ℝ := 4 * a * (‖f‖ * ε + ‖g‖ + 1)
  have hC : 0 < C := by positivity
  let δ : ℝ := min (ε / 2) (1 / C)
  have hδ : 0 < δ := by positivity
  have hδ_ε : δ ≤ ε / 2 := min_le_left _ _
  have hδ_C : C * δ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (min_le_right (ε / 2) (1 / C)) hC.le
    rwa [mul_one_div_cancel hC.ne'] at this
  let ρ : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
  have hsol : ∀ n : ℕ, ∃ x : C(Set.Icc (-a) a, ℝ),
      (IsClosedAbelSolIcc f g x ∧ IsEvenIcc x ∧ ‖x‖ < ε) ∧
        x ⟨-a, Set.left_mem_Icc.mpr hab⟩ = ρ n := by
    intro n
    have hn1 : 1 < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hρ_pos : 0 < ρ n := div_pos hδ (by linarith)
    have hρ_lt_δ : ρ n < δ := div_lt_self hδ hn1
    have hρ_abs : |ρ n| = ρ n := abs_of_pos hρ_pos
    have hρM : |ρ n| < ε / 2 := by linarith
    have hρ_mul : 4 * a * (‖f‖ * ε + ‖g‖) * |ρ n| < 1 := by
      calc 4 * a * (‖f‖ * ε + ‖g‖) * |ρ n|
          ≤ C * |ρ n| := mul_le_mul_of_nonneg_right (by simp only [C]; linarith) (abs_nonneg _)
        _ < C * δ := by rw [hρ_abs]; exact mul_lt_mul_of_pos_left hρ_lt_δ hC
        _ ≤ 1 := hδ_C
    obtain ⟨x, hx_cl, hx_ev, hx_norm, hx_init⟩ :=
      exists_closed_even_abelSolIcc_of_odd ha hε hf hg hρM hρ_mul
    exact ⟨x, ⟨hx_cl, hx_ev, by linarith⟩, hx_init⟩
  classical
  choose x hx_mem hx_init using hsol
  refine Set.infinite_of_injective_forall_mem (f := x) (fun m n hmn ↦ ?_) hx_mem
  have hρ_eq : ρ m = ρ n := by rw [← hx_init m, ← hx_init n, hmn]
  have hm0 : ((m : ℝ) + 2) ≠ 0 := by positivity
  have hn0 : ((n : ℝ) + 2) ≠ 0 := by positivity
  have hcast : (m : ℝ) + 2 = (n : ℝ) + 2 := by
    dsimp only [ρ] at hρ_eq
    exact (mul_left_cancel₀ hδ.ne' ((div_eq_div_iff hm0 hn0).mp hρ_eq)).symm
  exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))

private theorem exists_ne_zero_and_integral_sum_eq_of_infinite {a : ℝ} (ha : 0 < a)
    {f g : C(Set.Icc (-a) a, ℝ)}
    (hInf : ∀ ε > 0, {x : C(Set.Icc (-a) a, ℝ) |
      IsClosedAbelSolIcc f g x ∧ IsEvenIcc x ∧ ‖x‖ < ε}.Infinite) :
    ∃ x : C(Set.Icc (-a) a, ℝ), IsEvenIcc x ∧ (∀ t : Set.Icc (-a) a, x t ≠ 0) ∧
      ∃ ρ : ℝ, ρ ≠ 0 ∧ ∀ t : Set.Icc (-a) a,
        (∫ s in (-a)..(t : ℝ), Set.IccExtend (by linarith) (f * x) s) +
          (∫ s in (-a)..(t : ℝ), Set.IccExtend (by linarith) g s) = -(x t)⁻¹ + ρ⁻¹ := by
  have hab : -a ≤ a := by linarith
  obtain ⟨x, hxS, hx0'⟩ := ((hInf 1 zero_lt_one).sdiff (Set.finite_singleton 0)).nonempty
  have hx0 : x ≠ 0 := Set.notMem_singleton_iff.mp hx0'
  obtain ⟨_, hx_sol, _⟩ := (isClosedAbelSolIcc_iff f g x).mp hxS.1
  have hx_even : IsEvenIcc x := hxS.2.1
  have hx_ne : ∀ t : Set.Icc (-a) a, x t ≠ 0 :=
    apply_ne_zero_of_isAbelSolIcc_ne_zero hab hx_sol hx0
  let tL : Set.Icc (-a) a := ⟨-a, Set.left_mem_Icc.mpr hab⟩
  let ρ : ℝ := x tL
  have hρ : ρ ≠ 0 := hx_ne tL
  have hIntEq := (isAbelSolIcc_and_init_iff_integral_eq hab f g x ρ).mp ⟨hx_sol, rfl⟩
  refine ⟨x, hx_even, hx_ne, ρ, hρ, fun t ↦ ?_⟩
  obtain ⟨hD_pos, hxt_eq⟩ := hIntEq t
  have hD_ne : abelIntegralDenom hab f g ρ x t ≠ 0 := hD_pos.ne'
  have hxt_ne : x t ≠ 0 := hx_ne t
  let I : ℝ := ∫ s in (-a)..(t : ℝ),
    (Set.IccExtend hab f s * Set.IccExtend hab x s + Set.IccExtend hab g s)
  have hD_val : abelIntegralDenom hab f g ρ x t = 1 - ρ * I :=
    abelIntegralDenom_def hab f g ρ x t
  have hI_eq : I = -(x t)⁻¹ + ρ⁻¹ := by
    rw [hD_val] at hxt_eq hD_ne
    have h1 : x t * (1 - ρ * I) = ρ := (eq_div_iff hD_ne).mp hxt_eq
    have h4 : I = (x t - ρ) / (ρ * x t) :=
      eq_div_of_mul_eq (mul_ne_zero hρ hxt_ne) (by linarith)
    rw [h4]
    field_simp
    ring
  have hcongr : I = ∫ s in (-a)..(t : ℝ),
      (Set.IccExtend hab (f * x) s + Set.IccExtend hab g s) :=
    intervalIntegral.integral_congr fun _ _ ↦ rfl
  rw [hcongr, intervalIntegral.integral_add
    ((f * x).continuous.Icc_extend'.intervalIntegrable (-a) (t : ℝ))
    (g.continuous.Icc_extend'.intervalIntegrable (-a) (t : ℝ))] at hI_eq
  exact hI_eq

/-- When `f ∈ C([-a, a], ℝ)` (`0 < a`) is odd, there exist infinitely many closed even solutions
of `x' = f x^3 + g x^2` in every neighborhood of `0` if and only if `g` is odd on `[-a, a]`. -/
theorem infinite_small_closed_even_abelSolIcc_iff_isOddIcc_right {a : ℝ} (ha : 0 < a)
    {f g : C(Set.Icc (-a) a, ℝ)} (hf : IsOddIcc f) :
    (∀ ε > 0, {x : C(Set.Icc (-a) a, ℝ) |
      IsClosedAbelSolIcc f g x ∧ IsEvenIcc x ∧ ‖x‖ < ε}.Infinite) ↔ IsOddIcc g := by
  have hab : -a ≤ a := by linarith
  constructor
  · intro hInf
    obtain ⟨x, hx_even, _, ρ, _, hsum⟩ := exists_ne_zero_and_integral_sum_eq_of_infinite ha hInf
    refine isOddIcc_of_isEvenIcc_primitive ha hab fun t ↦ ?_
    have hfx_prim := (hf.mul_isEvenIcc hx_even).integral_from_neg_eq_symm hab t
    have hx_symm : x (symmIcc t) = x t := (isEvenIcc_iff x).mp hx_even t
    have h1 := hsum (symmIcc t)
    have h2 := hsum t
    rw [hx_symm, hfx_prim] at h1
    linarith
  · exact infinite_small_closed_even_of_odd ha hf

/-- Wrapper equivalence for `HasInfinitelyManySmallClosedEvenSols` when `f` is odd on `[-a, a]`. -/
theorem hasInfinitelyManySmallClosedEvenSols_iff_isOddIcc_right {a : ℝ} (ha : 0 < a)
    {f g : C(Set.Icc (-a) a, ℝ)} (hf : IsOddIcc f) :
    HasInfinitelyManySmallClosedEvenSols f g ↔ IsOddIcc g :=
  infinite_small_closed_even_abelSolIcc_iff_isOddIcc_right ha hf

/-- When `g ∈ C([-a, a], ℝ)` (`0 < a`) is odd, there exist infinitely many closed even solutions
of `x' = f x^3 + g x^2` in every neighborhood of `0` if and only if `f` is odd on `[-a, a]`. -/
theorem infinite_small_closed_even_abelSolIcc_iff_isOddIcc_left {a : ℝ} (ha : 0 < a)
    {f g : C(Set.Icc (-a) a, ℝ)} (hg : IsOddIcc g) :
    (∀ ε > 0, {x : C(Set.Icc (-a) a, ℝ) |
      IsClosedAbelSolIcc f g x ∧ IsEvenIcc x ∧ ‖x‖ < ε}.Infinite) ↔ IsOddIcc f := by
  have hab : -a ≤ a := by linarith
  constructor
  · intro hInf
    obtain ⟨x, hx_even, hx_ne, ρ, _, hsum⟩ :=
      exists_ne_zero_and_integral_sum_eq_of_infinite ha hInf
    have hfx_odd : IsOddIcc (f * x) := by
      refine isOddIcc_of_isEvenIcc_primitive ha hab fun t ↦ ?_
      have hg_prim := hg.integral_from_neg_eq_symm hab t
      have hx_symm : x (symmIcc t) = x t := (isEvenIcc_iff x).mp hx_even t
      have h1 := hsum (symmIcc t)
      have h2 := hsum t
      rw [hx_symm, hg_prim] at h1
      linarith
    rw [isOddIcc_iff]
    intro t
    have hprod := (isOddIcc_iff (f * x)).mp hfx_odd t
    simp only [ContinuousMap.mul_apply, (isEvenIcc_iff x).mp hx_even t] at hprod
    exact mul_right_cancel₀ (hx_ne t) (by linarith)
  · intro hf
    exact infinite_small_closed_even_of_odd ha hf hg

/-- Wrapper equivalence for `HasInfinitelyManySmallClosedEvenSols` when `g` is odd on `[-a, a]`. -/
theorem hasInfinitelyManySmallClosedEvenSols_iff_isOddIcc_left {a : ℝ} (ha : 0 < a)
    {f g : C(Set.Icc (-a) a, ℝ)} (hg : IsOddIcc g) :
    HasInfinitelyManySmallClosedEvenSols f g ↔ IsOddIcc f :=
  infinite_small_closed_even_abelSolIcc_iff_isOddIcc_left ha hg

/-- When both `f` and `g` are odd continuous functions on `[-a, a]` (`0 < a`), there exists `δ > 0`
such that every Abel solution `x` on `[-a, a]` with initial value `|x(-a)| < δ` is both closed and
even. -/
theorem exists_closed_even_of_isAbelSolIcc_near_zero {a : ℝ} (ha : 0 < a)
    {f g : C(Set.Icc (-a) a, ℝ)} (hf : IsOddIcc f) (hg : IsOddIcc g) :
    ∃ δ > 0, ∀ x : C(Set.Icc (-a) a, ℝ), IsAbelSolIcc f g x →
      |x ⟨-a, Set.left_mem_Icc.mpr (by linarith)⟩| < δ →
      IsClosedAbelSolIcc f g x ∧ IsEvenIcc x := by
  have hab : -a ≤ a := by linarith
  let C : ℝ := 4 * a * (‖f‖ * 1 + ‖g‖ + 1)
  have hC : 0 < C := by positivity
  let δ : ℝ := min (1 / 2) (1 / C)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun x hx hinit ↦ ?_⟩
  let tL : Set.Icc (-a) a := ⟨-a, Set.left_mem_Icc.mpr hab⟩
  let ρ : ℝ := x tL
  have hρM : |ρ| < (1 : ℝ) / 2 := hinit.trans_le (min_le_left _ _)
  have hρC : |ρ| < 1 / C := hinit.trans_le (min_le_right _ _)
  have hρ_mul : 4 * a * (‖f‖ * 1 + ‖g‖) * |ρ| < 1 := by
    have h1 : C * |ρ| < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hC).mp hρC
    exact (mul_le_mul_of_nonneg_right (by simp only [C]; linarith) (abs_nonneg _)).trans_lt h1
  obtain ⟨y, hy_cl, hy_ev, -, hy_init⟩ :=
    exists_closed_even_abelSolIcc_of_odd ha zero_lt_one hf hg hρM hρ_mul
  have hy_sol : IsAbelSolIcc f g y := ((isClosedAbelSolIcc_iff f g y).mp hy_cl).2.1
  have hxy : x = y := eq_of_isAbelSolIcc_of_eq_at hab hx hy_sol hy_init.symm
  subst hxy
  exact ⟨hy_cl, hy_ev⟩

/-! ### Integral Criterion for an Abel Center and the Odd-Coefficient Center Theorem -/

/-- A priori supremum bound `‖x‖ ≤ 2 |ρ|` for any solution `x ∈ C([a, b], ℝ)` of the Abel
differential equation on `[a, b]` (`a ≤ b`) with initial value `x(a) = ρ` satisfying
`2 * |ρ| < 1` and `4 * (b - a) * (‖f‖ + ‖g‖) * |ρ| < 1`. -/
theorem norm_le_two_abs_of_isAbelSolIcc {a b : ℝ} (hab : a ≤ b)
    {f g x : C(Set.Icc a b, ℝ)} (hx : IsAbelSolIcc f g x) {ρ : ℝ}
    (hinit : x ⟨a, Set.left_mem_Icc.mpr hab⟩ = ρ) (hρ1 : 2 * |ρ| < 1)
    (hρ2 : 4 * (b - a) * (‖f‖ + ‖g‖) * |ρ| < 1) :
    ‖x‖ ≤ 2 * |ρ| := by
  have hIntEq := (isAbelSolIcc_and_init_iff_integral_eq hab f g x ρ).mp ⟨hx, hinit⟩
  let X : ℝ → ℝ := Set.IccExtend hab x
  have hX_cont : Continuous X := x.continuous.Icc_extend'
  have hDenom_of_le_one : ∀ t : Set.Icc a b,
      (∀ s ∈ Set.Icc a (t : ℝ), |X s| ≤ 1) →
      1 / 2 < abelIntegralDenom hab f g ρ x t := by
    intro t hle
    have hbnd : ∀ s ∈ Set.uIoc a (t : ℝ),
        ‖Set.IccExtend hab f s * X s + Set.IccExtend hab g s‖ ≤ ‖f‖ + ‖g‖ := by
      intro s hs
      rw [Set.uIoc_of_le t.2.1] at hs
      have hs_sub : s ∈ Set.Icc a (t : ℝ) := ⟨hs.1.le, hs.2⟩
      let p := Set.projIcc a b hab s
      calc ‖f p * X s + g p‖ ≤ ‖f p * X s‖ + ‖g p‖ := norm_add_le _ _
        _ = ‖f p‖ * |X s| + ‖g p‖ := by rw [norm_mul, Real.norm_eq_abs (X s)]
        _ ≤ ‖f‖ * 1 + ‖g‖ := by
            gcongr
            · exact f.norm_coe_le_norm p
            · exact hle s hs_sub
            · exact g.norm_coe_le_norm p
        _ = ‖f‖ + ‖g‖ := by ring
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    have hta : |(t : ℝ) - a| ≤ b - a := by
      rw [abs_of_nonneg (sub_nonneg.mpr t.2.1)]
      exact sub_le_sub_right t.2.2 a
    have hprod : |ρ * ∫ s in a..(t : ℝ),
        (Set.IccExtend hab f s * X s + Set.IccExtend hab g s)| < 1 / 2 := by
      rw [abs_mul, ← Real.norm_eq_abs (∫ _ in _.._, _)]
      calc |ρ| * ‖∫ s in a..(t : ℝ),
            (Set.IccExtend hab f s * X s + Set.IccExtend hab g s)‖
          ≤ |ρ| * ((‖f‖ + ‖g‖) * |(t : ℝ) - a|) := by gcongr
        _ ≤ |ρ| * ((‖f‖ + ‖g‖) * (b - a)) := by gcongr
        _ = (4 * (b - a) * (‖f‖ + ‖g‖) * |ρ|) / 4 := by ring
        _ < 1 / 4 := by linarith
        _ < 1 / 2 := by norm_num
    have hle_abs := le_abs_self (ρ * ∫ s in a..(t : ℝ),
      (Set.IccExtend hab f s * X s + Set.IccExtend hab g s))
    rw [abelIntegralDenom_def]
    linarith
  have hx_le_one : ‖x‖ ≤ 1 := by
    by_contra hnot
    rw [ContinuousMap.norm_le _ zero_le_one] at hnot
    push Not at hnot
    obtain ⟨t₁, ht₁⟩ := hnot
    let S : Set ℝ := {u ∈ Set.Icc a b | 1 ≤ |X u|}
    have ht₁S : (t₁ : ℝ) ∈ S :=
      ⟨t₁.2, by simpa only [X, Set.IccExtend_val, Real.norm_eq_abs] using ht₁.le⟩
    have hS_ne : S.Nonempty := ⟨t₁.1, ht₁S⟩
    have hS_bdd : BddBelow S := ⟨a, fun _ hu ↦ hu.1.1⟩
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_le continuous_const hX_cont.abs)
    let τ : ℝ := sInf S
    have hτS : τ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ha_not_S : a ∉ S := by
      intro haS
      have hXa : X a = ρ := by simpa only [X, Set.IccExtend_left] using hinit
      have : 1 ≤ |ρ| := hXa ▸ haS.2
      linarith
    have haτ : a < τ := lt_of_le_of_ne hτS.1.1 (fun h ↦ ha_not_S (h ▸ hτS))
    have hIco : Set.Ico a τ ⊆ {u : ℝ | |X u| ≤ 1} := by
      intro u hu
      change |X u| ≤ 1
      by_contra! hu_gt
      have huS : u ∈ S := ⟨⟨hu.1, hu.2.le.trans hτS.1.2⟩, hu_gt.le⟩
      exact hu.2.not_ge (csInf_le hS_bdd huS)
    have hIcc_le : ∀ s ∈ Set.Icc a τ, |X s| ≤ 1 := by
      have hcl : Set.Icc a τ ⊆ {u : ℝ | |X u| ≤ 1} := by
        rw [← closure_Ico haτ.ne]
        exact closure_minimal hIco (isClosed_le hX_cont.abs continuous_const)
      exact fun s hs ↦ hcl hs
    let tτ : Set.Icc a b := ⟨τ, hτS.1⟩
    have hDτ : 1 / 2 < abelIntegralDenom hab f g ρ x tτ := hDenom_of_le_one tτ hIcc_le
    have hDτ0 : 0 < abelIntegralDenom hab f g ρ x tτ := by linarith
    have hxτ := (hIntEq tτ).2
    have hXτ_eq : X τ = x tτ := Set.IccExtend_of_mem hab x hτS.1
    have hlt1 : |X τ| < 1 := by
      rw [hXτ_eq, hxτ, abs_div, abs_of_pos hDτ0]
      calc |ρ| / abelIntegralDenom hab f g ρ x tτ ≤ |ρ| / (1 / 2) :=
            div_le_div_of_nonneg_left (abs_nonneg ρ) (by norm_num) hDτ.le
        _ = 2 * |ρ| := by ring
        _ < 1 := hρ1
    linarith [hτS.2]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  have hD : 1 / 2 < abelIntegralDenom hab f g ρ x t := by
    refine hDenom_of_le_one t fun s _ ↦ ?_
    exact (x.norm_coe_le_norm (Set.projIcc a b hab s)).trans hx_le_one
  have hD0 : 0 < abelIntegralDenom hab f g ρ x t := by linarith
  rw [(hIntEq t).2, Real.norm_eq_abs, abs_div, abs_of_pos hD0]
  calc |ρ| / abelIntegralDenom hab f g ρ x t ≤ |ρ| / (1 / 2) :=
        div_le_div_of_nonneg_left (abs_nonneg ρ) (by norm_num) hD.le
    _ = 2 * |ρ| := by ring

/-- If every small positive initial value `0 < ρ < δ` at `t = a` on `[a, b]` (`a < b`) admits a
closed solution `x` of `x' = f x^3 + g x^2` with `x(a) = ρ`, then `∫_a^b g(t) dt = 0`. -/
theorem integral_g_eq_zero_of_forall_pos_closed {a b : ℝ} (hab : a < b)
    {f g : C(Set.Icc a b, ℝ)}
    (hclosed : ∃ δ > 0, ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      ∃ x : C(Set.Icc a b, ℝ),
        IsClosedAbelSolIcc f g x ∧ x ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = ρ) :
    ∫ t in a..b, Set.IccExtend hab.le g t = 0 := by
  obtain ⟨δ, hδ, hsol⟩ := hclosed
  have hba : 0 < b - a := sub_pos.mpr hab
  let C : ℝ := 4 * (b - a) * (‖f‖ + ‖g‖ + 1)
  have hC : 0 < C := by positivity
  let δ₀ : ℝ := min δ (min (1 / 2) (1 / C))
  have hδ₀ : 0 < δ₀ := by positivity
  let Ig : ℝ := ∫ t in a..b, Set.IccExtend hab.le g t
  have hIg_bound : ∀ ρ : ℝ, 0 < ρ → ρ < δ₀ → |Ig| ≤ (‖f‖ * (2 * ρ)) * (b - a) := by
    intro ρ hρ0 hρδ₀
    have hρδ : ρ < δ := hρδ₀.trans_le (min_le_left _ _)
    have hρ_half : ρ < 1 / 2 :=
      hρδ₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hρ_C : ρ < 1 / C :=
      hρδ₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨x, hx_cl, hx_a⟩ := hsol ρ hρ0 hρδ
    obtain ⟨_, hx_sol, hx_ab⟩ := (isClosedAbelSolIcc_iff f g x).mp hx_cl
    have hρ_abs : |ρ| = ρ := abs_of_pos hρ0
    have hρ1 : 2 * |ρ| < 1 := by linarith
    have hρ2 : 4 * (b - a) * (‖f‖ + ‖g‖) * |ρ| < 1 := by
      have h1 : C * |ρ| < 1 := by rw [hρ_abs, mul_comm]; exact (lt_div_iff₀ hC).mp hρ_C
      exact (mul_le_mul_of_nonneg_right (by simp only [C]; linarith) (abs_nonneg _)).trans_lt h1
    have hx_norm : ‖x‖ ≤ 2 * ρ := by
      simpa [hρ_abs] using norm_le_two_abs_of_isAbelSolIcc hab.le hx_sol hx_a hρ1 hρ2
    let tB : Set.Icc a b := ⟨b, Set.right_mem_Icc.mpr hab.le⟩
    obtain ⟨hDb_pos, hxb_eq⟩ :=
      (isAbelSolIcc_and_init_iff_integral_eq hab.le f g x ρ).mp ⟨hx_sol, hx_a⟩ tB
    rw [hx_ab.symm.trans hx_a] at hxb_eq
    have hDb_one : abelIntegralDenom hab.le f g ρ x tB = 1 :=
      mul_left_cancel₀ hρ0.ne' (((eq_div_iff hDb_pos.ne').mp hxb_eq).trans (mul_one ρ).symm)
    rw [abelIntegralDenom_def] at hDb_one
    have hsum_zero : ∫ s in a..b,
        (Set.IccExtend hab.le f s * Set.IccExtend hab.le x s +
          Set.IccExtend hab.le g s) = 0 :=
      (mul_eq_zero.mp (by linarith : ρ * ∫ s in a..b,
        (Set.IccExtend hab.le f s * Set.IccExtend hab.le x s +
          Set.IccExtend hab.le g s) = 0)).resolve_left hρ0.ne'
    have hfx_int : IntervalIntegrable
        (fun s ↦ Set.IccExtend hab.le f s * Set.IccExtend hab.le x s) volume a b :=
      (f.continuous.Icc_extend'.mul x.continuous.Icc_extend').intervalIntegrable a b
    rw [intervalIntegral.integral_add hfx_int
      (g.continuous.Icc_extend'.intervalIntegrable a b)] at hsum_zero
    have hIg_eq : Ig = -∫ s in a..b, Set.IccExtend hab.le f s * Set.IccExtend hab.le x s := by
      dsimp only [Ig]; linarith
    have hbnd : ∀ s ∈ Set.uIoc a b,
        ‖Set.IccExtend hab.le f s * Set.IccExtend hab.le x s‖ ≤ ‖f‖ * (2 * ρ) := by
      intro s _
      let p := Set.projIcc a b hab.le s
      exact (norm_mul (f p) (x p)).trans_le
        (mul_le_mul (f.norm_coe_le_norm p) ((x.norm_coe_le_norm p).trans hx_norm)
          (norm_nonneg _) (norm_nonneg _))
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    rw [Real.norm_eq_abs, abs_of_pos hba] at hI
    rwa [hIg_eq, abs_neg]
  by_contra hne
  have hIg_pos : 0 < |Ig| := abs_pos.mpr hne
  let K : ℝ := 4 * (‖f‖ + 1) * (b - a)
  have hK : 0 < K := by positivity
  let ρ : ℝ := min (δ₀ / 2) (|Ig| / K)
  have hρK : K * ρ ≤ |Ig| := by
    have := mul_le_mul_of_nonneg_left (min_le_right (δ₀ / 2) (|Ig| / K)) hK.le
    rwa [mul_div_cancel₀ _ hK.ne'] at this
  have hle := hIg_bound ρ (by positivity) ((min_le_left _ _).trans_lt (by linarith))
  have hstrict : (‖f‖ * (2 * ρ)) * (b - a) < |Ig| := by
    calc (‖f‖ * (2 * ρ)) * (b - a)
        ≤ ((‖f‖ + 1) * (2 * ρ)) * (b - a) := by
          have : 0 ≤ (2 * ρ) * (b - a) := by positivity
          nlinarith
      _ = (K * ρ) / 2 := by simp only [K]; ring
      _ < |Ig| := by linarith
  linarith

/-- On any nontrivial compact interval `[a, b]` (`a < b`), the origin `x = 0` is a center for the
Abel equation `x' = f x^3 + g x^2` if and only if `∫_a^b g(t) dt = 0` and there exists `ρ₀ > 0`
such that every `|ρ| < ρ₀` admits a solution `x` of the integral equation
`x(t) = ρ / (1 - ρ ∫_a^t (f(s) x(s) + g(s)) ds)` satisfying `∫_a^b f(t) x(t) dt = 0`. -/
theorem hasAbelCenterIcc_iff_exists_integral_eq_zero {a b : ℝ} (hab : a < b)
    (f g : C(Set.Icc a b, ℝ)) :
    HasAbelCenterIcc f g ↔
      ∫ t in a..b, Set.IccExtend hab.le g t = 0 ∧
        ∃ ρ₀ > 0, ∀ ρ : ℝ, |ρ| < ρ₀ →
          ∃ x : C(Set.Icc a b, ℝ),
            (∀ t : Set.Icc a b,
              0 < abelIntegralDenom hab.le f g ρ x t ∧
                x t = ρ / abelIntegralDenom hab.le f g ρ x t) ∧
              ∫ t in a..b, Set.IccExtend hab.le f t * Set.IccExtend hab.le x t = 0 := by
  have hg_int : IntervalIntegrable (Set.IccExtend hab.le g) volume a b :=
    g.continuous.Icc_extend'.intervalIntegrable a b
  constructor
  · intro hcenter
    obtain ⟨_, δ, hδ, hsol⟩ := (hasAbelCenterIcc_iff f g).mp hcenter
    have hg0 : ∫ t in a..b, Set.IccExtend hab.le g t = 0 :=
      integral_g_eq_zero_of_forall_pos_closed hab
        ⟨δ, hδ, fun ρ hρ0 hρδ ↦ (hsol ρ (by rwa [abs_of_pos hρ0])).1⟩
    refine ⟨hg0, δ, hδ, fun ρ hρ ↦ ?_⟩
    obtain ⟨x, hx_cl, hx_a⟩ := (hsol ρ hρ).1
    obtain ⟨_, hx_sol, hx_ab⟩ := (isClosedAbelSolIcc_iff f g x).mp hx_cl
    have hIntEq := (isAbelSolIcc_and_init_iff_integral_eq hab.le f g x ρ).mp ⟨hx_sol, hx_a⟩
    refine ⟨x, hIntEq, ?_⟩
    rcases eq_or_ne ρ 0 with rfl | hρ0
    · have hx0 : ∀ s : ℝ, Set.IccExtend hab.le x s = 0 := by
        intro s
        have hp := (hIntEq (Set.projIcc a b hab.le s)).2
        rw [zero_div] at hp
        exact hp
      simp [hx0]
    · let tB : Set.Icc a b := ⟨b, Set.right_mem_Icc.mpr hab.le⟩
      obtain ⟨hDb_pos, hxb_eq⟩ := hIntEq tB
      rw [hx_ab.symm.trans hx_a] at hxb_eq
      have hDb_one : abelIntegralDenom hab.le f g ρ x tB = 1 :=
        mul_left_cancel₀ hρ0 (((eq_div_iff hDb_pos.ne').mp hxb_eq).trans (mul_one ρ).symm)
      rw [abelIntegralDenom_def] at hDb_one
      have hsum0 : ∫ s in a..b,
          (Set.IccExtend hab.le f s * Set.IccExtend hab.le x s +
            Set.IccExtend hab.le g s) = 0 :=
        (mul_eq_zero.mp (by linarith : ρ * ∫ s in a..b,
          (Set.IccExtend hab.le f s * Set.IccExtend hab.le x s +
            Set.IccExtend hab.le g s) = 0)).resolve_left hρ0
      have hfx_int : IntervalIntegrable
          (fun s ↦ Set.IccExtend hab.le f s * Set.IccExtend hab.le x s) volume a b :=
        (f.continuous.Icc_extend'.mul x.continuous.Icc_extend').intervalIntegrable a b
      rwa [intervalIntegral.integral_add hfx_int hg_int, hg0, add_zero] at hsum0
  · rintro ⟨hg0, ρ₀, hρ₀, hwit⟩
    rw [hasAbelCenterIcc_iff]
    refine ⟨hab, ρ₀, hρ₀, fun ρ hρ ↦ ?_⟩
    obtain ⟨x, hIntEq, hfx0⟩ := hwit ρ hρ
    obtain ⟨hx_sol, hx_a⟩ := (isAbelSolIcc_and_init_iff_integral_eq hab.le f g x ρ).mpr hIntEq
    let tB : Set.Icc a b := ⟨b, Set.right_mem_Icc.mpr hab.le⟩
    have hfx_int : IntervalIntegrable
        (fun s ↦ Set.IccExtend hab.le f s * Set.IccExtend hab.le x s) volume a b :=
      (f.continuous.Icc_extend'.mul x.continuous.Icc_extend').intervalIntegrable a b
    have hDb_one : abelIntegralDenom hab.le f g ρ x tB = 1 := by
      rw [abelIntegralDenom_def, intervalIntegral.integral_add hfx_int hg_int, hfx0, hg0]; ring
    have hx_ab : x ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = x tB := by
      rw [hx_a, (hIntEq tB).2, hDb_one, div_one]
    refine ⟨⟨x, (isClosedAbelSolIcc_iff f g x).mpr ⟨hab.le, hx_sol, hx_ab⟩, hx_a⟩,
      fun y hy hy_a ↦ ?_⟩
    rw [eq_of_isAbelSolIcc_of_eq_at hab.le hy hx_sol (hy_a.trans hx_a.symm)]
    exact hx_ab

/-- Symmetric-interval specialization of the integral center criterion on `[-a, a]` (`0 < a`). -/
theorem hasAbelCenterIcc_symm_iff_exists_integral_eq_zero {a : ℝ} (ha : 0 < a)
    (f g : C(Set.Icc (-a) a, ℝ)) :
    HasAbelCenterIcc f g ↔
      ∫ t in (-a)..a, Set.IccExtend (by linarith : -a ≤ a) g t = 0 ∧
        ∃ ρ₀ > 0, ∀ ρ : ℝ, |ρ| < ρ₀ →
          ∃ x : C(Set.Icc (-a) a, ℝ),
            (∀ t : Set.Icc (-a) a,
              0 < abelIntegralDenom (by linarith) f g ρ x t ∧
                x t = ρ / abelIntegralDenom (by linarith) f g ρ x t) ∧
              ∫ t in (-a)..a,
                Set.IccExtend (by linarith) f t * Set.IccExtend (by linarith) x t = 0 :=
  hasAbelCenterIcc_iff_exists_integral_eq_zero (by linarith : -a < a) f g

/-- Whenever `f` and `g` are odd continuous functions on `[-a, a]` (`0 < a`), the origin `x = 0`
is a center of the Abel differential equation `x' = f x^3 + g x^2` on `[-a, a]`. -/
theorem hasAbelCenterIcc_of_isOddIcc {a : ℝ} (ha : 0 < a)
    {f g : C(Set.Icc (-a) a, ℝ)} (hf : IsOddIcc f) (hg : IsOddIcc g) :
    HasAbelCenterIcc f g := by
  have hab : -a ≤ a := by linarith
  rw [hasAbelCenterIcc_symm_iff_exists_integral_eq_zero ha]
  refine ⟨hg.integral_eq_zero hab, ?_⟩
  let C : ℝ := 4 * a * (‖f‖ * 1 + ‖g‖ + 1)
  have hC : 0 < C := by positivity
  let ρ₀ : ℝ := min (1 / 2) (1 / C)
  have hρ₀ : 0 < ρ₀ := by positivity
  refine ⟨ρ₀, hρ₀, fun ρ hρ ↦ ?_⟩
  have hρM : |ρ| < (1 : ℝ) / 2 := hρ.trans_le (min_le_left _ _)
  have hρC : |ρ| < 1 / C := hρ.trans_le (min_le_right _ _)
  have hρ_mul : 4 * a * (‖f‖ * 1 + ‖g‖) * |ρ| < 1 := by
    have h1 : C * |ρ| < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hC).mp hρC
    exact (mul_le_mul_of_nonneg_right (by simp only [C]; linarith) (abs_nonneg _)).trans_lt h1
  obtain ⟨x, hx_cl, hx_ev, -, hx_init⟩ :=
    exists_closed_even_abelSolIcc_of_odd ha zero_lt_one hf hg hρM hρ_mul
  have hx_sol : IsAbelSolIcc f g x := ((isClosedAbelSolIcc_iff f g x).mp hx_cl).2.1
  exact ⟨x, (isAbelSolIcc_and_init_iff_integral_eq hab f g x ρ).mp ⟨hx_sol, hx_init⟩,
    (hf.mul_isEvenIcc hx_ev).integral_eq_zero hab⟩

/-! ### Alwash–Lloyd Composition Condition, Trigonometric Family, and Counterexamples -/

private theorem integral_comp_mul_deriv_of_mem_Icc {a b : ℝ} {h σ σ' : ℝ → ℝ}
    (hh : Continuous h) (hσ' : ContinuousOn σ' (Set.Icc a b))
    (hσ_deriv : ∀ s ∈ Set.Icc a b, HasDerivWithinAt σ (σ' s) (Set.Icc a b) s)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∫ s in a..t, h (σ s) * σ' s = ∫ v in σ a..σ t, h v := by
  have hσ_cont : ContinuousOn σ (Set.Icc a b) :=
    fun s hs ↦ (hσ_deriv s hs).continuousWithinAt
  let H : ℝ → ℝ := fun u ↦ ∫ v in σ a..u, h v
  have hH_cont : Continuous H :=
    (intervalIntegral.differentiable_integral_of_continuous hh).continuous
  have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
  have hcomp_cont : ContinuousOn (H ∘ σ) (Set.Icc a t) :=
    (hH_cont.comp_continuousOn hσ_cont).mono hsub
  have hint : IntervalIntegrable (fun s ↦ h (σ s) * σ' s) volume a t :=
    (((hh.comp_continuousOn hσ_cont).mul hσ').mono hsub).intervalIntegrable_of_Icc ht.1
  have hderiv : ∀ s ∈ Set.Ioo a t, HasDerivAt (H ∘ σ) (h (σ s) * σ' s) s := by
    intro s hs
    have hs_mem : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hdσ : HasDerivAt σ (σ' s) s :=
      (hσ_deriv s hs_mem).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    have hd := ((hh.integral_hasStrictDerivAt (σ a) (σ s)).hasDerivAt).scomp s hdσ
    simpa only [H, smul_eq_mul, mul_comm (σ' s)] using hd
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcomp_cont hderiv hint
  simpa only [Function.comp_apply, H, intervalIntegral.integral_same, sub_zero] using heq

private theorem exists_twoSided_abel_integral_sol (u₀ : ℝ) {S : ℝ} (hS : 0 < S)
    (fHat gHat : C(ℝ, ℝ)) :
    ∃ ρ₀ > 0, ∀ ρ : ℝ, |ρ| < ρ₀ →
      ∃ Y : C(ℝ, ℝ), ∀ u ∈ Set.Icc (u₀ - S) (u₀ + S),
        0 < 1 - ρ * ∫ v in u₀..u, (fHat v * Y v + gHat v) ∧
          Y u = ρ / (1 - ρ * ∫ v in u₀..u, (fHat v * Y v + gHat v)) := by
  let fPos : C(Set.Icc 0 S, ℝ) :=
    ⟨fun w ↦ fHat (u₀ + (w : ℝ)),
      fHat.continuous.comp (continuous_const.add continuous_subtype_val)⟩
  let gPos : C(Set.Icc 0 S, ℝ) :=
    ⟨fun w ↦ gHat (u₀ + (w : ℝ)),
      gHat.continuous.comp (continuous_const.add continuous_subtype_val)⟩
  let fNeg : C(Set.Icc 0 S, ℝ) :=
    ⟨fun w ↦ -fHat (u₀ - (w : ℝ)),
      (fHat.continuous.comp (continuous_const.sub continuous_subtype_val)).neg⟩
  let gNeg : C(Set.Icc 0 S, ℝ) :=
    ⟨fun w ↦ -gHat (u₀ - (w : ℝ)),
      (gHat.continuous.comp (continuous_const.sub continuous_subtype_val)).neg⟩
  obtain ⟨δ₁, hδ₁, hPos⟩ := exists_isAbelSolIcc_of_small_init hS.le fPos gPos
  obtain ⟨δ₂, hδ₂, hNeg⟩ := exists_isAbelSolIcc_of_small_init hS.le fNeg gNeg
  let ρ₀ : ℝ := min δ₁ δ₂
  have hρ₀ : 0 < ρ₀ := lt_min hδ₁ hδ₂
  refine ⟨ρ₀, hρ₀, fun ρ hρ ↦ ?_⟩
  obtain ⟨yPos, hyPos_sol, hyPos_0⟩ := hPos ρ (hρ.trans_le (min_le_left _ _))
  obtain ⟨yNeg, hyNeg_sol, hyNeg_0⟩ := hNeg ρ (hρ.trans_le (min_le_right _ _))
  have hIntPos :=
    (isAbelSolIcc_and_init_iff_integral_eq hS.le fPos gPos yPos ρ).mp ⟨hyPos_sol, hyPos_0⟩
  have hIntNeg :=
    (isAbelSolIcc_and_init_iff_integral_eq hS.le fNeg gNeg yNeg ρ).mp ⟨hyNeg_sol, hyNeg_0⟩
  let yFun : ℝ → ℝ := fun u ↦
    if u₀ ≤ u then Set.IccExtend hS.le yPos (u - u₀)
    else Set.IccExtend hS.le yNeg (u₀ - u)
  have hyFun_cont : Continuous yFun := by
    refine Continuous.if_le
      (yPos.continuous.Icc_extend'.comp (continuous_id.sub continuous_const))
      (yNeg.continuous.Icc_extend'.comp (continuous_const.sub continuous_id))
      continuous_const continuous_id fun u hu ↦ ?_
    subst hu
    simp only [sub_self, Set.IccExtend_of_mem hS.le _ (Set.left_mem_Icc.mpr hS.le)]
    exact hyPos_0.trans hyNeg_0.symm
  let Y : C(ℝ, ℝ) := ⟨yFun, hyFun_cont⟩
  have hYu₀ : Y u₀ = ρ := by
    change yFun u₀ = ρ
    simp only [yFun, le_refl, ↓reduceIte, sub_self,
      Set.IccExtend_of_mem hS.le _ (Set.left_mem_Icc.mpr hS.le), hyPos_0]
  refine ⟨Y, fun u hu ↦ ?_⟩
  rcases le_or_gt u₀ u with hu₀ | hu₀
  · let w : Set.Icc 0 S := ⟨u - u₀, sub_nonneg.mpr hu₀, by linarith [hu.2]⟩
    have hYu : Y u = yPos w := by
      change yFun u = yPos w
      simp only [yFun, hu₀, ↓reduceIte]
      exact Set.IccExtend_of_mem hS.le yPos w.2
    have hint_eq : (∫ v in u₀..u, (fHat v * Y v + gHat v)) =
        ∫ r in (0 : ℝ)..(w : ℝ),
          (Set.IccExtend hS.le fPos r * Set.IccExtend hS.le yPos r +
            Set.IccExtend hS.le gPos r) := by
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun v ↦ fHat v * Y v + gHat v) (a := (0 : ℝ)) (b := (w : ℝ)) u₀
      have hbd : u₀ + (w : ℝ) = u := by simp [w]
      rw [add_zero, hbd] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le w.2.1] at hr
      have hrS : r ∈ Set.Icc 0 S := ⟨hr.1, hr.2.trans w.2.2⟩
      have hYr : Y (u₀ + r) = yPos ⟨r, hrS⟩ := by
        change yFun (u₀ + r) = yPos ⟨r, hrS⟩
        have hle : u₀ ≤ u₀ + r := le_add_of_nonneg_right hrS.1
        simp only [yFun, hle, ↓reduceIte, add_sub_cancel_left]
        exact Set.IccExtend_of_mem hS.le yPos hrS
      simp only [hYr, Set.IccExtend_of_mem hS.le _ hrS, fPos, gPos, ContinuousMap.coe_mk]
    obtain ⟨hD_pos, hyw⟩ := hIntPos w
    rw [abelIntegralDenom_def] at hD_pos hyw
    rw [hint_eq, hYu]
    exact ⟨hD_pos, hyw⟩
  · let w : Set.Icc 0 S := ⟨u₀ - u, by linarith, by linarith [hu.1]⟩
    have hYu : Y u = yNeg w := by
      change yFun u = yNeg w
      have hnle : ¬ u₀ ≤ u := not_le.mpr hu₀
      simp only [yFun, hnle, ↓reduceIte]
      exact Set.IccExtend_of_mem hS.le yNeg w.2
    have hint_eq : (∫ v in u₀..u, (fHat v * Y v + gHat v)) =
        ∫ r in (0 : ℝ)..(w : ℝ),
          (Set.IccExtend hS.le fNeg r * Set.IccExtend hS.le yNeg r +
            Set.IccExtend hS.le gNeg r) := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun v ↦ fHat v * Y v + gHat v) (a := (0 : ℝ)) (b := (w : ℝ)) u₀
      have hbd : u₀ - (w : ℝ) = u := by simp [w]
      rw [sub_zero, hbd] at hcomp
      rw [intervalIntegral.integral_symm u u₀, ← hcomp, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le w.2.1] at hr
      have hrS : r ∈ Set.Icc 0 S := ⟨hr.1, hr.2.trans w.2.2⟩
      have hYr : Y (u₀ - r) = yNeg ⟨r, hrS⟩ := by
        rcases eq_or_lt_of_le hrS.1 with rfl | hr_pos
        · simpa only [sub_zero, hYu₀] using hyNeg_0.symm
        · change yFun (u₀ - r) = yNeg ⟨r, hrS⟩
          have hnle : ¬ u₀ ≤ u₀ - r := by linarith
          simp only [yFun, hnle, ↓reduceIte, sub_sub_cancel]
          exact Set.IccExtend_of_mem hS.le yNeg hrS
      simp only [hYr, Set.IccExtend_of_mem hS.le _ hrS, fNeg, gNeg, ContinuousMap.coe_mk]
      ring
    obtain ⟨hD_pos, hyw⟩ := hIntNeg w
    rw [abelIntegralDenom_def] at hD_pos hyw
    rw [hint_eq, hYu]
    exact ⟨hD_pos, hyw⟩

/-- If `f, g ∈ C([a, b], ℝ)` (`a < b`) have the form `f(t) = fHat(σ(t)) σ'(t)` and
`g(t) = gHat(σ(t)) σ'(t)` for continuous functions `fHat, gHat : C(ℝ, ℝ)` and a continuously
differentiable closed function `σ` (`σ(a) = σ(b)`), then the Abel differential equation
`x' = f x^3 + g x^2` has a center at `x = 0` on `[a, b]`. -/
theorem hasAbelCenterIcc_of_composition {a b : ℝ} (hab : a < b) (fHat gHat : C(ℝ, ℝ))
    {σ σ' : ℝ → ℝ} (hσ' : ContinuousOn σ' (Set.Icc a b))
    (hσ_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt σ (σ' t) (Set.Icc a b) t)
    (hσ_closed : σ a = σ b) {f g : C(Set.Icc a b, ℝ)}
    (hf : ∀ t : Set.Icc a b, f t = fHat (σ t) * σ' t)
    (hg : ∀ t : Set.Icc a b, g t = gHat (σ t) * σ' t) :
    HasAbelCenterIcc f g := by
  have hσ_cont : ContinuousOn σ (Set.Icc a b) :=
    fun t ht ↦ (hσ_deriv t ht).continuousWithinAt
  obtain ⟨S, hS, hS_bnd⟩ :=
    (isCompact_Icc.image_of_continuousOn
      (hσ_cont.sub continuousOn_const)).isBounded.exists_pos_norm_le
  have hσ_mem : ∀ t ∈ Set.Icc a b, σ t ∈ Set.Icc (σ a - S) (σ a + S) := by
    intro t ht
    obtain ⟨hl, hr⟩ := abs_le.mp
      (by simpa only [Real.norm_eq_abs] using hS_bnd (σ t - σ a) ⟨t, ht, rfl⟩)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨ρ₀, hρ₀, hY⟩ := exists_twoSided_abel_integral_sol (σ a) hS fHat gHat
  rw [hasAbelCenterIcc_iff_exists_integral_eq_zero hab]
  refine ⟨?_, ρ₀, hρ₀, fun ρ hρ ↦ ?_⟩
  · have hg_congr : (∫ t in a..b, Set.IccExtend hab.le g t) =
        ∫ t in a..b, gHat (σ t) * σ' t := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hab.le] at hs
      rw [Set.IccExtend_of_mem hab.le g hs, hg ⟨s, hs⟩]
    rw [hg_congr,
      integral_comp_mul_deriv_of_mem_Icc gHat.continuous hσ' hσ_deriv
        (Set.right_mem_Icc.mpr hab.le),
      ← hσ_closed, intervalIntegral.integral_same]
  · obtain ⟨Y, hY_sol⟩ := hY ρ hρ
    let x : C(Set.Icc a b, ℝ) :=
      ⟨fun t ↦ Y (σ t), (Y.continuous.comp_continuousOn hσ_cont).domRestrict⟩
    have hx_val : ∀ t : Set.Icc a b, x t = Y (σ t) := fun _ ↦ rfl
    refine ⟨x, fun t ↦ ?_, ?_⟩
    · have hint_congr : (∫ s in a..(t : ℝ),
          (Set.IccExtend hab.le f s * Set.IccExtend hab.le x s +
            Set.IccExtend hab.le g s)) =
          ∫ s in a..(t : ℝ), (fHat (σ s) * Y (σ s) + gHat (σ s)) * σ' s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le t.2.1] at hs
        have hs_ab : s ∈ Set.Icc a b := ⟨hs.1, hs.2.trans t.2.2⟩
        simp only [Set.IccExtend_of_mem hab.le _ hs_ab, hf ⟨s, hs_ab⟩, hg ⟨s, hs_ab⟩, hx_val]
        ring
      have hsub := integral_comp_mul_deriv_of_mem_Icc
        (h := fun v ↦ fHat v * Y v + gHat v) (by fun_prop) hσ' hσ_deriv t.2
      obtain ⟨hD_pos, hY_eq⟩ := hY_sol (σ t) (hσ_mem t t.2)
      rw [abelIntegralDenom_def, hint_congr, hsub]
      exact ⟨hD_pos, hY_eq⟩
    · have hfx_congr : (∫ s in a..b,
          Set.IccExtend hab.le f s * Set.IccExtend hab.le x s) =
          ∫ s in a..b, (fHat (σ s) * Y (σ s)) * σ' s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hab.le] at hs
        simp only [Set.IccExtend_of_mem hab.le _ hs, hf ⟨s, hs⟩, hx_val]
        ring
      rw [hfx_congr,
        integral_comp_mul_deriv_of_mem_Icc (h := fun v ↦ fHat v * Y v) (by fun_prop) hσ'
          hσ_deriv (Set.right_mem_Icc.mpr hab.le),
        ← hσ_closed, intervalIntegral.integral_same]

/-- Variant of `hasAbelCenterIcc_of_composition` with `fHat, gHat ∈ C([c, d], ℝ)` defined on a
compact interval `[c, d]` (`c ≤ d`) containing the image `σ '' [a, b]`. -/
theorem hasAbelCenterIcc_of_composition_icc {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d)
    (fHat gHat : C(Set.Icc c d, ℝ)) {σ σ' : ℝ → ℝ} (hσ' : ContinuousOn σ' (Set.Icc a b))
    (hσ_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt σ (σ' t) (Set.Icc a b) t)
    (hσ_mem : ∀ t : Set.Icc a b, σ t ∈ Set.Icc c d) (hσ_closed : σ a = σ b)
    {f g : C(Set.Icc a b, ℝ)}
    (hf : ∀ t : Set.Icc a b, f t = fHat ⟨σ t, hσ_mem t⟩ * σ' t)
    (hg : ∀ t : Set.Icc a b, g t = gHat ⟨σ t, hσ_mem t⟩ * σ' t) :
    HasAbelCenterIcc f g := by
  let fExt : C(ℝ, ℝ) := ⟨Set.IccExtend hcd fHat, fHat.continuous.Icc_extend'⟩
  let gExt : C(ℝ, ℝ) := ⟨Set.IccExtend hcd gHat, gHat.continuous.Icc_extend'⟩
  refine hasAbelCenterIcc_of_composition hab fExt gExt hσ' hσ_deriv hσ_closed
    (fun t ↦ ?_) (fun t ↦ ?_)
  · simp only [fExt, ContinuousMap.coe_mk, Set.IccExtend_of_mem hcd fHat (hσ_mem t), hf t]
  · simp only [gExt, ContinuousMap.coe_mk, Set.IccExtend_of_mem hcd gHat (hσ_mem t), hg t]

/-- First-order trigonometric polynomial `t ↦ c₀ + c₁ cos(2π t) + c₂ sin(2π t)` bundled as an
element of `C([a, b], ℝ)`. -/
noncomputable def trigAbelCoeff (c₀ c₁ c₂ : ℝ) {a b : ℝ} : C(Set.Icc a b, ℝ) :=
  ⟨fun t ↦ c₀ + c₁ * Real.cos (2 * Real.pi * (t : ℝ)) + c₂ * Real.sin (2 * Real.pi * (t : ℝ)),
    by fun_prop⟩

theorem trigAbelCoeff_def (c₀ c₁ c₂ : ℝ) {a b : ℝ} :
    trigAbelCoeff c₀ c₁ c₂ (a := a) (b := b) =
      ⟨fun t ↦ c₀ + c₁ * Real.cos (2 * Real.pi * (t : ℝ)) +
          c₂ * Real.sin (2 * Real.pi * (t : ℝ)),
        by fun_prop⟩ := by
  rfl

@[simp, grind =]
theorem trigAbelCoeff_apply (c₀ c₁ c₂ : ℝ) {a b : ℝ} (t : Set.Icc a b) :
    trigAbelCoeff c₀ c₁ c₂ t =
      c₀ + c₁ * Real.cos (2 * Real.pi * (t : ℝ)) + c₂ * Real.sin (2 * Real.pi * (t : ℝ)) := by
  rfl

private theorem hasAbelCenterIcc_trig_of_scale {a b : ℝ} (hab : a < b)
    (hper : ∃ k : ℤ, b - a = k) (p₁ p₂ α β : ℝ) :
    HasAbelCenterIcc
      (trigAbelCoeff 0 (α * p₁) (α * p₂) (a := a) (b := b))
      (trigAbelCoeff 0 (β * p₁) (β * p₂) (a := a) (b := b)) := by
  obtain ⟨k, hk⟩ := hper
  let σ : ℝ → ℝ := fun t ↦
    (p₁ / (2 * Real.pi)) * Real.sin (2 * Real.pi * t) -
      (p₂ / (2 * Real.pi)) * Real.cos (2 * Real.pi * t)
  let σ' : ℝ → ℝ := fun t ↦
    p₁ * Real.cos (2 * Real.pi * t) + p₂ * Real.sin (2 * Real.pi * t)
  have h2pi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hσ_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt σ (σ' t) (Set.Icc a b) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hsin : HasDerivAt (fun s ↦ Real.sin (2 * Real.pi * s))
        (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hlin
    have hcos : HasDerivAt (fun s ↦ Real.cos (2 * Real.pi * s))
        (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hlin
    have hd := (hsin.const_mul (p₁ / (2 * Real.pi))).fun_sub
      (hcos.const_mul (p₂ / (2 * Real.pi)))
    have hval :
        (p₁ / (2 * Real.pi)) * (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) -
          (p₂ / (2 * Real.pi)) * (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) = σ' t := by
      dsimp only [σ']; field_simp; ring
    rw [hval] at hd
    exact hd.hasDerivWithinAt
  have hσ' : ContinuousOn σ' (Set.Icc a b) :=
    (by fun_prop : Continuous σ').continuousOn
  have hσ_closed : σ a = σ b := by
    have hb_eq : 2 * Real.pi * b = 2 * Real.pi * a + k * (2 * Real.pi) := by
      rw [eq_add_of_sub_eq' hk]; ring
    simp only [σ, hb_eq, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  let fHat : C(ℝ, ℝ) := ⟨fun _ ↦ α, continuous_const⟩
  let gHat : C(ℝ, ℝ) := ⟨fun _ ↦ β, continuous_const⟩
  refine hasAbelCenterIcc_of_composition hab fHat gHat hσ' hσ_deriv hσ_closed
    (fun t ↦ ?_) (fun t ↦ ?_)
  · simp only [trigAbelCoeff_apply, fHat, ContinuousMap.coe_mk, σ']; ring
  · simp only [trigAbelCoeff_apply, gHat, ContinuousMap.coe_mk, σ']; ring

/-- On any compact interval `[a, b]` (`a < b`) of integer length `b - a ∈ ℤ`, the trigonometric
Abel equation with `a₀ = 0`, `b₀ = 0`, and `a₂ * b₁ - a₁ * b₂ = 0` has a center at `x = 0`. -/
theorem hasAbelCenterIcc_trig_abel_of_det_eq_zero {a b : ℝ} (hab : a < b)
    (hper : ∃ k : ℤ, b - a = k) {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (ha₀ : a₀ = 0) (hb₀ : b₀ = 0) (hdet : a₂ * b₁ - a₁ * b₂ = 0) :
    HasAbelCenterIcc
      (trigAbelCoeff a₀ a₁ a₂ (a := a) (b := b))
      (trigAbelCoeff b₀ b₁ b₂ (a := a) (b := b)) := by
  subst ha₀; subst hb₀
  rcases eq_or_ne a₁ 0 with rfl | ha₁
  · rcases eq_or_ne a₂ 0 with rfl | ha₂
    · simpa using hasAbelCenterIcc_trig_of_scale hab hper b₁ b₂ 0 1
    · have hb₁ : b₁ = 0 := (mul_eq_zero.mp (by linarith : a₂ * b₁ = 0)).resolve_left ha₂
      subst hb₁
      have hc := hasAbelCenterIcc_trig_of_scale hab hper 0 a₂ 1 (b₂ / a₂)
      simpa [div_mul_cancel₀ b₂ ha₂] using hc
  · have hc := hasAbelCenterIcc_trig_of_scale hab hper a₁ a₂ 1 (b₁ / a₁)
    have hmul₁ : (b₁ / a₁) * a₁ = b₁ := div_mul_cancel₀ b₁ ha₁
    have hmul₂ : (b₁ / a₁) * a₂ = b₂ := by
      rw [div_mul_eq_mul_div, div_eq_iff ha₁]
      linarith
    simpa [hmul₁, hmul₂] using hc

/-- Specialization of the trigonometric Abel center theorem to the symmetric interval
`[-1, 1]`. -/
theorem hasAbelCenterIcc_trig_abel_symm_unit {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (ha₀ : a₀ = 0) (hb₀ : b₀ = 0) (hdet : a₂ * b₁ - a₁ * b₂ = 0) :
    HasAbelCenterIcc
      (trigAbelCoeff a₀ a₁ a₂ (a := -1) (b := 1))
      (trigAbelCoeff b₀ b₁ b₂ (a := -1) (b := 1)) :=
  hasAbelCenterIcc_trig_abel_of_det_eq_zero (by norm_num) ⟨2, by norm_num⟩ ha₀ hb₀ hdet

/-- Specialization of the trigonometric Abel center theorem to the unit interval `[0, 1]`. -/
theorem hasAbelCenterIcc_trig_abel_unit {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (ha₀ : a₀ = 0) (hb₀ : b₀ = 0) (hdet : a₂ * b₁ - a₁ * b₂ = 0) :
    HasAbelCenterIcc
      (trigAbelCoeff a₀ a₁ a₂ (a := 0) (b := 1))
      (trigAbelCoeff b₀ b₁ b₂ (a := 0) (b := 1)) :=
  hasAbelCenterIcc_trig_abel_of_det_eq_zero (by norm_num) ⟨1, by norm_num⟩ ha₀ hb₀ hdet

/-- The even cosine coefficient `t ↦ cos(2π t)` on `[-1, 1]`. -/
noncomputable def cosTwoPiIcc : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ Real.cos (2 * Real.pi * (t : ℝ)), by fun_prop⟩

theorem cosTwoPiIcc_def :
    cosTwoPiIcc =
      (⟨fun t ↦ Real.cos (2 * Real.pi * (t : ℝ)), by fun_prop⟩ :
        C(Set.Icc (-1 : ℝ) 1, ℝ)) := by
  rfl

@[simp, grind =]
theorem cosTwoPiIcc_apply (t : Set.Icc (-1 : ℝ) 1) :
    cosTwoPiIcc t = Real.cos (2 * Real.pi * (t : ℝ)) := by
  rfl

/-- For `f(t) = g(t) = cos(2π t)` on `[-1, 1]`, the Abel equation `x' = cos(2π t) x^3 +
cos(2π t) x^2` has a center at `x = 0` while both coefficients are even and non-odd, showing that
oddness of `f` and `g` is not necessary for an Abel center on `[-1, 1]`. -/
theorem example1_9_converse_counterexample :
    HasAbelCenterIcc cosTwoPiIcc cosTwoPiIcc ∧
      IsEvenIcc cosTwoPiIcc ∧ IsEvenIcc cosTwoPiIcc ∧
      ¬ IsOddIcc cosTwoPiIcc ∧ ¬ IsOddIcc cosTwoPiIcc := by
  have htrig : cosTwoPiIcc = trigAbelCoeff 0 1 0 (a := -1) (b := 1) := by
    ext t
    simp
  have hcenter : HasAbelCenterIcc cosTwoPiIcc cosTwoPiIcc := by
    rw [htrig]
    exact hasAbelCenterIcc_trig_abel_symm_unit rfl rfl (by norm_num)
  have heven : IsEvenIcc cosTwoPiIcc := by
    rw [isEvenIcc_iff]
    intro t
    simp only [cosTwoPiIcc_apply, coe_symmIcc, mul_neg, Real.cos_neg]
  have hnot_odd : ¬ IsOddIcc cosTwoPiIcc := by
    intro hodd
    have h0 := hodd.apply_zero (by norm_num)
    simp only [cosTwoPiIcc_apply, mul_zero, Real.cos_zero] at h0
    norm_num at h0
  exact ⟨hcenter, heven, heven, hnot_odd, hnot_odd⟩

/-- Existential witness that the converse of the odd-coefficient Abel center criterion fails on
`[-1, 1]`. -/
theorem exists_even_not_odd_hasAbelCenterIcc :
    ∃ f g : C(Set.Icc (-1 : ℝ) 1, ℝ),
      (∀ t : Set.Icc (-1 : ℝ) 1, f t = Real.cos (2 * Real.pi * (t : ℝ))) ∧
      (∀ t : Set.Icc (-1 : ℝ) 1, g t = Real.cos (2 * Real.pi * (t : ℝ))) ∧
      HasAbelCenterIcc f g ∧ IsEvenIcc f ∧ IsEvenIcc g ∧ ¬ IsOddIcc f ∧ ¬ IsOddIcc g :=
  ⟨cosTwoPiIcc, cosTwoPiIcc, fun _ ↦ rfl, fun _ ↦ rfl, example1_9_converse_counterexample⟩

/-- Whenever `∫_a^b g(t) dt ≠ 0` on `[a, b]` (`a < b`), the Abel equation `x' = f x^3 + g x^2`
does not have a center at `x = 0`. -/
theorem not_hasAbelCenterIcc_of_integral_ne_zero {a b : ℝ} (hab : a < b)
    (f : C(Set.Icc a b, ℝ)) {g : C(Set.Icc a b, ℝ)}
    (hg : ∫ t in a..b, Set.IccExtend hab.le g t ≠ 0) :
    ¬ HasAbelCenterIcc f g := by
  intro hcenter
  exact hg ((hasAbelCenterIcc_iff_exists_integral_eq_zero hab f g).mp hcenter).1

/-- Negative benchmark: for `f = 0` and `g = 1` on `[-1, 1]`, the Abel equation `x' = x^2` does
not have a center at `x = 0`. -/
theorem not_hasAbelCenterIcc_zero_one :
    ¬ HasAbelCenterIcc (0 : C(Set.Icc (-1 : ℝ) 1, ℝ)) (1 : C(Set.Icc (-1 : ℝ) 1, ℝ)) := by
  refine not_hasAbelCenterIcc_of_integral_ne_zero (by norm_num : (-1 : ℝ) < 1) 0 ?_
  have hint : (∫ t in (-1 : ℝ)..1,
      Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) (1 : C(Set.Icc (-1 : ℝ) 1, ℝ)) t) =
      ∫ _ in (-1 : ℝ)..1, (1 : ℝ) :=
    intervalIntegral.integral_congr fun _ _ ↦ rfl
  rw [hint, intervalIntegral.integral_const]
  norm_num

end Papers.arxiv_1707_02664
