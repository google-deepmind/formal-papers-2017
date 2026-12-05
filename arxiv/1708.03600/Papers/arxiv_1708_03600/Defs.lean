module

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Analysis.UnivalentFunctions.CaratheodoryCoeff
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Foundations for Symmetric Toeplitz Determinants of $q$-Bounded Turning Functions

This module formalizes Sections 1 and 2 and the foundational coefficient identities of Section 3 of
Nanjundan Magesh, Şahsene Altınkaya, and Sibel Yalçın, *"Construction of Toeplitz Matrices whose
elements are the coefficients of univalent functions associated with $q$-derivative operator"*
(`arXiv:1708.03600v1`):

1. **Taylor–Maclaurin coefficients at the origin**: `Papers.arxiv_1708_03600.taylorCoeff`, low-order
   evaluations, convergent power-series expansions on `Metric.ball (0 : ℂ) 1` for holomorphic and
   normalized analytic functions, and coefficient uniqueness from power-series convergence on the
   open unit disc.
2. **Jackson $q$-derivatives on normalized analytic functions**: small-$n$ evaluations of
   `QAnalogue.qInt`, the classical limit $\lim_{q \to 1^-} (D_q f)(z) = f'(z)$, an everywhere-smooth
   `dslope` representation of $D_q f$, holomorphy of $D_q f$ on `Metric.ball (0 : ℂ) 1`, and the
   termwise $q$-differentiated Taylor expansion of $D_q f$.
3. **Symmetric Toeplitz matrices and determinants**:
   `Papers.arxiv_1708_03600.symmetricToeplitzMatrix` and
   `Papers.arxiv_1708_03600.symmetricToeplitzDet`, matrix symmetry, and closed-form evaluations
   for $T_2(2)$, $T_2(3)$, $T_3(1)$, and $T_3(2)$.
4. **Carathéodory preliminaries, the class $R(q)$, and its universal extremal**: strict-positivity
   characterization of `Complex.IsNormalizedCaratheodory`, Carathéodory and Livingston–Pommerenke
   inequalities in terms of `Papers.arxiv_1708_03600.taylorCoeff`, the $q$-bounded turning class
   `Papers.arxiv_1708_03600.IsQBoundedTurning`, the inclusion $RT \subseteq R(q)$ and classical
   $q \to 1^-$ limit identities, coefficient formulas $a_{n+1} = p_n / [n+1]_q$ and individual
   bounds $|a_n| \le 2 / [n]_q$, and the universal extremal function
   `Papers.arxiv_1708_03600.qBoundedTurningExtremal` in $R(q)$ satisfying
   $(D_q f_q)(z) = (1 + i z) / (1 - i z)$ on `Metric.ball (0 : ℂ) 1`.

## Main declarations

- `Papers.arxiv_1708_03600.taylorCoeff`, `Papers.arxiv_1708_03600.hasSum_taylorCoeff_on_ball`,
  `Papers.arxiv_1708_03600.hasSum_taylorCoeff_of_isNormalizedAnalytic`,
  `Papers.arxiv_1708_03600.hasSum_taylorCoeff_shift_two_of_isNormalizedAnalytic`,
  `Papers.arxiv_1708_03600.taylorCoeff_eq_of_hasSum_on_ball`.
- `Papers.arxiv_1708_03600.qInt_two`, `Papers.arxiv_1708_03600.qInt_three`,
  `Papers.arxiv_1708_03600.qInt_four`, `Papers.arxiv_1708_03600.tendsto_qDeriv_nhdsLT_one`,
  `Papers.arxiv_1708_03600.qDeriv_eq_inv_one_sub_mul_dslope_sub`,
  `Papers.arxiv_1708_03600.differentiableOn_qDeriv_of_isNormalizedAnalytic`,
  `Papers.arxiv_1708_03600.hasSum_qDeriv_of_isNormalizedAnalytic`,
  `Papers.arxiv_1708_03600.taylorCoeff_qDeriv_of_isNormalizedAnalytic`.
- `Papers.arxiv_1708_03600.symmetricToeplitzMatrix`,
  `Papers.arxiv_1708_03600.symmetricToeplitzDet`,
  `Papers.arxiv_1708_03600.isSymm_symmetricToeplitzMatrix`,
  `Papers.arxiv_1708_03600.symmetricToeplitzDet_two_two`,
  `Papers.arxiv_1708_03600.symmetricToeplitzDet_two_three`,
  `Papers.arxiv_1708_03600.symmetricToeplitzDet_three_one_of_isNormalizedAnalytic`,
  `Papers.arxiv_1708_03600.symmetricToeplitzDet_three_two`.
- `Papers.arxiv_1708_03600.isNormalizedCaratheodory_iff_re_pos`,
  `Papers.arxiv_1708_03600.norm_taylorCoeff_le_two_of_isNormalizedCaratheodory`,
  `Papers.arxiv_1708_03600.norm_taylorCoeff_two_sub_half_sq_le_of_isNormalizedCaratheodory`,
  `Papers.arxiv_1708_03600.IsQBoundedTurning`,
  `Papers.arxiv_1708_03600.isQBoundedTurning_iff_isNormalizedCaratheodory_qDeriv`,
  `Papers.arxiv_1708_03600.isQBoundedTurning_of_isNoshiroWarschawski`,
  `Papers.arxiv_1708_03600.setOf_tendsto_qDeriv_re_pos_eq_noshiroWarschawski`,
  `Papers.arxiv_1708_03600.biInter_isQBoundedTurning_eq_noshiroWarschawski`,
  `Papers.arxiv_1708_03600.IsQBoundedTurning.taylorCoeff_succ_eq`,
  `Papers.arxiv_1708_03600.IsQBoundedTurning.norm_taylorCoeff_le`.
- `Papers.arxiv_1708_03600.qBoundedTurningExtremalCoeff`,
  `Papers.arxiv_1708_03600.qBoundedTurningExtremal`,
  `Papers.arxiv_1708_03600.qDeriv_qBoundedTurningExtremal_eqOn`,
  `Papers.arxiv_1708_03600.isQBoundedTurning_qBoundedTurningExtremal`.

## Source correspondence

In `main.tex` (`arXiv:1708.03600v1`):
- Section 1, Eq. `(1.1)` (lines 57–67): `Papers.arxiv_1708_03600.taylorCoeff`,
  `Papers.arxiv_1708_03600.taylorCoeff_def`, `Papers.arxiv_1708_03600.taylorCoeff_zero`,
  `Papers.arxiv_1708_03600.taylorCoeff_one`, `Papers.arxiv_1708_03600.taylorCoeff_two`,
  `Papers.arxiv_1708_03600.taylorCoeff_three`, `Papers.arxiv_1708_03600.taylorCoeff_four`,
  `Papers.arxiv_1708_03600.taylorCoeff_zero_of_isNormalizedAnalytic`,
  `Papers.arxiv_1708_03600.taylorCoeff_one_of_isNormalizedAnalytic`,
  `Papers.arxiv_1708_03600.hasSum_taylorCoeff_on_ball`,
  `Papers.arxiv_1708_03600.hasSum_taylorCoeff_of_isNormalizedAnalytic`,
  `Papers.arxiv_1708_03600.hasSum_taylorCoeff_shift_two_of_isNormalizedAnalytic`,
  `Papers.arxiv_1708_03600.taylorCoeff_eq_of_hasSum_on_ball`.
- Section 1, Definitions 1.1–1.2, classical limit, and Eq. `(1.2)` (lines 102–135):
  `Papers.arxiv_1708_03600.qInt_two`, `Papers.arxiv_1708_03600.qInt_three`,
  `Papers.arxiv_1708_03600.qInt_four`, `Papers.arxiv_1708_03600.tendsto_qDeriv_nhdsLT_one`,
  `Papers.arxiv_1708_03600.qDeriv_eq_inv_one_sub_mul_dslope_sub`,
  `Papers.arxiv_1708_03600.differentiableOn_qDeriv_of_isNormalizedAnalytic`,
  `Papers.arxiv_1708_03600.hasSum_qDeriv_of_isNormalizedAnalytic`,
  `Papers.arxiv_1708_03600.taylorCoeff_qDeriv_of_isNormalizedAnalytic`.
- Section 1, symmetric Toeplitz determinants (lines 144–186):
  `Papers.arxiv_1708_03600.symmetricToeplitzMatrix`,
  `Papers.arxiv_1708_03600.symmetricToeplitzMatrix_def`,
  `Papers.arxiv_1708_03600.symmetricToeplitzMatrix_apply`,
  `Papers.arxiv_1708_03600.symmetricToeplitzDet`,
  `Papers.arxiv_1708_03600.symmetricToeplitzDet_def`,
  `Papers.arxiv_1708_03600.isSymm_symmetricToeplitzMatrix`,
  `Papers.arxiv_1708_03600.symmetricToeplitzDet_two_two`,
  `Papers.arxiv_1708_03600.norm_symmetricToeplitzDet_two_two`,
  `Papers.arxiv_1708_03600.symmetricToeplitzDet_two_three`,
  `Papers.arxiv_1708_03600.norm_symmetricToeplitzDet_two_three`,
  `Papers.arxiv_1708_03600.symmetricToeplitzDet_three_one_of_isNormalizedAnalytic`,
  `Papers.arxiv_1708_03600.symmetricToeplitzDet_three_two`.
- Section 2, Carathéodory class $P$ and Lemma 2.1 (lines 192–218):
  `Papers.arxiv_1708_03600.isNormalizedCaratheodory_iff_re_pos`,
  `Papers.arxiv_1708_03600.norm_taylorCoeff_le_two_of_isNormalizedCaratheodory`,
  `Papers.arxiv_1708_03600.norm_taylorCoeff_two_sub_half_sq_le_of_isNormalizedCaratheodory`.
- Section 2, Definition 2.3 and $q \to 1^-$ limit (lines 233–245), together with Section 3,
  Eqs. `(3.1)`–`(3.4)` (lines 262–276) and extremal construction:
  `Papers.arxiv_1708_03600.IsQBoundedTurning`,
  `Papers.arxiv_1708_03600.isQBoundedTurning_iff`,
  `Papers.arxiv_1708_03600.IsQBoundedTurning.isNormalizedAnalytic`,
  `Papers.arxiv_1708_03600.IsQBoundedTurning.re_qDeriv_pos`,
  `Papers.arxiv_1708_03600.isQBoundedTurning_iff_isNormalizedCaratheodory_qDeriv`,
  `Papers.arxiv_1708_03600.IsQBoundedTurning.isNormalizedCaratheodory_qDeriv`,
  `Papers.arxiv_1708_03600.isQBoundedTurning_of_isNoshiroWarschawski`,
  `Papers.arxiv_1708_03600.isQBoundedTurning_id`,
  `Papers.arxiv_1708_03600.not_isQBoundedTurning_zero`,
  `Papers.arxiv_1708_03600.setOf_tendsto_qDeriv_re_pos_eq_noshiroWarschawski`,
  `Papers.arxiv_1708_03600.biInter_isQBoundedTurning_eq_noshiroWarschawski`,
  `Papers.arxiv_1708_03600.IsQBoundedTurning.taylorCoeff_succ_eq`,
  `Papers.arxiv_1708_03600.IsQBoundedTurning.taylorCoeff_two_eq`,
  `Papers.arxiv_1708_03600.IsQBoundedTurning.taylorCoeff_three_eq`,
  `Papers.arxiv_1708_03600.IsQBoundedTurning.taylorCoeff_four_eq`,
  `Papers.arxiv_1708_03600.IsQBoundedTurning.taylorCoeff_two_eq_div`,
  `Papers.arxiv_1708_03600.IsQBoundedTurning.taylorCoeff_three_eq_div`,
  `Papers.arxiv_1708_03600.IsQBoundedTurning.taylorCoeff_four_eq_div`,
  `Papers.arxiv_1708_03600.IsQBoundedTurning.norm_taylorCoeff_le`,
  `Papers.arxiv_1708_03600.qBoundedTurningExtremalCoeff`,
  `Papers.arxiv_1708_03600.qBoundedTurningExtremal`,
  `Papers.arxiv_1708_03600.taylorCoeff_qBoundedTurningExtremal_zero`,
  `Papers.arxiv_1708_03600.taylorCoeff_qBoundedTurningExtremal_one`,
  `Papers.arxiv_1708_03600.taylorCoeff_qBoundedTurningExtremal_of_two_le`,
  `Papers.arxiv_1708_03600.qDeriv_qBoundedTurningExtremal_eqOn`,
  `Papers.arxiv_1708_03600.isQBoundedTurning_qBoundedTurningExtremal`.

## Formalization notes

- In Section 1 (lines 159–163 of `main.tex`), the displayed $2 \times 2$ matrix example for
  $T_2(2)$ prints off-diagonal entries $a_2$ instead of $a_3$. Both the general definition of
  $T_q(n)$ (lines 147–154) and the Section 3 calculation $|T_2(2)| = |a_3^2 - a_2^2|$ (line 279)
  use $a_3$ on the off-diagonal; `Papers.arxiv_1708_03600.symmetricToeplitzDet_two_two` and
  `Papers.arxiv_1708_03600.norm_symmetricToeplitzDet_two_two` follow the general definition.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_1708_03600

open Complex

/-! ### Taylor–Maclaurin coefficients at the origin and power-series expansion -/

section TaylorCoeff

/-- The `n`-th Taylor–Maclaurin coefficient `f^{(n)}(0) / n!` of `f : ℂ → ℂ` at the origin. -/
noncomputable def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 / (n.factorial : ℂ)

/-- Definitional formula for `Papers.arxiv_1708_03600.taylorCoeff`. -/
theorem taylorCoeff_def (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeff f n = iteratedDeriv n f 0 / (n.factorial : ℂ) := by
  rfl

@[simp, grind =]
theorem taylorCoeff_zero (f : ℂ → ℂ) : taylorCoeff f 0 = f 0 := by
  simp [taylorCoeff_def]

@[simp, grind =]
theorem taylorCoeff_one (f : ℂ → ℂ) : taylorCoeff f 1 = deriv f 0 := by
  simp [taylorCoeff_def]

/-- Second Taylor–Maclaurin coefficient formula `taylorCoeff f 2 = iteratedDeriv 2 f 0 / 2`. -/
theorem taylorCoeff_two (f : ℂ → ℂ) : taylorCoeff f 2 = iteratedDeriv 2 f 0 / 2 := by
  rw [taylorCoeff_def]
  norm_num [Nat.factorial]

/-- Third Taylor–Maclaurin coefficient formula `taylorCoeff f 3 = iteratedDeriv 3 f 0 / 6`. -/
theorem taylorCoeff_three (f : ℂ → ℂ) : taylorCoeff f 3 = iteratedDeriv 3 f 0 / 6 := by
  rw [taylorCoeff_def]
  norm_num [Nat.factorial]

/-- Fourth Taylor–Maclaurin coefficient formula `taylorCoeff f 4 = iteratedDeriv 4 f 0 / 24`. -/
theorem taylorCoeff_four (f : ℂ → ℂ) : taylorCoeff f 4 = iteratedDeriv 4 f 0 / 24 := by
  rw [taylorCoeff_def]
  norm_num [Nat.factorial]

/-- Every function in `Complex.IsNormalizedAnalytic` has zeroth Taylor coefficient `0`. -/
theorem taylorCoeff_zero_of_isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    taylorCoeff f 0 = 0 := by
  rw [taylorCoeff_zero, hf.map_zero]

/-- Every function in `Complex.IsNormalizedAnalytic` has first Taylor coefficient `1`. -/
theorem taylorCoeff_one_of_isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    taylorCoeff f 1 = 1 := by
  rw [taylorCoeff_one, hf.deriv_zero]

/-- For any function `f : ℂ → ℂ` complex differentiable on `Metric.ball (0 : ℂ) 1` and any
`z ∈ Metric.ball (0 : ℂ) 1`, the Taylor–Maclaurin series `∑_{n ≥ 0} a_n z^n` converges to `f z`. -/
theorem hasSum_taylorCoeff_on_ball {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeff f n * z ^ n) (f z) := by
  refine (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun fun n ↦ ?_
  simp only [taylorCoeff_def, sub_zero, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Every function `f` in `Complex.IsNormalizedAnalytic` is represented on `Metric.ball (0 : ℂ) 1`
by its convergent Taylor–Maclaurin series `∑_{n ≥ 0} taylorCoeff f n * z ^ n`. -/
theorem hasSum_taylorCoeff_of_isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeff f n * z ^ n) (f z) :=
  hasSum_taylorCoeff_on_ball hf.differentiableOn hz

/-- Normalized Taylor–Maclaurin series representation `f(z) = z + ∑_{n = 2}^∞ a_n z^n` on
`Metric.ball (0 : ℂ) 1` for `f` in `Complex.IsNormalizedAnalytic`:
`∑_{n ≥ 0} a_{n + 2} z^{n + 2}` converges to `f z - z`. -/
theorem hasSum_taylorCoeff_shift_two_of_isNormalizedAnalytic {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeff f (n + 2) * z ^ (n + 2)) (f z - z) := by
  have hshift := (hasSum_nat_add_iff' 2 (f := fun n : ℕ ↦ taylorCoeff f n * z ^ n)).mpr
    (hasSum_taylorCoeff_of_isNormalizedAnalytic hf hz)
  simpa [Finset.sum_range_succ, hf.map_zero, hf.deriv_zero] using hshift

/-- Uniqueness of Taylor–Maclaurin coefficients on the open unit disc: if `∑_{n ≥ 0} a_n w^n`
converges to `f w` for every `w ∈ Metric.ball (0 : ℂ) 1`, then `taylorCoeff f n = a n` for all
`n : ℕ`. -/
theorem taylorCoeff_eq_of_hasSum_on_ball {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * w ^ n) (f w)) (n : ℕ) :
    taylorCoeff f n = a n := by
  have hrad : 0 < (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine lt_of_lt_of_le (show (0 : ℝ≥0∞) < ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num) ?_
    refine (FormalMultilinearSeries.ofScalars ℂ a).le_radius_of_summable_norm ?_
    have hw : ((1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      norm_num
    convert (hsum _ hw).summable.norm using 1
    ext k
    simp
  have hev : f =ᶠ[𝓝 (0 : ℂ)] FormalMultilinearSeries.ofScalarsSum (E := ℂ) a :=
    Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) fun w hw ↦ by
      rw [FormalMultilinearSeries.ofScalars_sum_eq]
      exact (hsum w hw).tsum_eq.symm
  rw [taylorCoeff_def, hev.iteratedDeriv_eq,
    FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero a hrad n,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

end TaylorCoeff

/-! ### Small-$n$ $q$-integers and Jackson $q$-derivatives of normalized analytic functions -/

section QDerivSeries

/-- Explicit evaluation `[2]_q = 1 + q` of `QAnalogue.qInt` in any semiring. -/
theorem qInt_two {A : Type*} [Semiring A] (q : A) : QAnalogue.qInt q 2 = 1 + q := by
  rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]

/-- Explicit evaluation `[3]_q = 1 + q + q^2` of `QAnalogue.qInt` in any semiring. -/
theorem qInt_three {A : Type*} [Semiring A] (q : A) : QAnalogue.qInt q 3 = 1 + q + q ^ 2 := by
  rw [QAnalogue.qInt_succ, qInt_two]

/-- Explicit evaluation `[4]_q = 1 + q + q^2 + q^3` of `QAnalogue.qInt` in any semiring. -/
theorem qInt_four {A : Type*} [Semiring A] (q : A) :
    QAnalogue.qInt q 4 = 1 + q + q ^ 2 + q ^ 3 := by
  rw [QAnalogue.qInt_succ, qInt_three]

/-- Classical limit `lim_{q → 1⁻} (D_q f)(z) = f'(z)` at any point `z : ℂ` where `f` is complex
differentiable. -/
theorem tendsto_qDeriv_nhdsLT_one {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    Filter.Tendsto (fun q : ℝ ↦ QCalculus.qDeriv (q : ℂ) f z)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (deriv f z)) := by
  by_cases hz : z = 0
  · subst hz
    simpa only [QCalculus.qDeriv_zero] using tendsto_const_nhds
  · have hslope : Filter.Tendsto (slope f z) (𝓝[≠] z) (𝓝 (deriv f z)) :=
      hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt
    have harg_nhds : Filter.Tendsto (fun q : ℝ ↦ (q : ℂ) * z) (nhdsWithin 1 (Set.Iio 1)) (𝓝 z) := by
      simpa only [ofReal_one, one_mul] using
        ((Complex.continuous_ofReal.tendsto (1 : ℝ)).mul_const z).mono_left nhdsWithin_le_nhds
    have harg : Filter.Tendsto (fun q : ℝ ↦ (q : ℂ) * z)
        (nhdsWithin 1 (Set.Iio 1)) (𝓝[≠] z) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg_nhds ?_
      filter_upwards [self_mem_nhdsWithin] with q hq heq
      rw [Set.mem_singleton_iff] at heq
      have hsub : ((q : ℂ) - 1) * z = 0 := by linear_combination heq
      exact mul_ne_zero (sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq.ne)) hz hsub
    refine (hslope.comp harg).congr fun q ↦ ?_
    rw [Function.comp_apply, slope_def_field, QCalculus.qDeriv_of_ne_zero hz,
      ← neg_div_neg_eq, neg_sub]
    congr 1
    ring

/-- Smooth `dslope` representation of Jackson's `q`-derivative everywhere on `ℂ` (including at
`z = 0`) for any function `f : ℂ → ℂ` with `f 0 = 0` and any `q : ℂ` with `q ≠ 1`. -/
theorem qDeriv_eq_inv_one_sub_mul_dslope_sub {f : ℂ → ℂ} (hf0 : f 0 = 0) {q : ℂ}
    (hq : q ≠ 1) (z : ℂ) :
    QCalculus.qDeriv q f z = (1 - q)⁻¹ * (dslope f 0 z - q * dslope f 0 (q * z)) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  by_cases hz : z = 0
  · subst hz
    rw [QCalculus.qDeriv_zero, mul_zero, dslope_same]
    field_simp [h1q]
  · rw [QCalculus.qDeriv_of_ne_zero hz, dslope_of_ne _ hz, slope_def_field, hf0, sub_zero, sub_zero]
    by_cases hq0 : q = 0
    · subst hq0
      simp [hf0]
    · rw [dslope_of_ne _ (mul_ne_zero hq0 hz), slope_def_field, hf0, sub_zero, sub_zero]
      field_simp [h1q, hq0, hz]

/-- For `f` in `Complex.IsNormalizedAnalytic` and `q : ℂ` with `‖q‖ ≤ 1` and `q ≠ 1`, Jackson's
`q`-derivative `QCalculus.qDeriv q f` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_qDeriv_of_isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {q : ℂ} (hq : ‖q‖ ≤ 1) (hq1 : q ≠ 1) :
    DifferentiableOn ℂ (QCalculus.qDeriv q f) (Metric.ball 0 1) := by
  have hmaps : MapsTo (fun z : ℂ ↦ q * z) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul]
    calc ‖q‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hq (norm_nonneg z)
      _ < 1 := by simpa using mem_ball_zero_iff.mp hz
  have hcomp : DifferentiableOn ℂ (fun z : ℂ ↦ dslope f 0 (q * z)) (Metric.ball 0 1) :=
    hf.differentiableOn_dslope.comp ((differentiableOn_const q).mul differentiableOn_id) hmaps
  have hfun : QCalculus.qDeriv q f =
      fun z : ℂ ↦ (1 - q)⁻¹ * (dslope f 0 z - q * dslope f 0 (q * z)) :=
    funext (qDeriv_eq_inv_one_sub_mul_dslope_sub hf.map_zero hq1)
  rw [hfun]
  exact (hf.differentiableOn_dslope.sub (hcomp.const_mul q)).const_mul (1 - q)⁻¹

/-- Convergent power-series expansion `(D_q f)(z) = 1 + ∑_{n = 2}^∞ [n]_q a_n z^{n - 1}` on
`Metric.ball (0 : ℂ) 1` for `f` in `Complex.IsNormalizedAnalytic` and `0 < q < 1`. -/
theorem hasSum_qDeriv_of_isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ QAnalogue.qInt (q : ℂ) (n + 2) * taylorCoeff f (n + 2) * z ^ (n + 1))
      (QCalculus.qDeriv (q : ℂ) f z - 1) := by
  by_cases hz0 : z = 0
  · subst hz0
    simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, QCalculus.qDeriv_zero, hf.deriv_zero,
      sub_self]
    exact hasSum_zero
  · have hq_ne1 : (q : ℂ) ≠ 1 := Complex.ofReal_ne_one.mpr hq1.ne
    have h1q : 1 - (q : ℂ) ≠ 0 := sub_ne_zero.mpr hq_ne1.symm
    have hqz : (q : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hq0.le]
      calc q * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hq1.le (norm_nonneg z)
        _ < 1 := by simpa using mem_ball_zero_iff.mp hz
    have hdiff :=
      ((hasSum_taylorCoeff_shift_two_of_isNormalizedAnalytic hf hz).sub
          (hasSum_taylorCoeff_shift_two_of_isNormalizedAnalytic hf hqz)).div_const
        ((1 - (q : ℂ)) * z)
    have hval : ((f z - z) - (f ((q : ℂ) * z) - (q : ℂ) * z)) / ((1 - (q : ℂ)) * z) =
        QCalculus.qDeriv (q : ℂ) f z - 1 := by
      rw [QCalculus.qDeriv_of_ne_zero hz0]
      field_simp [h1q, hz0]
      ring
    rw [hval] at hdiff
    refine hdiff.congr_fun fun n ↦ ?_
    rw [QCalculus.qInt_eq_one_sub_pow_div hq_ne1 (n + 2), mul_pow, pow_succ z (n + 1)]
    field_simp [h1q, hz0]

/-- Taylor–Maclaurin coefficients of Jackson's `q`-derivative for `f` in
`Complex.IsNormalizedAnalytic` and `0 < q < 1`:
`taylorCoeff (D_q f) n = [n + 1]_q * taylorCoeff f (n + 1)` for every `n : ℕ`. -/
theorem taylorCoeff_qDeriv_of_isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    taylorCoeff (QCalculus.qDeriv (q : ℂ) f) n =
      QAnalogue.qInt (q : ℂ) (n + 1) * taylorCoeff f (n + 1) := by
  let a : ℕ → ℂ := fun k ↦ QAnalogue.qInt (q : ℂ) (k + 1) * taylorCoeff f (k + 1)
  have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * w ^ k) (QCalculus.qDeriv (q : ℂ) f w) := fun w hw ↦ by
    refine (hasSum_nat_add_iff' 1 (f := fun k : ℕ ↦ a k * w ^ k)).mp ?_
    simpa [a, Finset.sum_range_one, hf.deriv_zero] using
      hasSum_qDeriv_of_isNormalizedAnalytic hf hq0 hq1 hw
  exact taylorCoeff_eq_of_hasSum_on_ball hsum n

end QDerivSeries

/-! ### Symmetric Toeplitz matrices and closed-form determinants -/

section SymmetricToeplitz

/-- The `m × m` symmetric Toeplitz matrix `[a_{n + |i - j|}]_{0 ≤ i, j < m}` constructed from
the Taylor–Maclaurin coefficients `a_k = taylorCoeff f k` of `f : ℂ → ℂ`. -/
noncomputable def symmetricToeplitzMatrix (f : ℂ → ℂ) (m n : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦ taylorCoeff f (n + ((i : ℤ) - (j : ℤ)).natAbs)

/-- Definitional formula for `Papers.arxiv_1708_03600.symmetricToeplitzMatrix`. -/
theorem symmetricToeplitzMatrix_def (f : ℂ → ℂ) (m n : ℕ) :
    symmetricToeplitzMatrix f m n =
      Matrix.of fun i j : Fin m ↦ taylorCoeff f (n + ((i : ℤ) - (j : ℤ)).natAbs) := by
  rfl

@[simp, grind =]
theorem symmetricToeplitzMatrix_apply (f : ℂ → ℂ) (m n : ℕ) (i j : Fin m) :
    symmetricToeplitzMatrix f m n i j = taylorCoeff f (n + ((i : ℤ) - (j : ℤ)).natAbs) := by
  rfl

/-- The symmetric Toeplitz determinant `T_m(n) = det (symmetricToeplitzMatrix f m n)` of order `m`
starting at coefficient index `n`. -/
noncomputable def symmetricToeplitzDet (f : ℂ → ℂ) (m n : ℕ) : ℂ :=
  (symmetricToeplitzMatrix f m n).det

/-- Definitional formula for `Papers.arxiv_1708_03600.symmetricToeplitzDet`. -/
theorem symmetricToeplitzDet_def (f : ℂ → ℂ) (m n : ℕ) :
    symmetricToeplitzDet f m n = (symmetricToeplitzMatrix f m n).det := by
  rfl

/-- Every `Papers.arxiv_1708_03600.symmetricToeplitzMatrix f m n` is a symmetric matrix
(`Matrix.IsSymm`). -/
theorem isSymm_symmetricToeplitzMatrix (f : ℂ → ℂ) (m n : ℕ) :
    (symmetricToeplitzMatrix f m n).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symmetricToeplitzMatrix_apply]
  rw [← Int.natAbs_neg, neg_sub]

/-- Closed-form evaluation `T_2(2) = a_2^2 - a_3^2` of
`Papers.arxiv_1708_03600.symmetricToeplitzDet f 2 2`. -/
theorem symmetricToeplitzDet_two_two (f : ℂ → ℂ) :
    symmetricToeplitzDet f 2 2 = taylorCoeff f 2 ^ 2 - taylorCoeff f 3 ^ 2 := by
  rw [symmetricToeplitzDet_def, Matrix.det_fin_two]
  simp only [symmetricToeplitzMatrix_apply, Fin.val_zero, Fin.val_one]
  norm_num
  ring

/-- Modulus formula `‖T_2(2)‖ = ‖a_3^2 - a_2^2‖` for
`Papers.arxiv_1708_03600.symmetricToeplitzDet f 2 2`. -/
theorem norm_symmetricToeplitzDet_two_two (f : ℂ → ℂ) :
    ‖symmetricToeplitzDet f 2 2‖ = ‖taylorCoeff f 3 ^ 2 - taylorCoeff f 2 ^ 2‖ := by
  rw [symmetricToeplitzDet_two_two, norm_sub_rev]

/-- Closed-form evaluation `T_2(3) = a_3^2 - a_4^2` of
`Papers.arxiv_1708_03600.symmetricToeplitzDet f 2 3`. -/
theorem symmetricToeplitzDet_two_three (f : ℂ → ℂ) :
    symmetricToeplitzDet f 2 3 = taylorCoeff f 3 ^ 2 - taylorCoeff f 4 ^ 2 := by
  rw [symmetricToeplitzDet_def, Matrix.det_fin_two]
  simp only [symmetricToeplitzMatrix_apply, Fin.val_zero, Fin.val_one]
  norm_num
  ring

/-- Modulus formula `‖T_2(3)‖ = ‖a_4^2 - a_3^2‖` for
`Papers.arxiv_1708_03600.symmetricToeplitzDet f 2 3`. -/
theorem norm_symmetricToeplitzDet_two_three (f : ℂ → ℂ) :
    ‖symmetricToeplitzDet f 2 3‖ = ‖taylorCoeff f 4 ^ 2 - taylorCoeff f 3 ^ 2‖ := by
  rw [symmetricToeplitzDet_two_three, norm_sub_rev]

/-- Closed-form evaluation `T_3(1) = 1 + 2 a_2^2 (a_3 - 1) - a_3^2` for `f` in
`Complex.IsNormalizedAnalytic`. -/
theorem symmetricToeplitzDet_three_one_of_isNormalizedAnalytic {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    symmetricToeplitzDet f 3 1 =
      1 + 2 * taylorCoeff f 2 ^ 2 * (taylorCoeff f 3 - 1) - taylorCoeff f 3 ^ 2 := by
  rw [symmetricToeplitzDet_def, Matrix.det_fin_three]
  simp only [symmetricToeplitzMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [hf.deriv_zero]
  ring

/-- Factored closed-form evaluation
`T_3(2) = (a_2 - a_4) (a_2^2 - 2 a_3^2 + a_2 a_4)` of
`Papers.arxiv_1708_03600.symmetricToeplitzDet f 3 2`. -/
theorem symmetricToeplitzDet_three_two (f : ℂ → ℂ) :
    symmetricToeplitzDet f 3 2 =
      (taylorCoeff f 2 - taylorCoeff f 4) *
        (taylorCoeff f 2 ^ 2 - 2 * taylorCoeff f 3 ^ 2 + taylorCoeff f 2 * taylorCoeff f 4) := by
  rw [symmetricToeplitzDet_def, Matrix.det_fin_three]
  simp only [symmetricToeplitzMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

end SymmetricToeplitz

/-! ### Carathéodory preliminaries, the class $R(q)$, and classical $q \to 1^-$ limits -/

section CaratheodoryAndQBoundedTurning

/-- Pointwise strict-positivity characterization of the normalized Carathéodory class:
`IsNormalizedCaratheodory p` holds if and only if `p` is complex differentiable on
`Metric.ball (0 : ℂ) 1`, satisfies `p 0 = 1`, and has strictly positive real part throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem isNormalizedCaratheodory_iff_re_pos {p : ℂ → ℂ} :
    IsNormalizedCaratheodory p ↔
      DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re := by
  refine ⟨fun hp ↦ ?_, fun ⟨hdiff, hp0, hre⟩ ↦ ?_⟩
  · have hp' := isNormalizedCaratheodory_iff.mp hp
    exact ⟨(isCaratheodoryOnDisc_iff.mp hp'.1).1, hp'.2, fun z hz ↦ hp.re_pos hz⟩
  · rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
    exact ⟨⟨hdiff, fun z hz ↦ (hre z hz).le⟩, hp0⟩

/-- Carathéodory's sharp coefficient inequality in terms of
`Papers.arxiv_1708_03600.taylorCoeff`: for every `p` in `Complex.IsNormalizedCaratheodory` and
every `1 ≤ n`, `‖taylorCoeff p n‖ ≤ 2`. -/
theorem norm_taylorCoeff_le_two_of_isNormalizedCaratheodory {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeff p n‖ ≤ 2 := by
  rw [taylorCoeff_def]
  exact hp.norm_iteratedDeriv_zero_div_factorial_le hn

/-- Sharp Livingston–Pommerenke second-coefficient inequality on the normalized Carathéodory class:
for every `p` in `Complex.IsNormalizedCaratheodory`,
`‖taylorCoeff p 2 - taylorCoeff p 1 ^ 2 / 2‖ ≤ 2 - ‖taylorCoeff p 1‖ ^ 2 / 2`. -/
theorem norm_taylorCoeff_two_sub_half_sq_le_of_isNormalizedCaratheodory {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    ‖taylorCoeff p 2 - taylorCoeff p 1 ^ 2 / 2‖ ≤ 2 - ‖taylorCoeff p 1‖ ^ 2 / 2 := by
  obtain ⟨t₁, t₂, ht₁, ht₂, hc1, hc2⟩ := hp.exists_coeff_one_two_repr
  have hdiff : taylorCoeff p 2 - taylorCoeff p 1 ^ 2 / 2 =
      2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ := by
    rw [taylorCoeff_two, taylorCoeff_one, hc1, hc2]
    ring
  have h1t₁_nonneg : 0 ≤ 1 - ‖t₁‖ ^ 2 := by nlinarith [norm_nonneg t₁]
  have hp1_norm : ‖taylorCoeff p 1‖ = 2 * ‖t₁‖ := by
    rw [taylorCoeff_one, hc1, norm_mul, Complex.norm_ofNat]
  rw [hdiff, hp1_norm, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_of_nonneg h1t₁_nonneg]
  nlinarith [norm_nonneg t₂]

/-- The `q`-bounded turning class `R(q)` on `Metric.ball (0 : ℂ) 1`: normalized analytic functions
`f` satisfying `0 < ((D_q f)(z)).re` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
def IsQBoundedTurning (q : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (QCalculus.qDeriv (q : ℂ) f z).re

/-- Definitional characterization of `Papers.arxiv_1708_03600.IsQBoundedTurning`. -/
@[simp, grind =]
theorem isQBoundedTurning_iff {q : ℝ} {f : ℂ → ℂ} :
    IsQBoundedTurning q f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (QCalculus.qDeriv (q : ℂ) f z).re :=
  Iff.rfl

/-- Every function in `Papers.arxiv_1708_03600.IsQBoundedTurning q` belongs to
`Complex.IsNormalizedAnalytic`. -/
theorem IsQBoundedTurning.isNormalizedAnalytic {q : ℝ} {f : ℂ → ℂ} (hf : IsQBoundedTurning q f) :
    IsNormalizedAnalytic f :=
  hf.1

/-- Every function in `Papers.arxiv_1708_03600.IsQBoundedTurning q` has `q`-derivative with strictly
positive real part throughout `Metric.ball (0 : ℂ) 1`. -/
theorem IsQBoundedTurning.re_qDeriv_pos {q : ℝ} {f : ℂ → ℂ} (hf : IsQBoundedTurning q f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 < (QCalculus.qDeriv (q : ℂ) f z).re :=
  hf.2 z hz

/-- Carathéodory characterization of `R(q)` for `0 < q < 1`: `IsQBoundedTurning q f` holds if and
only if `IsNormalizedAnalytic f` and `QCalculus.qDeriv (q : ℂ) f` belongs to
`Complex.IsNormalizedCaratheodory`. -/
theorem isQBoundedTurning_iff_isNormalizedCaratheodory_qDeriv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {f : ℂ → ℂ} :
    IsQBoundedTurning q f ↔
      IsNormalizedAnalytic f ∧ IsNormalizedCaratheodory (QCalculus.qDeriv (q : ℂ) f) := by
  refine ⟨fun hf ↦ ⟨hf.isNormalizedAnalytic, ?_⟩, fun ⟨hfA, hp⟩ ↦ ⟨hfA, fun z hz ↦ hp.re_pos hz⟩⟩
  rw [isNormalizedCaratheodory_iff_re_pos]
  have hq_norm : ‖(q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_of_nonneg hq0.le]
    exact hq1.le
  refine ⟨differentiableOn_qDeriv_of_isNormalizedAnalytic hf.isNormalizedAnalytic hq_norm
    (Complex.ofReal_ne_one.mpr hq1.ne), ?_, fun z hz ↦ hf.re_qDeriv_pos hz⟩
  rw [QCalculus.qDeriv_zero, hf.isNormalizedAnalytic.deriv_zero]

/-- For `0 < q < 1` and `f` in `R(q)`, its `q`-derivative `QCalculus.qDeriv (q : ℂ) f` belongs to
`Complex.IsNormalizedCaratheodory`. -/
theorem IsQBoundedTurning.isNormalizedCaratheodory_qDeriv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {f : ℂ → ℂ} (hf : IsQBoundedTurning q f) :
    IsNormalizedCaratheodory (QCalculus.qDeriv (q : ℂ) f) :=
  ((isQBoundedTurning_iff_isNormalizedCaratheodory_qDeriv hq0 hq1).mp hf).2

/-- Inclusion `RT ⊆ R(q)`: every function in the Noshiro–Warschawski bounded-turning class
`Complex.IsNoshiroWarschawski` belongs to `Papers.arxiv_1708_03600.IsQBoundedTurning q` for every
`0 < q < 1`. -/
theorem isQBoundedTurning_of_isNoshiroWarschawski {f : ℂ → ℂ} (hf : IsNoshiroWarschawski f)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : IsQBoundedTurning q f := by
  obtain ⟨hfA, hre⟩ := isNoshiroWarschawski_iff_deriv_re_pos.mp hf
  refine ⟨hfA, fun z hz ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst hz0
    rw [QCalculus.qDeriv_zero, hfA.deriv_zero, one_re]
    exact zero_lt_one
  · have hqz : (q : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hq0.le]
      calc q * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hq1.le (norm_nonneg z)
        _ < 1 := by simpa using mem_ball_zero_iff.mp hz
    have hne : (q : ℂ) * z ≠ z := fun heq ↦ by
      have hsub : ((q : ℂ) - 1) * z = 0 := by linear_combination heq
      exact mul_ne_zero (sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq1.ne)) hz0 hsub
    have hpos := re_div_sub_pos_of_convex_of_deriv_re_pos (convex_ball (0 : ℂ) 1) hre hqz hz hne
    rwa [QCalculus.qDeriv_of_ne_zero hz0, show (1 - (q : ℂ)) * z = z - (q : ℂ) * z by ring]

/-- Positive witness: the identity map belongs to `Papers.arxiv_1708_03600.IsQBoundedTurning q`
whenever `q ≠ 1`. -/
theorem isQBoundedTurning_id {q : ℝ} (hq : q ≠ 1) : IsQBoundedTurning q id :=
  ⟨isNormalizedAnalytic_id, fun z _ ↦ by
    rw [QCalculus.qDeriv_id (Complex.ofReal_ne_one.mpr hq) z, one_re]
    exact zero_lt_one⟩

/-- Negative witness: the constant zero function does not belong to
`Papers.arxiv_1708_03600.IsQBoundedTurning q` for any `q : ℝ`. -/
theorem not_isQBoundedTurning_zero (q : ℝ) : ¬ IsQBoundedTurning q (fun _ ↦ 0) :=
  fun hf ↦ not_isNormalizedAnalytic_const 0 hf.isNormalizedAnalytic

/-- Classical `q → 1⁻` limit identity: a normalized analytic function satisfies
`lim_{q → 1⁻} Re ((D_q f)(z)) > 0` at every `z ∈ Metric.ball (0 : ℂ) 1` if and only if it belongs
to the Noshiro–Warschawski class `Complex.IsNoshiroWarschawski`. -/
theorem setOf_tendsto_qDeriv_re_pos_eq_noshiroWarschawski :
    {f : ℂ → ℂ | IsNormalizedAnalytic f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ∃ L : ℝ,
        Filter.Tendsto (fun q : ℝ ↦ (QCalculus.qDeriv (q : ℂ) f z).re)
          (nhdsWithin 1 (Set.Iio 1)) (nhds L) ∧ 0 < L} =
      {f : ℂ → ℂ | IsNoshiroWarschawski f} := by
  ext f
  simp only [Set.mem_ofPred_eq, isNoshiroWarschawski_iff_deriv_re_pos]
  refine ⟨fun ⟨hfA, hlim⟩ ↦ ⟨hfA, fun z hz ↦ ?_⟩, fun ⟨hfA, hre⟩ ↦ ⟨hfA, fun z hz ↦ ?_⟩⟩
  · obtain ⟨L, hL, hL_pos⟩ := hlim z hz
    have hdiff : DifferentiableAt ℂ f z :=
      hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
    have htend : Filter.Tendsto (fun q : ℝ ↦ (QCalculus.qDeriv (q : ℂ) f z).re)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (deriv f z).re) :=
      (Complex.continuous_re.tendsto _).comp (tendsto_qDeriv_nhdsLT_one hdiff)
    rwa [tendsto_nhds_unique htend hL]
  · have hdiff : DifferentiableAt ℂ f z :=
      hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
    exact ⟨(deriv f z).re,
      (Complex.continuous_re.tendsto _).comp (tendsto_qDeriv_nhdsLT_one hdiff), hre z hz⟩

/-- Intersection form of `lim_{q → 1⁻} R(q) = RT`: a function belongs to
`Papers.arxiv_1708_03600.IsQBoundedTurning q` for every `q ∈ (0, 1)` if and only if it belongs to
`Complex.IsNoshiroWarschawski`. -/
theorem biInter_isQBoundedTurning_eq_noshiroWarschawski :
    (⋂ q ∈ Set.Ioo (0 : ℝ) 1, {f : ℂ → ℂ | IsQBoundedTurning q f}) =
      {f : ℂ → ℂ | IsNoshiroWarschawski f} := by
  ext f
  simp only [Set.mem_iInter, Set.mem_Ioo, Set.mem_ofPred_eq, and_imp]
  refine ⟨fun hall ↦ ?_, fun hf q hq0 hq1 ↦ isQBoundedTurning_of_isNoshiroWarschawski hf hq0 hq1⟩
  have hfA : IsNormalizedAnalytic f :=
    (hall (1 / 2) (by norm_num) (by norm_num)).isNormalizedAnalytic
  rw [isNoshiroWarschawski_iff, isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
  refine ⟨hfA, ⟨hfA.differentiableOn.deriv isOpen_ball, fun z hz ↦ ?_⟩, hfA.deriv_zero⟩
  have hdiff : DifferentiableAt ℂ f z :=
    hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
  have htend : Filter.Tendsto (fun q : ℝ ↦ (QCalculus.qDeriv (q : ℂ) f z).re)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (deriv f z).re) :=
    (Complex.continuous_re.tendsto _).comp (tendsto_qDeriv_nhdsLT_one hdiff)
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  exact ((hall q hq.1 hq.2).re_qDeriv_pos hz).le

/-- Coefficient relation `a_{n + 1} = p_n / [n + 1]_q` between `f` in `R(q)` (`0 < q < 1`) and its
`q`-derivative `p = D_q f`. -/
theorem IsQBoundedTurning.taylorCoeff_succ_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {f : ℂ → ℂ} (hf : IsQBoundedTurning q f) (n : ℕ) :
    taylorCoeff f (n + 1) =
      taylorCoeff (QCalculus.qDeriv (q : ℂ) f) n / QAnalogue.qInt (q : ℂ) (n + 1) := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_of_nonneg hq0.le]
    exact hq1
  have hne : QAnalogue.qInt (q : ℂ) (n + 1) ≠ 0 :=
    QCalculus.qInt_ne_zero_of_norm_lt_one hq_norm (Nat.succ_ne_zero n)
  rw [eq_div_iff hne, mul_comm]
  exact (taylorCoeff_qDeriv_of_isNormalizedAnalytic hf.isNormalizedAnalytic hq0 hq1 n).symm

/-- Second coefficient formula `a_2 = p_1 / [2]_q` for `f` in `R(q)` (`0 < q < 1`). -/
theorem IsQBoundedTurning.taylorCoeff_two_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {f : ℂ → ℂ} (hf : IsQBoundedTurning q f) :
    taylorCoeff f 2 = taylorCoeff (QCalculus.qDeriv (q : ℂ) f) 1 / QAnalogue.qInt (q : ℂ) 2 :=
  hf.taylorCoeff_succ_eq hq0 hq1 1

/-- Third coefficient formula `a_3 = p_2 / [3]_q` for `f` in `R(q)` (`0 < q < 1`). -/
theorem IsQBoundedTurning.taylorCoeff_three_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {f : ℂ → ℂ} (hf : IsQBoundedTurning q f) :
    taylorCoeff f 3 = taylorCoeff (QCalculus.qDeriv (q : ℂ) f) 2 / QAnalogue.qInt (q : ℂ) 3 :=
  hf.taylorCoeff_succ_eq hq0 hq1 2

/-- Fourth coefficient formula `a_4 = p_3 / [4]_q` for `f` in `R(q)` (`0 < q < 1`). -/
theorem IsQBoundedTurning.taylorCoeff_four_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {f : ℂ → ℂ} (hf : IsQBoundedTurning q f) :
    taylorCoeff f 4 = taylorCoeff (QCalculus.qDeriv (q : ℂ) f) 3 / QAnalogue.qInt (q : ℂ) 4 :=
  hf.taylorCoeff_succ_eq hq0 hq1 3

/-- Expanded second coefficient formula `a_2 = p_1 / (1 + q)` for `f` in `R(q)` (`0 < q < 1`). -/
theorem IsQBoundedTurning.taylorCoeff_two_eq_div {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {f : ℂ → ℂ} (hf : IsQBoundedTurning q f) :
    taylorCoeff f 2 = taylorCoeff (QCalculus.qDeriv (q : ℂ) f) 1 / (1 + (q : ℂ)) := by
  rw [hf.taylorCoeff_two_eq hq0 hq1, qInt_two]

/-- Expanded third coefficient formula `a_3 = p_2 / (1 + q + q^2)` for `f` in `R(q)`
(`0 < q < 1`). -/
theorem IsQBoundedTurning.taylorCoeff_three_eq_div {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {f : ℂ → ℂ} (hf : IsQBoundedTurning q f) :
    taylorCoeff f 3 =
      taylorCoeff (QCalculus.qDeriv (q : ℂ) f) 2 / (1 + (q : ℂ) + (q : ℂ) ^ 2) := by
  rw [hf.taylorCoeff_three_eq hq0 hq1, qInt_three]

/-- Expanded fourth coefficient formula `a_4 = p_3 / (1 + q + q^2 + q^3)` for `f` in `R(q)`
(`0 < q < 1`). -/
theorem IsQBoundedTurning.taylorCoeff_four_eq_div {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {f : ℂ → ℂ} (hf : IsQBoundedTurning q f) :
    taylorCoeff f 4 =
      taylorCoeff (QCalculus.qDeriv (q : ℂ) f) 3 /
        (1 + (q : ℂ) + (q : ℂ) ^ 2 + (q : ℂ) ^ 3) := by
  rw [hf.taylorCoeff_four_eq hq0 hq1, qInt_four]

/-- Sharp individual coefficient bound `‖a_n‖ ≤ 2 / [n]_q` for every `f` in
`Papers.arxiv_1708_03600.IsQBoundedTurning q` (`0 < q < 1`) and every `2 ≤ n`. -/
theorem IsQBoundedTurning.norm_taylorCoeff_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {f : ℂ → ℂ} (hf : IsQBoundedTurning q f) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeff f n‖ ≤ 2 / QAnalogue.qInt q n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hk_eq : 2 + k = (k + 1) + 1 := by omega
  rw [hk_eq, hf.taylorCoeff_succ_eq hq0 hq1 (k + 1), norm_div]
  have hp := norm_taylorCoeff_le_two_of_isNormalizedCaratheodory
    (hf.isNormalizedCaratheodory_qDeriv hq0 hq1) (Nat.succ_pos k)
  have hqint_pos : 0 < QAnalogue.qInt q ((k + 1) + 1) :=
    QCalculus.qInt_pos hq0.le (Nat.succ_pos (k + 1))
  have hqint_cast : QAnalogue.qInt (q : ℂ) ((k + 1) + 1) =
      ((QAnalogue.qInt q ((k + 1) + 1) : ℝ) : ℂ) :=
    (QAnalogue.map_qInt Complex.ofRealHom q ((k + 1) + 1)).symm
  rw [hqint_cast, Complex.norm_of_nonneg hqint_pos.le]
  exact div_le_div_of_nonneg_right hp hqint_pos.le

end CaratheodoryAndQBoundedTurning

/-! ### Universal extremal function in $R(q)$ -/

section Extremal

/-- Coefficient sequence of the universal extremal function in `R(q)`: `0` at `n = 0`, `1` at
`n = 1`, and `2 * I ^ (n - 1) / [n]_q` for `2 ≤ n`. -/
noncomputable def qBoundedTurningExtremalCoeff (q : ℝ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * I ^ (n + 1) / QAnalogue.qInt (q : ℂ) (n + 2)

/-- Definitional formula for `Papers.arxiv_1708_03600.qBoundedTurningExtremalCoeff`. -/
theorem qBoundedTurningExtremalCoeff_def (q : ℝ) (n : ℕ) :
    qBoundedTurningExtremalCoeff q n =
      match n with
      | 0 => 0
      | 1 => 1
      | k + 2 => 2 * I ^ (k + 1) / QAnalogue.qInt (q : ℂ) (k + 2) := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

@[simp, grind =]
theorem qBoundedTurningExtremalCoeff_zero (q : ℝ) : qBoundedTurningExtremalCoeff q 0 = 0 := by
  rfl

@[simp, grind =]
theorem qBoundedTurningExtremalCoeff_one (q : ℝ) : qBoundedTurningExtremalCoeff q 1 = 1 := by
  rfl

/-- Evaluation of `Papers.arxiv_1708_03600.qBoundedTurningExtremalCoeff q n` for `2 ≤ n`. -/
theorem qBoundedTurningExtremalCoeff_of_two_le (q : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    qBoundedTurningExtremalCoeff q n = 2 * I ^ (n - 1) / QAnalogue.qInt (q : ℂ) n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 2 k]
  rfl

/-- The universal extremal function `f_q(z) = z + ∑_{n = 2}^∞ (2 i^{n - 1} / [n]_q) z^n` in `R(q)`,
defined via `FormalMultilinearSeries.ofScalarsSum`. -/
noncomputable def qBoundedTurningExtremal (q : ℝ) : ℂ → ℂ :=
  FormalMultilinearSeries.ofScalarsSum (qBoundedTurningExtremalCoeff q)

/-- Definitional formula for `Papers.arxiv_1708_03600.qBoundedTurningExtremal`. -/
theorem qBoundedTurningExtremal_def (q : ℝ) :
    qBoundedTurningExtremal q =
      FormalMultilinearSeries.ofScalarsSum (qBoundedTurningExtremalCoeff q) := by
  rfl

private lemma one_le_radius_qBoundedTurningExtremal {q : ℝ} (hq0 : 0 ≤ q) :
    (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ (qBoundedTurningExtremalCoeff q)).radius := by
  have h1 : (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) := rfl
  rw [h1]
  refine (FormalMultilinearSeries.ofScalars ℂ
      (qBoundedTurningExtremalCoeff q)).le_radius_of_bound 2 fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
  match n with
  | 0 => simp
  | 1 => simp
  | k + 2 =>
    have hqint_ge_one : (1 : ℝ) ≤ QAnalogue.qInt q (k + 2) := by
      rw [QAnalogue.qInt_succ']
      linarith [mul_nonneg hq0 (QCalculus.qInt_pos hq0 (Nat.succ_pos k)).le]
    have hqint_cast : QAnalogue.qInt (q : ℂ) (k + 2) = ((QAnalogue.qInt q (k + 2) : ℝ) : ℂ) :=
      (QAnalogue.map_qInt Complex.ofRealHom q (k + 2)).symm
    change ‖2 * I ^ (k + 1) / QAnalogue.qInt (q : ℂ) (k + 2)‖ ≤ 2
    rw [hqint_cast, norm_div, norm_mul, Complex.norm_ofNat, norm_pow, norm_I, one_pow, mul_one,
      Complex.norm_of_nonneg (zero_le_one.trans hqint_ge_one)]
    exact div_le_self zero_le_two hqint_ge_one

private lemma hasFPowerSeriesOnBall_qBoundedTurningExtremal {q : ℝ} (hq0 : 0 ≤ q) :
    HasFPowerSeriesOnBall (qBoundedTurningExtremal q)
      (FormalMultilinearSeries.ofScalars ℂ (qBoundedTurningExtremalCoeff q)) 0 1 := by
  have hrad := one_le_radius_qBoundedTurningExtremal hq0
  let p := FormalMultilinearSeries.ofScalars ℂ (qBoundedTurningExtremalCoeff q)
  exact (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono one_pos hrad

private lemma taylorCoeff_qBoundedTurningExtremal_eq {q : ℝ} (hq0 : 0 ≤ q) (n : ℕ) :
    taylorCoeff (qBoundedTurningExtremal q) n = qBoundedTurningExtremalCoeff q n := by
  have hrad : 0 < (FormalMultilinearSeries.ofScalars ℂ (qBoundedTurningExtremalCoeff q)).radius :=
    zero_lt_one.trans_le (one_le_radius_qBoundedTurningExtremal hq0)
  rw [taylorCoeff_def, qBoundedTurningExtremal_def,
    FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero _ hrad n,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Zeroth Taylor–Maclaurin coefficient `taylorCoeff (qBoundedTurningExtremal q) 0 = 0` for
`0 < q`. -/
theorem taylorCoeff_qBoundedTurningExtremal_zero {q : ℝ} (hq0 : 0 < q) :
    taylorCoeff (qBoundedTurningExtremal q) 0 = 0 := by
  rw [taylorCoeff_qBoundedTurningExtremal_eq hq0.le 0, qBoundedTurningExtremalCoeff_zero]

/-- First Taylor–Maclaurin coefficient `taylorCoeff (qBoundedTurningExtremal q) 1 = 1` for
`0 < q`. -/
theorem taylorCoeff_qBoundedTurningExtremal_one {q : ℝ} (hq0 : 0 < q) :
    taylorCoeff (qBoundedTurningExtremal q) 1 = 1 := by
  rw [taylorCoeff_qBoundedTurningExtremal_eq hq0.le 1, qBoundedTurningExtremalCoeff_one]

/-- Higher Taylor–Maclaurin coefficients
`taylorCoeff (qBoundedTurningExtremal q) n = 2 * I ^ (n - 1) / [n]_q` for `0 < q` and `2 ≤ n`. -/
theorem taylorCoeff_qBoundedTurningExtremal_of_two_le {q : ℝ} (hq0 : 0 < q) {n : ℕ}
    (hn : 2 ≤ n) :
    taylorCoeff (qBoundedTurningExtremal q) n =
      2 * I ^ (n - 1) / QAnalogue.qInt (q : ℂ) n := by
  rw [taylorCoeff_qBoundedTurningExtremal_eq hq0.le n, qBoundedTurningExtremalCoeff_of_two_le q hn]

/-- For `0 < q`, `Papers.arxiv_1708_03600.qBoundedTurningExtremal q` belongs to
`Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_qBoundedTurningExtremal {q : ℝ} (hq0 : 0 < q) :
    IsNormalizedAnalytic (qBoundedTurningExtremal q) := by
  have hfp := hasFPowerSeriesOnBall_qBoundedTurningExtremal hq0.le
  have hball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    have h1 : (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) := rfl
    rw [h1, Metric.eball_coe, NNReal.coe_one]
  have hdiff : DifferentiableOn ℂ (qBoundedTurningExtremal q) (Metric.ball 0 1) := by
    rw [← hball]
    exact hfp.analyticOnNhd.differentiableOn
  have h0 : qBoundedTurningExtremal q 0 = 0 := by
    simpa using taylorCoeff_qBoundedTurningExtremal_zero hq0
  have h1 : deriv (qBoundedTurningExtremal q) 0 = 1 := by
    simpa using taylorCoeff_qBoundedTurningExtremal_one hq0
  exact isNormalizedAnalytic_iff.mpr ⟨hdiff, h0, h1⟩

/-- For `0 < q < 1`, Jackson's `q`-derivative of `Papers.arxiv_1708_03600.qBoundedTurningExtremal q`
agrees on `Metric.ball (0 : ℂ) 1` with `Complex.caratheodoryExtremalOne I`
(`z ↦ (1 + i z) / (1 - i z)`). -/
theorem qDeriv_qBoundedTurningExtremal_eqOn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Set.EqOn (QCalculus.qDeriv (q : ℂ) (qBoundedTurningExtremal q))
      (caratheodoryExtremalOne I) (Metric.ball 0 1) := by
  intro z hz
  have hq_norm : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_of_nonneg hq0.le]
    exact hq1
  have hsum_q := hasSum_qDeriv_of_isNormalizedAnalytic
    (isNormalizedAnalytic_qBoundedTurningExtremal hq0) hq0 hq1 hz
  have hsum_q' : HasSum (fun n : ℕ ↦ 2 * (I * z) ^ (n + 1))
      (QCalculus.qDeriv (q : ℂ) (qBoundedTurningExtremal q) z - 1) := by
    refine hsum_q.congr_fun fun n ↦ ?_
    have hne : QAnalogue.qInt (q : ℂ) (n + 2) ≠ 0 :=
      QCalculus.qInt_ne_zero_of_norm_lt_one hq_norm (Nat.succ_ne_zero (n + 1))
    rw [taylorCoeff_qBoundedTurningExtremal_of_two_le hq0 (Nat.le_add_left 2 n),
      Nat.succ_sub_one (n + 1), mul_div_cancel₀ _ hne, mul_pow]
    ring
  have hIz : I * z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff] using hz
  have hsum_ker := (hasSum_nat_add_iff' 1
      (f := fun n : ℕ ↦ (if n = 0 then (1 : ℂ) else 2) * (I * z) ^ n)).mpr
    (hasSum_cayleyCaratheodoryKernel hIz)
  simp only [Finset.sum_range_one, ↓reduceIte, pow_zero, mul_one, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, cayleyCaratheodoryKernel_apply, ← caratheodoryExtremalOne_apply]
    at hsum_ker
  exact sub_left_injective (hsum_q'.unique hsum_ker)

/-- For `0 < q < 1`, the universal extremal function
`Papers.arxiv_1708_03600.qBoundedTurningExtremal q` belongs to the `q`-bounded turning class
`Papers.arxiv_1708_03600.IsQBoundedTurning q`. -/
theorem isQBoundedTurning_qBoundedTurningExtremal {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsQBoundedTurning q (qBoundedTurningExtremal q) := by
  have hI : IsNormalizedCaratheodory (caratheodoryExtremalOne I) :=
    isNormalizedCaratheodory_caratheodoryExtremalOne (by simp)
  refine ⟨isNormalizedAnalytic_qBoundedTurningExtremal hq0, fun z hz ↦ ?_⟩
  rw [qDeriv_qBoundedTurningExtremal_eqOn hq0 hq1 hz]
  exact hI.re_pos hz

end Extremal

end Papers.arxiv_1708_03600
