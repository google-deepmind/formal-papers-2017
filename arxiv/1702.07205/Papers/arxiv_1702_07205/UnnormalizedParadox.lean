module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. W. Koczkodaj, J. -P. Magnot, J. Mazurek,
   J. F. Peters, H. Rakhshani, M. Soltys, D. Strzałka, J. Szybowski, A. Tozzi, "On normalization
   of inconsistency indicators in pairwise comparisons", arXiv:1702.07205,
   https://arxiv.org/abs/1702.07205. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Order.Monoid.TypeTags
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Topology.MetricSpace.Cauchy
public import Papers.arxiv_1702_07205.Defs
public import Papers.arxiv_1702_07205.UnitIntervalNormalization

import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Unnormalized Distance Indicators, the Sequence `T_n`, and Refutations

This module formalizes Section 3 of *On normalization of inconsistency indicators in pairwise
comparisons* (`arXiv:1702.07205`, `main.tex:154-305`):

- **Models of [KSW] Definition 3.6 (`main.tex:157-167`) & [CD] Definition 6.1
  (`main.tex:275-279`)**: We construct three concrete `GInconsistencyIndicator` models on the
  multiplicative group `{ r : ℝ // 0 < r }` with codomain `Multiplicative ℝ`: the unnormalized
  Euclidean indicator `euclideanIndicator`, the logarithmic indicator `logIndicator`, and the
  `[0, 1)`-normalized Koczkodaj indicator `kiiIndicator`. This formally disproves the literal claim
  in `main.tex:157-171, 245-249` that Definition 3.6 of [KSW] is logically contradictory.
- **Exact analysis of `T_n(x, c) = (x^n, x^(2n) + c, x^n)` (`main.tex:197-216, 244, 271, 291,
  299`)**: The unnormalized Euclidean distance equals `c` constantly (including `c = 1` and
  `c = 2^64`), while both the relative error `η(T_n) = c / (x^(2n) + c)` (eq. (4)) and `Kii(T_n)`
  converge to `0` as `n → ∞`.
- **Refutation of the literal Cauchy / convergence claim (`main.tex:188, 245-249`)**:
  For every `x > 1` and `c > 0`, all three coordinates of `T_n(x, c)` diverge to `+∞`, so
  `T_n(x, c)` is neither a Cauchy sequence nor convergent in `ℝ³`
  (`not_cauchySeq_counterexampleTriad`, `not_convergent_counterexampleTriad`).
- **Repaired Section 3 theorem**: Definition 3.6 of [KSW] admits valid indicators (witnessed by
  `euclideanIndicator`) that remain constantly `c > 0` along triad sequences whose relative error
  and `Kii` converge to `0` (`ksw_def36_does_not_force_vanishing_with_relativeError`).
- **Additive analogue & concrete examples (`main.tex:227, 238, 244, 261-262, 281-289, 302-303`)**:
  Additive constant-distance vs. vanishing-relative-error sequence, Heron's collinearity
  interpretation of additive consistency, triads `(1, 2, 1)` vs. `(3, 10, 3)` and `(10, 101, 10)`,
  `(x, x, x)` vs. `(x, x^2, x)`, repairs of `(2, 5, 3)`, and uncountability of transcendental
  real numbers.
-/

public section

namespace Papers.arxiv_1702_07205

open Filter
open scoped Polynomial Topology

/-! ### Concrete models of [KSW] Definition 3.6 & [CD] Definition 6.1 -/

/-- The Euclidean `G`-metric `d(a, b) = |a - b|` on the positive real multiplicative group
`{ r : ℝ // 0 < r }` with values in `Multiplicative ℝ` (`main.tex:203, 277`). -/
def euclideanGMetric : GMetric { r : ℝ // 0 < r } (Multiplicative ℝ) where
  dist a b := Multiplicative.ofAdd |(a : ℝ) - (b : ℝ)|
  dist_eq_one_iff a b := by
    change Multiplicative.ofAdd |(a : ℝ) - (b : ℝ)| = Multiplicative.ofAdd 0 ↔ a = b
    simp [sub_eq_zero, Subtype.ext_iff]
  dist_comm a b := by
    simp [abs_sub_comm]
  dist_triangle a b c := by
    change Multiplicative.ofAdd |(a : ℝ) - (c : ℝ)| ≤
      Multiplicative.ofAdd (|(a : ℝ) - (b : ℝ)| + |(b : ℝ) - (c : ℝ)|)
    exact Multiplicative.ofAdd_le.mpr (abs_sub_le (a : ℝ) (b : ℝ) (c : ℝ))

/-- The unnormalized Euclidean inconsistency indicator `T(a, b, c) = |b - a * c|` on
`{ r : ℝ // 0 < r }` into `Multiplicative ℝ`, satisfying all three axioms of [KSW] Definition 3.6
(`main.tex:157-167, 203`). -/
noncomputable def euclideanIndicator :
    GInconsistencyIndicator { r : ℝ // 0 < r } (Multiplicative ℝ) :=
  euclideanGMetric.toGInconsistencyIndicator

/-- Evaluation of `euclideanIndicator` in additive coordinates equals `|b - a * c|`. -/
@[simp]
theorem euclideanIndicator_toAdd (a b c : { r : ℝ // 0 < r }) :
    Multiplicative.toAdd (euclideanIndicator.toFun a b c) = |(b : ℝ) - (a : ℝ) * (c : ℝ)| := by
  simp only [euclideanIndicator, GMetric.toGInconsistencyIndicator_toFun, euclideanGMetric]
  rfl

/-- The logarithmic `G`-metric `d(a, b) = |log(a / b)|` on `{ r : ℝ // 0 < r }` with values
in `Multiplicative ℝ`. -/
noncomputable def logGMetric : GMetric { r : ℝ // 0 < r } (Multiplicative ℝ) where
  dist a b := Multiplicative.ofAdd |Real.log ((a : ℝ) / (b : ℝ))|
  dist_eq_one_iff a b := by
    change Multiplicative.ofAdd |Real.log ((a : ℝ) / (b : ℝ))| = Multiplicative.ofAdd 0 ↔ a = b
    rw [Equiv.apply_eq_iff_eq, abs_eq_zero, Real.log_div a.2.ne' b.2.ne', sub_eq_zero]
    constructor
    · intro h
      exact Subtype.ext (Real.log_injOn_pos a.2 b.2 h)
    · intro h
      rw [h]
  dist_comm a b := by
    rw [Real.log_div a.2.ne' b.2.ne', Real.log_div b.2.ne' a.2.ne', abs_sub_comm]
  dist_triangle a b c := by
    change Multiplicative.ofAdd |Real.log ((a : ℝ) / (c : ℝ))| ≤
      Multiplicative.ofAdd (|Real.log ((a : ℝ) / (b : ℝ))| + |Real.log ((b : ℝ) / (c : ℝ))|)
    rw [Multiplicative.ofAdd_le, Real.log_div a.2.ne' c.2.ne', Real.log_div a.2.ne' b.2.ne',
      Real.log_div b.2.ne' c.2.ne']
    exact abs_sub_le (Real.log a) (Real.log b) (Real.log c)

/-- The logarithmic inconsistency indicator `T(a, b, c) = |log(b / (a * c))|` satisfying all
three axioms of [KSW] Definition 3.6 (`main.tex:157-167`). -/
noncomputable def logIndicator : GInconsistencyIndicator { r : ℝ // 0 < r } (Multiplicative ℝ) :=
  logGMetric.toGInconsistencyIndicator

/-- Evaluation of `logIndicator` in additive coordinates equals `|log(b / (a * c))|`. -/
@[simp]
theorem logIndicator_toAdd (a b c : { r : ℝ // 0 < r }) :
    Multiplicative.toAdd (logIndicator.toFun a b c) =
      |Real.log ((b : ℝ) / ((a : ℝ) * (c : ℝ)))| := by
  simp only [logIndicator, GMetric.toGInconsistencyIndicator_toFun, logGMetric]
  rfl

/-- The Koczkodaj `G`-metric `d(a, b) = 1 - exp(-|log(a / b)|)` on `{ r : ℝ // 0 < r }` with
values in `Multiplicative ℝ`. -/
noncomputable def kiiGMetric : GMetric { r : ℝ // 0 < r } (Multiplicative ℝ) where
  dist a b := Multiplicative.ofAdd (1 - Real.exp (-|Real.log ((a : ℝ) / (b : ℝ))|))
  dist_eq_one_iff a b := by
    change Multiplicative.ofAdd (1 - Real.exp (-|Real.log ((a : ℝ) / (b : ℝ))|)) =
      Multiplicative.ofAdd 0 ↔ a = b
    rw [Equiv.apply_eq_iff_eq, sub_eq_zero, eq_comm, Real.exp_eq_one_iff, neg_eq_zero, abs_eq_zero,
      Real.log_div a.2.ne' b.2.ne', sub_eq_zero]
    constructor
    · intro h
      exact Subtype.ext (Real.log_injOn_pos a.2 b.2 h)
    · intro h
      rw [h]
  dist_comm a b := by
    rw [Real.log_div a.2.ne' b.2.ne', Real.log_div b.2.ne' a.2.ne', abs_sub_comm]
  dist_triangle a b c := by
    change Multiplicative.ofAdd (1 - Real.exp (-|Real.log ((a : ℝ) / (c : ℝ))|)) ≤
      Multiplicative.ofAdd ((1 - Real.exp (-|Real.log ((a : ℝ) / (b : ℝ))|)) +
        (1 - Real.exp (-|Real.log ((b : ℝ) / (c : ℝ))|)))
    rw [Multiplicative.ofAdd_le]
    have htri : |Real.log ((a : ℝ) / (c : ℝ))| ≤
        |Real.log ((a : ℝ) / (b : ℝ))| + |Real.log ((b : ℝ) / (c : ℝ))| := by
      rw [Real.log_div a.2.ne' c.2.ne', Real.log_div a.2.ne' b.2.ne', Real.log_div b.2.ne' c.2.ne']
      exact abs_sub_le (Real.log a) (Real.log b) (Real.log c)
    have hmono :
        1 - Real.exp (-|Real.log ((a : ℝ) / (c : ℝ))|) ≤
          1 - Real.exp (-(|Real.log ((a : ℝ) / (b : ℝ))| + |Real.log ((b : ℝ) / (c : ℝ))|)) := by
      have hexp :
          Real.exp (-(|Real.log ((a : ℝ) / (b : ℝ))| + |Real.log ((b : ℝ) / (c : ℝ))|)) ≤
            Real.exp (-|Real.log ((a : ℝ) / (c : ℝ))|) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    exact hmono.trans (one_sub_exp_neg_add_le (abs_nonneg _) (abs_nonneg _))

/-- Koczkodaj's `[0, 1)`-normalized indicator `Kii` as a valid [KSW] Definition 3.6
`GInconsistencyIndicator` on `{ r : ℝ // 0 < r }` with codomain `Multiplicative ℝ`. -/
noncomputable def kiiIndicator : GInconsistencyIndicator { r : ℝ // 0 < r } (Multiplicative ℝ) :=
  kiiGMetric.toGInconsistencyIndicator

/-- Evaluation of `kiiIndicator` in additive coordinates coincides with `kii` via the
eq. (7) = eq. (8) identity (`main.tex:364-373`). -/
@[simp]
theorem kiiIndicator_toAdd (a b c : { r : ℝ // 0 < r }) :
    Multiplicative.toAdd (kiiIndicator.toFun a b c) = kii (a : ℝ) (b : ℝ) (c : ℝ) := by
  simp only [kiiIndicator, GMetric.toGInconsistencyIndicator_toFun, kiiGMetric]
  change 1 - Real.exp (-|Real.log ((b : ℝ) / ((a : ℝ) * (c : ℝ)))|) = kii (a : ℝ) (b : ℝ) (c : ℝ)
  exact (kii_eq_one_sub_exp_abs_log a.2 b.2 c.2).symm

/-- Formal refutation of the literal contradiction claim (`main.tex:157-171, 245-249`) and
joint non-vacuity witness for `GInconsistencyIndicator`: Definition 3.6 of [KSW] is logically
consistent on `{ r : ℝ // 0 < r }` into `Multiplicative ℝ`, admitting BOTH an unbounded
unnormalized model (`euclideanIndicator`) AND a `[0, 1)`-normalized model (`kiiIndicator`). -/
theorem ksw_def36_consistent_unnormalized_and_normalized :
    ∃ (T_unnorm T_norm : GInconsistencyIndicator { r : ℝ // 0 < r } (Multiplicative ℝ)),
      (∀ M : ℝ, ∃ a b c, M < Multiplicative.toAdd (T_unnorm.toFun a b c)) ∧
      (∀ a b c, Multiplicative.toAdd (T_norm.toFun a b c) ∈ Set.Ico 0 1) := by
  refine ⟨euclideanIndicator, kiiIndicator, ?_, ?_⟩
  · intro M
    let a : { r : ℝ // 0 < r } := ⟨1, one_pos⟩
    let b : { r : ℝ // 0 < r } := ⟨max M 0 + 2, by linarith [le_max_right M 0]⟩
    refine ⟨a, b, a, ?_⟩
    rw [euclideanIndicator_toAdd]
    have hdiff : (b : ℝ) - (a : ℝ) * (a : ℝ) = max M 0 + 1 := by
      simp [a, b]
      ring
    rw [hdiff, abs_of_pos (by linarith [le_max_right M 0])]
    linarith [le_max_left M 0]
  · intro a b c
    rw [kiiIndicator_toAdd]
    exact kii_mem_Ico a.2 b.2 c.2

/-! ### Exact analysis of `T_n(x, c) = (x^n, x^(2n) + c, x^n)`
(`main.tex:197-216, 244, 271, 291`) -/

private theorem pow_mul_pow_eq_two_mul (x : ℝ) (n : ℕ) : x ^ n * x ^ n = x ^ (2 * n) := by
  rw [← pow_add, two_mul]

/-- The unnormalized Euclidean distance of `T_n(x, c) = (x^n, x^(2n) + c, x^n)` is identically
equal to the constant `c` for all `n : ℕ` (`main.tex:203, 244, 271`). -/
theorem euclideanDiscrepancy_counterexampleTriad {x c : ℝ} (hx : 1 < x) (hc : 0 < c) (n : ℕ) :
    euclideanDiscrepancy (counterexampleTriad x c hx hc n).x
      (counterexampleTriad x c hx hc n).y
      (counterexampleTriad x c hx hc n).z = c := by
  simp only [counterexampleTriad_x, counterexampleTriad_y, counterexampleTriad_z]
  rw [euclideanDiscrepancy_of_le (by rw [pow_mul_pow_eq_two_mul]; linarith)]
  rw [pow_mul_pow_eq_two_mul]
  ring

/-- The unnormalized [KSW] indicator `euclideanIndicator` evaluates constantly to `c` along
`T_n(x, c)` and therefore converges to `c ≠ 0` (`main.tex:203, 244, 248`). -/
theorem euclideanIndicator_counterexampleTriad {x c : ℝ} (hx : 1 < x) (hc : 0 < c) (n : ℕ) :
    let t := counterexampleTriad x c hx hc n
    Multiplicative.toAdd
      (euclideanIndicator.toFun ⟨t.x, t.hx⟩ ⟨t.y, t.hy⟩ ⟨t.z, t.hz⟩) = c := by
  intro t
  rw [euclideanIndicator_toAdd]
  simp only [t, counterexampleTriad_x, counterexampleTriad_y, counterexampleTriad_z]
  rw [pow_mul_pow_eq_two_mul]
  have : x ^ (2 * n) + c - x ^ (2 * n) = c := by ring
  rw [this, abs_of_pos hc]

/-- Specialization to `c = 1` (`main.tex:199, 203`) and `c = 2^64` (`main.tex:188, 244, 271`). -/
theorem euclideanDiscrepancy_counterexampleTriad_one_and_cosmic {x : ℝ} (hx : 1 < x) (n : ℕ) :
    euclideanDiscrepancy (x ^ n) (x ^ (2 * n) + 1) (x ^ n) = 1 ∧
      euclideanDiscrepancy (x ^ n) (x ^ (2 * n) + (2 : ℝ) ^ 64) (x ^ n) = (2 : ℝ) ^ 64 := by
  refine ⟨?_, ?_⟩
  · simpa only [counterexampleTriad_x, counterexampleTriad_y, counterexampleTriad_z] using
      euclideanDiscrepancy_counterexampleTriad hx one_pos n
  · have hc64 : (0 : ℝ) < (2 : ℝ) ^ 64 := by positivity
    have h := euclideanDiscrepancy_counterexampleTriad hx hc64 n
    simp only [counterexampleTriad_x, counterexampleTriad_y, counterexampleTriad_z] at h
    exact h

/-- Equation (4) exact identity (`main.tex:215`): the relative error of `T_n(x, c)` equals
`c / (x^(2n) + c)`. -/
theorem relativeError_counterexampleTriad {x c : ℝ} (hx : 1 < x) (hc : 0 < c) (n : ℕ) :
    let t := counterexampleTriad x c hx hc n
    relativeError t.y (t.x * t.z) = c / (x ^ (2 * n) + c) := by
  intro t
  have hle : t.x * t.z ≤ t.y := by
    simp only [t, counterexampleTriad_x, counterexampleTriad_y, counterexampleTriad_z]
    rw [pow_mul_pow_eq_two_mul]
    linarith
  rw [relativeError_of_le t.hy hle]
  simp only [t, counterexampleTriad_x, counterexampleTriad_y, counterexampleTriad_z]
  rw [pow_mul_pow_eq_two_mul]
  ring_nf

/-- Helper limit: `c / (x^(2n) + c) → 0` as `n → ∞` for `x > 1` and `c > 0`. -/
private theorem tendsto_div_pow_two_mul_add {x c : ℝ} (hx : 1 < x) :
    Tendsto (fun n : ℕ ↦ c / (x ^ (2 * n) + c)) atTop (𝓝 0) := by
  have hx2 : 1 < x ^ 2 := one_lt_pow₀ hx two_ne_zero
  have hpow : Tendsto (fun n : ℕ ↦ (x ^ 2) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hx2
  have hden : Tendsto (fun n : ℕ ↦ x ^ (2 * n) + c) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ (x ^ 2) ^ n + c) atTop atTop :=
      Filter.Tendsto.atTop_add hpow tendsto_const_nhds
    simpa [pow_mul] using h1
  exact tendsto_const_nhds.div_atTop hden

/-- Equation (4) limit (`main.tex:215, 244, 271`): for every `x > 1` and `c > 0`, the relative
error of `T_n(x, c)` converges to `0` as `n → ∞`. -/
theorem tendsto_relativeError_counterexampleTriad {x c : ℝ} (hx : 1 < x) (hc : 0 < c) :
    Tendsto
      (fun n : ℕ ↦
        let t := counterexampleTriad x c hx hc n
        relativeError t.y (t.x * t.z))
      atTop (𝓝 0) := by
  simpa only [relativeError_counterexampleTriad hx hc] using tendsto_div_pow_two_mul_add (c := c) hx

/-- Exact Koczkodaj indicator on `T_n(x, c)`: `Kii(T_n(x, c)) = c / (x^(2n) + c)`
(`main.tex:291`). -/
theorem kii_counterexampleTriad {x c : ℝ} (hx : 1 < x) (hc : 0 < c) (n : ℕ) :
    (counterexampleTriad x c hx hc n).kii = c / (x ^ (2 * n) + c) := by
  let t := counterexampleTriad x c hx hc n
  have hle : t.x * t.z ≤ t.y := by
    simp only [t, counterexampleTriad_x, counterexampleTriad_y, counterexampleTriad_z]
    rw [pow_mul_pow_eq_two_mul]
    linarith
  rw [PosTriad.kii_eq, kii_of_mul_le t.hx t.hy t.hz hle]
  simp only [t, counterexampleTriad_x, counterexampleTriad_y, counterexampleTriad_z]
  rw [pow_mul_pow_eq_two_mul]
  have hden : x ^ (2 * n) + c ≠ 0 := by
    have hpow : 0 < x ^ (2 * n) := pow_pos (by linarith) (2 * n)
    linarith
  field_simp [hden]
  ring

/-- The normalized Koczkodaj indicator `Kii(T_n(x, c))` converges to `0` as `n → ∞`
(`main.tex:291`). -/
theorem tendsto_kii_counterexampleTriad {x c : ℝ} (hx : 1 < x) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (counterexampleTriad x c hx hc n).kii) atTop (𝓝 0) := by
  simpa only [kii_counterexampleTriad hx hc] using tendsto_div_pow_two_mul_add (c := c) hx

/-- The logarithmic indicator `logIndicator` also converges to `0` along `T_n(x, c)`. -/
theorem tendsto_logIndicator_counterexampleTriad {x c : ℝ} (hx : 1 < x) (hc : 0 < c) :
    Tendsto
      (fun n : ℕ ↦
        let t := counterexampleTriad x c hx hc n
        Multiplicative.toAdd (logIndicator.toFun ⟨t.x, t.hx⟩ ⟨t.y, t.hy⟩ ⟨t.z, t.hz⟩))
      atTop (𝓝 0) := by
  have hratio : Tendsto (fun n : ℕ ↦ (x ^ (2 * n) + c) / x ^ (2 * n)) atTop (𝓝 1) := by
    have hx2 : 1 < x ^ 2 := one_lt_pow₀ hx two_ne_zero
    have hdiv : Tendsto (fun n : ℕ ↦ c / x ^ (2 * n)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ x ^ (2 * n)) atTop atTop := by
        simpa [pow_mul] using tendsto_pow_atTop_atTop_of_one_lt hx2
      exact tendsto_const_nhds.div_atTop hpow
    have hadd : Tendsto (fun n : ℕ ↦ 1 + c / x ^ (2 * n)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hdiv
    rw [add_zero] at hadd
    refine hadd.congr fun n ↦ ?_
    have hpow_ne : x ^ (2 * n) ≠ 0 := (pow_pos (by linarith) (2 * n)).ne'
    field_simp [hpow_ne]
  have hlog : Tendsto (fun n : ℕ ↦ |Real.log ((x ^ (2 * n) + c) / x ^ (2 * n))|) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ |Real.log r|) 1 :=
      continuous_abs.continuousAt.comp (Real.continuousAt_log one_ne_zero)
    have h := hcont.tendsto.comp hratio
    simpa only [Function.comp_def, Real.log_one, abs_zero] using h
  refine hlog.congr fun n ↦ ?_
  dsimp only
  rw [logIndicator_toAdd]
  simp only [counterexampleTriad_x, counterexampleTriad_y, counterexampleTriad_z]
  rw [pow_mul_pow_eq_two_mul]

/-! ### Refutation of the literal Cauchy / convergence claim (`main.tex:188, 245-249, 299`) -/

/-- All three coordinates of `T_n(x, c) = (x^n, x^(2n) + c, x^n)` diverge to `+∞` for `x > 1`
(`main.tex:299`). -/
theorem tendsto_counterexampleTriad_coords_atTop {x c : ℝ} (hx : 1 < x) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (counterexampleTriad x c hx hc n).x) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (counterexampleTriad x c hx hc n).y) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (counterexampleTriad x c hx hc n).z) atTop atTop := by
  have hxpow : Tendsto (fun n : ℕ ↦ x ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hx
  have hx2 : 1 < x ^ 2 := one_lt_pow₀ hx two_ne_zero
  have hypow : Tendsto (fun n : ℕ ↦ x ^ (2 * n) + c) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ (x ^ 2) ^ n + c) atTop atTop :=
      Filter.Tendsto.atTop_add (tendsto_pow_atTop_atTop_of_one_lt hx2) tendsto_const_nhds
    simpa [pow_mul] using h1
  exact ⟨by simpa only [counterexampleTriad_x] using hxpow,
    by simpa only [counterexampleTriad_y] using hypow,
    by simpa only [counterexampleTriad_z] using hxpow⟩

/-- Formal disproof of `main.tex:188` ("Evidently, `T_n` is a Cauchy sequence"): for every
`x > 1` and `c > 0`, the sequence `n ↦ (x^n, x^(2n) + c, x^n)` is NOT a Cauchy sequence in
`ℝ × ℝ × ℝ`. -/
theorem not_cauchySeq_counterexampleTriad {x c : ℝ} (hx : 1 < x) (hc : 0 < c) :
    ¬ CauchySeq (fun n : ℕ ↦ (counterexampleTriad x c hx hc n).toRealTriple) := by
  intro hcauchy
  have hε : 0 < x - 1 := by linarith
  rcases Metric.cauchySeq_iff.mp hcauchy (x - 1) hε with ⟨N, hN⟩
  have hdist : dist (counterexampleTriad x c hx hc (N + 1)).toRealTriple
      (counterexampleTriad x c hx hc N).toRealTriple < x - 1 :=
    hN (N + 1) (Nat.le_succ N) N le_rfl
  have hcoord_le : dist (x ^ (N + 1)) (x ^ N) ≤
      dist (counterexampleTriad x c hx hc (N + 1)).toRealTriple
        (counterexampleTriad x c hx hc N).toRealTriple := by
    rw [Prod.dist_eq, PosTriad.toRealTriple_fst, PosTriad.toRealTriple_fst,
      counterexampleTriad_x, counterexampleTriad_x]
    exact le_max_left _ _
  have hstep : x - 1 ≤ dist (x ^ (N + 1)) (x ^ N) := by
    rw [Real.dist_eq]
    have hpow_ge : 1 ≤ x ^ N := one_le_pow₀ hx.le
    have hdiff : x ^ (N + 1) - x ^ N = x ^ N * (x - 1) := by
      rw [pow_succ]
      ring
    rw [hdiff, abs_of_nonneg (mul_nonneg (by linarith) hε.le)]
    nlinarith
  linarith

/-- Formal disproof of `main.tex:171, 245-249` ("The sequence of triads `T_n` converges to a
consistent triad"): for every `x > 1` and `c > 0`, the sequence `T_n(x, c)` does NOT converge
to any point in `ℝ × ℝ × ℝ`. -/
theorem not_convergent_counterexampleTriad {x c : ℝ} (hx : 1 < x) (hc : 0 < c)
    (p : ℝ × ℝ × ℝ) :
    ¬ Tendsto (fun n : ℕ ↦ (counterexampleTriad x c hx hc n).toRealTriple) atTop (𝓝 p) :=
  fun hconv ↦ not_cauchySeq_counterexampleTriad hx hc hconv.cauchySeq

/-- Repaired Section 3 theorem (`main.tex:169-216, 244-249, 271-279`): for any prescribed
constant `c > 0` (e.g. `1` or `2^64`) and base `x > 1`, Definition 3.6 of [KSW] admits a valid
indicator `T` (`euclideanIndicator`) that stays identically equal to `c` along `T_n(x, c)` even
though both the relative error `η(T_n)` and the normalized Koczkodaj indicator `Kii(T_n)`
converge to `0`. -/
theorem ksw_def36_does_not_force_vanishing_with_relativeError {x c : ℝ} (hx : 1 < x)
    (hc : 0 < c) :
    ∃ (T : GInconsistencyIndicator { r : ℝ // 0 < r } (Multiplicative ℝ))
      (seq : ℕ → PosTriad),
      (∀ n, Multiplicative.toAdd
        (T.toFun ⟨(seq n).x, (seq n).hx⟩ ⟨(seq n).y, (seq n).hy⟩ ⟨(seq n).z, (seq n).hz⟩) = c) ∧
      Tendsto (fun n ↦ relativeError (seq n).y ((seq n).x * (seq n).z)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (seq n).kii) atTop (𝓝 0) :=
  ⟨euclideanIndicator, counterexampleTriad x c hx hc,
    euclideanIndicator_counterexampleTriad hx hc,
    tendsto_relativeError_counterexampleTriad hx hc,
    tendsto_kii_counterexampleTriad hx hc⟩

/-! ### Additive pairwise comparisons analogue (`main.tex:281-289`) -/

/-- Additive analogue of Section 3 (`main.tex:281-289`): for `x > 1` and `c > 0`, the additive
triad sequence `(x^n, 2 * x^n + c, x^n)` has constant unnormalized additive discrepancy `c`
while its relative error `c / (2 * x^n + c)` converges to `0`. -/
theorem additive_constant_discrepancy_vanishing_relativeError {x c : ℝ} (hx : 1 < x)
    (hc : 0 < c) :
    (∀ n : ℕ, additiveDiscrepancy (x ^ n) (2 * x ^ n + c) (x ^ n) = c) ∧
      Tendsto (fun n : ℕ ↦ relativeError (2 * x ^ n + c) (x ^ n + x ^ n)) atTop (𝓝 0) := by
  constructor
  · intro n
    rw [additiveDiscrepancy_of_le (by linarith)]
    ring
  · have hden : Tendsto (fun n : ℕ ↦ 2 * x ^ n + c) atTop atTop :=
      Filter.Tendsto.atTop_add
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
          (tendsto_pow_atTop_atTop_of_one_lt hx))
        tendsto_const_nhds
    have hlim : Tendsto (fun n : ℕ ↦ c / (2 * x ^ n + c)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    refine hlim.congr fun n ↦ ?_
    have hy : 0 < 2 * x ^ n + c := by
      have hpow : 0 < x ^ n := pow_pos (by linarith) n
      linarith
    rw [relativeError_of_le hy (by linarith)]
    ring_nf

/-- Triangle-area interpretation of additive consistency (`main.tex:284`): for three positive
quantities `a, b, c` satisfying the weak triangle inequalities, Heron's squared-area expression
`s * (s - a) * (s - b) * (s - c)` (`s = (a + b + c) / 2`) vanishes if and only if the triangle
degenerates to a line (`a = b + c ∨ b = a + c ∨ c = a + b`). -/
theorem additive_heron_area_sq_zero_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let s := (a + b + c) / 2
    s * (s - a) * (s - b) * (s - c) = 0 ↔ a = b + c ∨ b = a + c ∨ c = a + b := by
  intro s
  have hs : s ≠ 0 := by
    dsimp only [s]
    linarith
  simp only [mul_eq_zero, hs, false_or, sub_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · left; dsimp only [s] at h; linarith
    · right; left; dsimp only [s] at h; linarith
    · right; right; dsimp only [s] at h; linarith
  · rintro (h | h | h)
    · left; left; dsimp only [s]; linarith
    · left; right; dsimp only [s]; linarith
    · right; dsimp only [s]; linarith

/-! ### Concrete Section 3 examples and transcendental uncountability (`main.tex:227-303`) -/

/-- Two triads `(1, 2, 1)` and `(3, 10, 3)` (`main.tex:227`, Figure 1) share the identical
Euclidean discrepancy `1`, yet have strictly different relative errors (`1/2 > 1/10`) and
Koczkodaj indicators (`1/2 > 1/10`). -/
theorem example_triads_one_two_one_vs_three_ten_three :
    euclideanDiscrepancy 1 2 1 = 1 ∧
      euclideanDiscrepancy 3 10 3 = 1 ∧
      relativeError 2 (1 * 1) = 1 / 2 ∧
      relativeError 10 (3 * 3) = 1 / 10 ∧
      kii 1 2 1 = 1 / 2 ∧
      kii 3 10 3 = 1 / 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [euclideanDiscrepancy_of_le (by norm_num)]; norm_num
  · rw [euclideanDiscrepancy_of_le (by norm_num)]; norm_num
  · rw [relativeError_of_le (by norm_num) (by norm_num)]; norm_num
  · rw [relativeError_of_le (by norm_num) (by norm_num)]; norm_num
  · rw [kii_of_mul_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [kii_of_mul_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Three-sticks illustration (`main.tex:244`): `(1, 2, 1)` and `(10, 101, 10)` both have
Euclidean discrepancy `1`, while `relativeErrorApprox` gives `1` (`100%`) vs. `1/100` (`1%`)
and `relativeError` / `kii` give `1/2` vs. `1/101`. -/
theorem example_triads_sticks_one_two_one_vs_ten_101_ten :
    euclideanDiscrepancy 1 2 1 = 1 ∧
      euclideanDiscrepancy 10 101 10 = 1 ∧
      relativeErrorApprox 2 (1 * 1) = 1 ∧
      relativeErrorApprox 101 (10 * 10) = 1 / 100 ∧
      relativeError 2 (1 * 1) = 1 / 2 ∧
      relativeError 101 (10 * 10) = 1 / 101 ∧
      kii 1 2 1 = 1 / 2 ∧
      kii 10 101 10 = 1 / 101 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [euclideanDiscrepancy_of_le (by norm_num)]; norm_num
  · rw [euclideanDiscrepancy_of_le (by norm_num)]; norm_num
  · rw [relativeErrorApprox_of_le (by norm_num) (by norm_num)]; norm_num
  · rw [relativeErrorApprox_of_le (by norm_num) (by norm_num)]; norm_num
  · rw [relativeError_of_le (by norm_num) (by norm_num)]; norm_num
  · rw [relativeError_of_le (by norm_num) (by norm_num)]; norm_num
  · rw [kii_of_mul_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [kii_of_mul_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Diagonal vs. square triads (`main.tex:238`): for `x > 0`, the triad `(x, x, x)` is
consistent if and only if `x = 1`, whereas `(x, x^2, x)` is consistent for every `x > 0`. -/
theorem triad_diag_and_square_consistency {x : ℝ} (hx : 0 < x) :
    ((PosTriad.mk x x x hx hx hx).IsConsistent ↔ x = 1) ∧
      (PosTriad.mk x (x ^ 2) x hx (pow_pos hx 2) hx).IsConsistent := by
  constructor
  · rw [PosTriad.isConsistent_iff]
    dsimp only
    constructor
    · intro h
      have : x * (x - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h1
      · linarith
      · linarith
    · intro h
      rw [h]
      norm_num
  · rw [PosTriad.isConsistent_iff]
    dsimp only
    ring

/-- Figure 2 / matrix example (`main.tex:251-262`): the triad `(2, 5, 3)` is inconsistent with
Euclidean discrepancy `1`, whereas replacing `3` by `5/2` gives the consistent triad
`(2, 5, 5/2)` and replacing `5` by `6` gives the consistent triad `(2, 6, 3)`. -/
theorem example_triad_two_five_three_repairs :
    ¬ (PosTriad.mk 2 5 3 (by norm_num) (by norm_num) (by norm_num)).IsConsistent ∧
      euclideanDiscrepancy 2 5 3 = 1 ∧
      (PosTriad.mk 2 5 (5 / 2) (by norm_num) (by norm_num) (by norm_num)).IsConsistent ∧
      (PosTriad.mk 2 6 3 (by norm_num) (by norm_num) (by norm_num)).IsConsistent := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [PosTriad.isConsistent_iff]; norm_num
  · rw [euclideanDiscrepancy_of_ge (by norm_num)]; norm_num
  · rw [PosTriad.isConsistent_iff]; norm_num
  · rw [PosTriad.isConsistent_iff]; norm_num

/-- The set of transcendental real numbers over `ℚ` is uncountable (`main.tex:302-303`). -/
theorem uncountable_transcendental_reals : ¬ ({ x : ℝ | Transcendental ℚ x }).Countable := by
  have hpoly_count : Countable ℚ[X] := by
    rw [← Cardinal.mk_le_aleph0_iff]
    calc
      Cardinal.mk ℚ[X] ≤ max (Cardinal.mk ℚ) Cardinal.aleph0 := Polynomial.cardinalMk_le_max
      _ ≤ Cardinal.aleph0 := max_le (Cardinal.mk_le_aleph0_iff.mpr inferInstance) le_rfl
  have halg_count : ({ x : ℝ | IsAlgebraic ℚ x }).Countable := by
    have hsub : { x : ℝ | IsAlgebraic ℚ x } ⊆
        ⋃ p : { p : ℚ[X] // p ≠ 0 }, { x : ℝ | x ∈ p.1.aroots ℝ } := by
      intro x ⟨p, hp_ne, hp_eval⟩
      refine Set.mem_iUnion.mpr ⟨⟨p, hp_ne⟩, ?_⟩
      rw [Set.mem_ofPred_eq, Polynomial.mem_aroots]
      exact ⟨hp_ne, hp_eval⟩
    refine (Set.countable_iUnion fun p : { p : ℚ[X] // p ≠ 0 } ↦
      (p.1.aroots ℝ).finite_toSet.countable).mono hsub
  intro htrans_count
  have huniv : (Set.univ : Set ℝ).Countable := by
    have heq : (Set.univ : Set ℝ) =
        { x : ℝ | IsAlgebraic ℚ x } ∪ { x : ℝ | Transcendental ℚ x } := by
      ext x
      simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
      exact em (IsAlgebraic ℚ x)
    rw [heq]
    exact halg_count.union htrans_count
  exact Cardinal.not_countable_real huniv

end Papers.arxiv_1702_07205
