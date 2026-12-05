module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shanhe Wu, Basharat Rehman Ali, Imran Abbas
   Baloch, Absar Ul Haq, "Inequalities related to Symmetrized Harmonic Convex Functions",
   arXiv:1711.08051 (v1), https://arxiv.org/abs/1711.08051. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1711_08051.SymmetrizedDefs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Symmetrized Harmonic $h$-Convexity, Hermite–Hadamard Inequalities, and Weighted Bounds

This module formalizes Section 4 of Wu–Ali–Baloch–Haq (`arXiv:1711.08051v1`), covering harmonic
$h$-convexity and $(p, h)$-convexity with their symmetrized counterparts, subinterval and
full-interval Hermite–Hadamard inequalities, harmonic-mirror specializations and integrated
refinements, pointwise bounds on the symmetrical harmonic transform, Fejér-type weighted integral
bounds, and non-degenerate witnesses, all proved under standard Lean axioms.

## Main declarations

- Harmonic $h$-convexity and $(p, h)$-convexity: `HarmonicallyHConvexOn`, `HarmonicallyHConcaveOn`,
  `SymmHarmonicallyHConvexOn`, `SymmHarmonicallyHConcaveOn`, `harmonicallyHConvexOn_id_iff`,
  `symmHarmonicallyHConvexOn_id_iff`, `HarmonicallyHConvexOn.symmHarmonicallyHConvexOn`,
  `HarmonicallyHConcaveOn.symmHarmonicallyHConcaveOn`,
  `SymmHarmonicallyHConvexOn.half_le_h_half_of_pos`, `SymmHarmonicallyHConvexOn.h_half_pos_of_pos`,
  `HarmonicallyPHConvexOn`, `HarmonicallyPHConcaveOn`, `SymmHarmonicallyPHConvexOn`,
  `SymmHarmonicallyPHConcaveOn`, `harmonicallyPHConvexOn_one_iff`, `harmonicallyPHConvexOn_id_iff`,
  `symmHarmonicallyPHConvexOn_one_iff`, `symmHarmonicallyPHConvexOn_id_iff`,
  `exists_symmHarmonicallyPHConvexOn_and_not`.
- Hermite–Hadamard, harmonic-mirror, pointwise, and weighted bounds:
  `SymmHarmonicallyHConvexOn.subinterval_hermiteHadamard_bounds`,
  `SymmHarmonicallyHConvexOn.hermiteHadamard_bounds`,
  `SymmHarmonicallyHConcaveOn.subinterval_hermiteHadamard_bounds`,
  `SymmHarmonicallyHConcaveOn.hermiteHadamard_bounds`,
  `SymmHarmonicallyHConvexOn.mirror_subinterval_bounds`,
  `SymmHarmonicallyHConvexOn.integral_mirror_subinterval_bounds`,
  `SymmHarmonicallyHConvexOn.integral_mirror_subinterval_bounds_halved`,
  `exists_symmHarmonicallyHConvexOn_not_printed_h_mirror_bounds`,
  `SymmHarmonicallyHConvexOn.pointwise_bounds`, `SymmHarmonicallyHConcaveOn.pointwise_bounds`,
  `exists_symmHarmonicallyHConvexOn_not_printed_h_pointwise_upper`,
  `SymmHarmonicallyHConvexOn.weighted_integral_bounds_two_weights`,
  `SymmHarmonicallyHConvexOn.weighted_integral_bounds`,
  `SymmHarmonicallyHConvexOn.weighted_integral_bounds_of_bddAbove`,
  `SymmHarmonicallyHConcaveOn.weighted_integral_bounds`,
  `exists_symmHarmonicallyHConvexOn_not_printed_weighted_upper`,
  `exists_nonHarmonicallyConvex_joint_witness_section4`.

## Source correspondence

- `IABBRAAH.tex`, Section 4 (lines 336–409 in `arXiv:1711.08051v1`): Definitions 3–4
  (lines 338–343), Theorem 5 Eqs. (4.1)–(4.2) (lines 346–357), Remark 4 (lines 358–365), Theorem 6
  Eq. (4.3) (lines 366–387), and Corollary 1 Eqs. (4.4)–(4.5) (lines 388–409).

## Formalization notes

- `IABBRAAH.tex`, Remark 4, lines 360–364 (`arXiv:1711.08051v1`): Specializing Eq. (4.1) to
  `y = a*b*x / ((a + b)*x - a*b)` requires `x ≠ 2*a*b / (a + b)` rather than `x ≠ (a + b)/2`, and
  cancels the denominator `2` against the sum of two equal integrals. Line 360 retains an extra
  `1/2` on the middle and right terms (`1 ≤ 1/2` on `[1, 2]` with `h = id`, `f = 1`, `x = 1`), and
  line 364 retains an extra `1/2` on the middle integral (`1/2 ≤ 1/4`); see
  `exists_symmHarmonicallyHConvexOn_not_printed_h_mirror_bounds`.
- `IABBRAAH.tex`, Theorem 6, line 369 and lines 383–384 (`arXiv:1711.08051v1`): Passing from
  line 382 to line 383 omits `h` on `b*(a - x)/(x*(a - b))` in Eq. (4.3). For `h = sqrt` on `[1, 2]`
  and `f(x) = 1/2 * (sqrt((2 - x)/x) + sqrt((2*x - 2)/x))` at `x = 25/17`,
  `f^˘(x) = 7/10 > 31/50` (`exists_symmHarmonicallyHConvexOn_not_printed_h_pointwise_upper`);
  restoring `h` yields `SymmHarmonicallyHConvexOn.pointwise_bounds`.
- `IABBRAAH.tex`, Corollary 1, line 392 and line 405 (`arXiv:1711.08051v1`): Substituting
  `t = a*b*s / ((a + b)*s - a*b)` omits `|dt/ds| = a^2 * b^2 / ((a + b)*s - a*b)^2`. On `[1, 30]`
  with `h = id`, `f = 1`, and `w(t) = t * (t - 1)^2`, the middle term is `2219399/12` while the
  Jacobian-free bound is smaller (`exists_symmHarmonicallyHConvexOn_not_printed_weighted_upper`);
  the two-weight (`weighted_integral_bounds_two_weights`) and Jacobian (`weighted_integral_bounds`)
  forms hold. See `README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_1711_08051

/-! ### 1. Harmonic $h$-Convexity and Symmetrized Harmonic $h$-Convexity -/

/-- Harmonic $h$-convexity on `s ⊆ ℝ`: `0 ∉ s`, `s` is closed under harmonic combinations with
nonzero denominator, and `f (x * y / (t * x + (1 - t) * y)) ≤ h t * f y + h (1 - t) * f x`. -/
def HarmonicallyHConvexOn (s : Set ℝ) (h f : ℝ → ℝ) : Prop :=
  (0 : ℝ) ∉ s ∧
    (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      t * x + (1 - t) * y ≠ 0 ∧ x * y / (t * x + (1 - t) * y) ∈ s) ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      f (x * y / (t * x + (1 - t) * y)) ≤ h t * f y + h (1 - t) * f x

/-- Definitional unfolding of `HarmonicallyHConvexOn`. -/
theorem harmonicallyHConvexOn_def (s : Set ℝ) (h f : ℝ → ℝ) :
    HarmonicallyHConvexOn s h f = ((0 : ℝ) ∉ s ∧
      (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        t * x + (1 - t) * y ≠ 0 ∧ x * y / (t * x + (1 - t) * y) ∈ s) ∧
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        f (x * y / (t * x + (1 - t) * y)) ≤ h t * f y + h (1 - t) * f x) := by
  unfold HarmonicallyHConvexOn; rfl

/-- Characterization of `HarmonicallyHConvexOn`. -/
@[grind =] theorem harmonicallyHConvexOn_iff {s : Set ℝ} {h f : ℝ → ℝ} :
    HarmonicallyHConvexOn s h f ↔ (0 : ℝ) ∉ s ∧
      (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        t * x + (1 - t) * y ≠ 0 ∧ x * y / (t * x + (1 - t) * y) ∈ s) ∧
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        f (x * y / (t * x + (1 - t) * y)) ≤ h t * f y + h (1 - t) * f x := by
  rw [harmonicallyHConvexOn_def]

/-- Harmonic $h$-concavity on `s ⊆ ℝ`. -/
def HarmonicallyHConcaveOn (s : Set ℝ) (h f : ℝ → ℝ) : Prop :=
  (0 : ℝ) ∉ s ∧
    (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      t * x + (1 - t) * y ≠ 0 ∧ x * y / (t * x + (1 - t) * y) ∈ s) ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      h t * f y + h (1 - t) * f x ≤ f (x * y / (t * x + (1 - t) * y))

/-- Definitional unfolding of `HarmonicallyHConcaveOn`. -/
theorem harmonicallyHConcaveOn_def (s : Set ℝ) (h f : ℝ → ℝ) :
    HarmonicallyHConcaveOn s h f = ((0 : ℝ) ∉ s ∧
      (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        t * x + (1 - t) * y ≠ 0 ∧ x * y / (t * x + (1 - t) * y) ∈ s) ∧
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        h t * f y + h (1 - t) * f x ≤ f (x * y / (t * x + (1 - t) * y))) := by
  unfold HarmonicallyHConcaveOn; rfl

/-- Characterization of `HarmonicallyHConcaveOn`. -/
@[grind =] theorem harmonicallyHConcaveOn_iff {s : Set ℝ} {h f : ℝ → ℝ} :
    HarmonicallyHConcaveOn s h f ↔ (0 : ℝ) ∉ s ∧
      (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        t * x + (1 - t) * y ≠ 0 ∧ x * y / (t * x + (1 - t) * y) ∈ s) ∧
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        h t * f y + h (1 - t) * f x ≤ f (x * y / (t * x + (1 - t) * y)) := by
  rw [harmonicallyHConcaveOn_def]

/-- Negation duality for `HarmonicallyHConcaveOn`. -/
theorem harmonicallyHConcaveOn_iff_neg {s : Set ℝ} {h f : ℝ → ℝ} :
    HarmonicallyHConcaveOn s h f ↔ HarmonicallyHConvexOn s h (-f) := by
  rw [harmonicallyHConcaveOn_iff, harmonicallyHConvexOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ ?_
  simp only [Pi.neg_apply]; constructor <;> intro hineq <;> linarith

/-- Symmetrized harmonic $h$-convexity on `[a, b]`. -/
def SymmHarmonicallyHConvexOn (a b : ℝ) (h f : ℝ → ℝ) : Prop :=
  HarmonicallyHConvexOn (Icc a b) h (symmHarmonicTransform a b f)

/-- Definitional unfolding of `SymmHarmonicallyHConvexOn`. -/
theorem symmHarmonicallyHConvexOn_def (a b : ℝ) (h f : ℝ → ℝ) : SymmHarmonicallyHConvexOn a b h f =
    HarmonicallyHConvexOn (Icc a b) h (symmHarmonicTransform a b f) := by
  unfold SymmHarmonicallyHConvexOn; rfl

/-- Characterization of `SymmHarmonicallyHConvexOn`. -/
@[simp, grind =] theorem symmHarmonicallyHConvexOn_iff {a b : ℝ} {h f : ℝ → ℝ} :
    SymmHarmonicallyHConvexOn a b h f ↔
      HarmonicallyHConvexOn (Icc a b) h (symmHarmonicTransform a b f) := by
  rw [symmHarmonicallyHConvexOn_def]

/-- Symmetrized harmonic $h$-concavity on `[a, b]`. -/
def SymmHarmonicallyHConcaveOn (a b : ℝ) (h f : ℝ → ℝ) : Prop :=
  HarmonicallyHConcaveOn (Icc a b) h (symmHarmonicTransform a b f)

/-- Definitional unfolding of `SymmHarmonicallyHConcaveOn`. -/
theorem symmHarmonicallyHConcaveOn_def (a b : ℝ) (h f : ℝ → ℝ) :
    SymmHarmonicallyHConcaveOn a b h f =
      HarmonicallyHConcaveOn (Icc a b) h (symmHarmonicTransform a b f) := by
  unfold SymmHarmonicallyHConcaveOn; rfl

/-- Characterization of `SymmHarmonicallyHConcaveOn`. -/
@[simp, grind =] theorem symmHarmonicallyHConcaveOn_iff {a b : ℝ} {h f : ℝ → ℝ} :
    SymmHarmonicallyHConcaveOn a b h f ↔
      HarmonicallyHConcaveOn (Icc a b) h (symmHarmonicTransform a b f) := by
  rw [symmHarmonicallyHConcaveOn_def]

/-- Negation duality for `SymmHarmonicallyHConcaveOn`. -/
theorem symmHarmonicallyHConcaveOn_iff_neg {a b : ℝ} {h f : ℝ → ℝ} :
    SymmHarmonicallyHConcaveOn a b h f ↔ SymmHarmonicallyHConvexOn a b h (-f) := by
  rw [symmHarmonicallyHConcaveOn_iff, symmHarmonicallyHConvexOn_iff, symmHarmonicTransform_neg,
    harmonicallyHConcaveOn_iff_neg]

/-- Extraction of `0 ∉ [a, b]` from `SymmHarmonicallyHConvexOn a b h f`. -/
theorem SymmHarmonicallyHConvexOn.zero_notMem {a b : ℝ} {h f : ℝ → ℝ}
    (hf : SymmHarmonicallyHConvexOn a b h f) : (0 : ℝ) ∉ Icc a b :=
  ((symmHarmonicallyHConvexOn_iff.mp hf) |> harmonicallyHConvexOn_iff.mp).1

/-- Extraction of `0 ∉ [a, b]` from `SymmHarmonicallyHConcaveOn a b h f`. -/
theorem SymmHarmonicallyHConcaveOn.zero_notMem {a b : ℝ} {h f : ℝ → ℝ}
    (hf : SymmHarmonicallyHConcaveOn a b h f) : (0 : ℝ) ∉ Icc a b :=
  ((symmHarmonicallyHConcaveOn_iff.mp hf) |> harmonicallyHConcaveOn_iff.mp).1

/-- Harmonic $h$-convexity with `h = id` coincides with harmonic convexity. -/
theorem harmonicallyHConvexOn_id_iff {s : Set ℝ} {f : ℝ → ℝ} :
    HarmonicallyHConvexOn s id f ↔ HarmonicallyConvexOn s f := by
  rw [harmonicallyHConvexOn_iff, harmonicallyConvexOn_iff]; simp only [id_eq]

/-- Symmetrized harmonic $h$-convexity with `h = id` coincides with `SymmHarmonicallyConvexOn`. -/
theorem symmHarmonicallyHConvexOn_id_iff {a b : ℝ} {f : ℝ → ℝ} :
    SymmHarmonicallyHConvexOn a b id f ↔ SymmHarmonicallyConvexOn a b f := by
  rw [symmHarmonicallyHConvexOn_iff, symmHarmonicallyConvexOn_iff, harmonicallyHConvexOn_id_iff]

/-- Every harmonically $h$-convex function on `[a, b]` is symmetrized harmonically $h$-convex. -/
theorem HarmonicallyHConvexOn.symmHarmonicallyHConvexOn {a b : ℝ} {h f : ℝ → ℝ}
    (hf : HarmonicallyHConvexOn (Icc a b) h f) : SymmHarmonicallyHConvexOn a b h f := by
  rw [harmonicallyHConvexOn_iff] at hf; rw [symmHarmonicallyHConvexOn_iff]
  rw [harmonicallyHConvexOn_iff]; refine ⟨hf.1, hf.2.1, fun x hx y hy t ht ↦ ?_⟩
  have h2 := hf.2.2 (harmonicMirror_mem_Icc hf.1 hx) (harmonicMirror_mem_Icc hf.1 hy) ht
  rw [← harmonicMirror_harmonicComb_unit hf.1 hx hy ht] at h2
  simp only [symmHarmonicTransform_real_apply]; linarith [hf.2.2 hx hy ht]

/-- Every harmonically $h$-concave function on `[a, b]` is symmetrized harmonically $h$-concave. -/
theorem HarmonicallyHConcaveOn.symmHarmonicallyHConcaveOn {a b : ℝ} {h f : ℝ → ℝ}
    (hf : HarmonicallyHConcaveOn (Icc a b) h f) : SymmHarmonicallyHConcaveOn a b h f :=
  symmHarmonicallyHConcaveOn_iff_neg.mpr
    (harmonicallyHConcaveOn_iff_neg.mp hf).symmHarmonicallyHConvexOn

/-- Positive somewhere nonnegative symmetrized harmonically $h$-convex `f` obeys `1/2 ≤ h (1/2)`. -/
theorem SymmHarmonicallyHConvexOn.half_le_h_half_of_pos {a b : ℝ} {h f : ℝ → ℝ}
    (hf : SymmHarmonicallyHConvexOn a b h f) (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hpos : ∃ x ∈ Icc a b, 0 < f x) : 1 / 2 ≤ h (1 / 2) := by
  rw [symmHarmonicallyHConvexOn_iff, harmonicallyHConvexOn_iff] at hf
  obtain ⟨x, hx, hfx⟩ := hpos; have hx_ne : x ≠ 0 := fun h0 ↦ hf.1 (h0 ▸ hx)
  have hFx_pos : 0 < symmHarmonicTransform a b f x := by
    rw [symmHarmonicTransform_real_apply]
    linarith [hf0 (harmonicMirror a b x) (harmonicMirror_mem_Icc hf.1 hx)]
  have hmid := hf.2.2 hx hx (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
  rw [show (1 / 2 : ℝ) * x + (1 - 1 / 2) * x = x by ring, mul_div_cancel_right₀ x hx_ne,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hmid; nlinarith

/-- Under the hypotheses of `SymmHarmonicallyHConvexOn.half_le_h_half_of_pos`, `0 < h (1 / 2)`. -/
theorem SymmHarmonicallyHConvexOn.h_half_pos_of_pos {a b : ℝ} {h f : ℝ → ℝ}
    (hf : SymmHarmonicallyHConvexOn a b h f) (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hpos : ∃ x ∈ Icc a b, 0 < f x) : 0 < h (1 / 2) :=
  lt_of_lt_of_le (by norm_num) (hf.half_le_h_half_of_pos hf0 hpos)

/-! ### 2. Harmonic $(p, h)$-Convexity and Symmetrized Harmonic $(p, h)$-Convexity -/

/-- Harmonic $(p, h)$-convexity on `s ⊆ (0, ∞)` for `p ≠ 0`. -/
def HarmonicallyPHConvexOn (p : ℝ) (s : Set ℝ) (h f : ℝ → ℝ) : Prop :=
  p ≠ 0 ∧ s ⊆ Ioi 0 ∧
    (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      (x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹ ∈ s) ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      f ((x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹) ≤ h t * f y + h (1 - t) * f x

/-- Definitional unfolding of `HarmonicallyPHConvexOn`. -/
theorem harmonicallyPHConvexOn_def (p : ℝ) (s : Set ℝ) (h f : ℝ → ℝ) :
    HarmonicallyPHConvexOn p s h f = (p ≠ 0 ∧ s ⊆ Ioi 0 ∧
      (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        (x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹ ∈ s) ∧
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        f ((x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹) ≤
          h t * f y + h (1 - t) * f x) := by unfold HarmonicallyPHConvexOn; rfl

/-- Characterization of `HarmonicallyPHConvexOn`. -/
@[grind =] theorem harmonicallyPHConvexOn_iff {p : ℝ} {s : Set ℝ} {h f : ℝ → ℝ} :
    HarmonicallyPHConvexOn p s h f ↔ p ≠ 0 ∧ s ⊆ Ioi 0 ∧
      (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        (x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹ ∈ s) ∧
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        f ((x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹) ≤
          h t * f y + h (1 - t) * f x := by rw [harmonicallyPHConvexOn_def]

/-- Harmonic $(p, h)$-concavity on `s ⊆ (0, ∞)` for `p ≠ 0`. -/
def HarmonicallyPHConcaveOn (p : ℝ) (s : Set ℝ) (h f : ℝ → ℝ) : Prop :=
  p ≠ 0 ∧ s ⊆ Ioi 0 ∧
    (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      (x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹ ∈ s) ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      h t * f y + h (1 - t) * f x ≤ f ((x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹)

/-- Definitional unfolding of `HarmonicallyPHConcaveOn`. -/
theorem harmonicallyPHConcaveOn_def (p : ℝ) (s : Set ℝ) (h f : ℝ → ℝ) :
    HarmonicallyPHConcaveOn p s h f = (p ≠ 0 ∧ s ⊆ Ioi 0 ∧
      (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        (x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹ ∈ s) ∧
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        h t * f y + h (1 - t) * f x ≤
          f ((x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹)) :=
  by unfold HarmonicallyPHConcaveOn; rfl

/-- Characterization of `HarmonicallyPHConcaveOn`. -/
@[grind =] theorem harmonicallyPHConcaveOn_iff {p : ℝ} {s : Set ℝ} {h f : ℝ → ℝ} :
    HarmonicallyPHConcaveOn p s h f ↔ p ≠ 0 ∧ s ⊆ Ioi 0 ∧
      (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        (x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹ ∈ s) ∧
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        h t * f y + h (1 - t) * f x ≤
          f ((x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹) :=
  by rw [harmonicallyPHConcaveOn_def]

/-- Negation duality for `HarmonicallyPHConcaveOn`. -/
theorem harmonicallyPHConcaveOn_iff_neg {p : ℝ} {s : Set ℝ} {h f : ℝ → ℝ} :
    HarmonicallyPHConcaveOn p s h f ↔ HarmonicallyPHConvexOn p s h (-f) := by
  rw [harmonicallyPHConcaveOn_iff, harmonicallyPHConvexOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ ?_
  simp only [Pi.neg_apply]; constructor <;> intro hineq <;> linarith

/-- Symmetrized harmonic $(p, h)$-convexity on `[a, b]`. -/
def SymmHarmonicallyPHConvexOn (p a b : ℝ) (h f : ℝ → ℝ) : Prop :=
  HarmonicallyPHConvexOn p (Icc a b) h (symmHarmonicTransform a b f)

/-- Definitional unfolding of `SymmHarmonicallyPHConvexOn`. -/
theorem symmHarmonicallyPHConvexOn_def (p a b : ℝ) (h f : ℝ → ℝ) :
    SymmHarmonicallyPHConvexOn p a b h f =
      HarmonicallyPHConvexOn p (Icc a b) h (symmHarmonicTransform a b f) := by
  unfold SymmHarmonicallyPHConvexOn; rfl

/-- Characterization of `SymmHarmonicallyPHConvexOn`. -/
@[simp, grind =] theorem symmHarmonicallyPHConvexOn_iff {p a b : ℝ} {h f : ℝ → ℝ} :
    SymmHarmonicallyPHConvexOn p a b h f ↔
      HarmonicallyPHConvexOn p (Icc a b) h (symmHarmonicTransform a b f) :=
  by rw [symmHarmonicallyPHConvexOn_def]

/-- Symmetrized harmonic $(p, h)$-concavity on `[a, b]`. -/
def SymmHarmonicallyPHConcaveOn (p a b : ℝ) (h f : ℝ → ℝ) : Prop :=
  HarmonicallyPHConcaveOn p (Icc a b) h (symmHarmonicTransform a b f)

/-- Definitional unfolding of `SymmHarmonicallyPHConcaveOn`. -/
theorem symmHarmonicallyPHConcaveOn_def (p a b : ℝ) (h f : ℝ → ℝ) :
    SymmHarmonicallyPHConcaveOn p a b h f =
      HarmonicallyPHConcaveOn p (Icc a b) h (symmHarmonicTransform a b f) := by
  unfold SymmHarmonicallyPHConcaveOn; rfl

/-- Characterization of `SymmHarmonicallyPHConcaveOn`. -/
@[simp, grind =] theorem symmHarmonicallyPHConcaveOn_iff {p a b : ℝ} {h f : ℝ → ℝ} :
    SymmHarmonicallyPHConcaveOn p a b h f ↔
      HarmonicallyPHConcaveOn p (Icc a b) h (symmHarmonicTransform a b f) :=
  by rw [symmHarmonicallyPHConcaveOn_def]

/-- Negation duality for `SymmHarmonicallyPHConcaveOn`. -/
theorem symmHarmonicallyPHConcaveOn_iff_neg {p a b : ℝ} {h f : ℝ → ℝ} :
    SymmHarmonicallyPHConcaveOn p a b h f ↔ SymmHarmonicallyPHConvexOn p a b h (-f) := by
  rw [symmHarmonicallyPHConcaveOn_iff, symmHarmonicallyPHConvexOn_iff, symmHarmonicTransform_neg,
    harmonicallyPHConcaveOn_iff_neg]

/-- On `s ⊆ (0, ∞)`, harmonic $(1, h)$-convexity is equivalent to harmonic $h$-convexity. -/
theorem harmonicallyPHConvexOn_one_iff {s : Set ℝ} (hs : s ⊆ Ioi 0) {h f : ℝ → ℝ} :
    HarmonicallyPHConvexOn 1 s h f ↔ HarmonicallyHConvexOn s h f := by
  rw [harmonicallyPHConvexOn_iff, harmonicallyHConvexOn_iff]
  simp only [ne_eq, one_ne_zero, not_false_eq_true, Real.rpow_one, inv_one, true_and]
  refine ⟨fun ⟨_, hclosed, hineq⟩ ↦ ⟨fun h0 ↦ lt_irrefl 0 (hs h0), fun x hx y hy t ht ↦ ?_, hineq⟩,
    fun ⟨_, hclosed, hineq⟩ ↦ ⟨hs, fun _ hx _ hy _ ht ↦ (hclosed hx hy ht).2, hineq⟩⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact ⟨by simpa using (hs hy).ne', hclosed hx hy ⟨le_rfl, zero_le_one⟩⟩
  · exact ⟨(add_pos_of_pos_of_nonneg (mul_pos ht_pos (hs hx))
      (mul_nonneg (sub_nonneg.mpr ht.2) (hs hy).le)).ne', hclosed hx hy ht⟩

/-- Harmonic $(p, h)$-convexity with `h = id` coincides with harmonic $p$-convexity. -/
theorem harmonicallyPHConvexOn_id_iff {p : ℝ} {s : Set ℝ} {f : ℝ → ℝ} :
    HarmonicallyPHConvexOn p s id f ↔ HarmonicallyPConvexOn p s f := by
  rw [harmonicallyPHConvexOn_iff, harmonicallyPConvexOn_iff]; simp only [id_eq]

/-- On `[a, b]` with `0 < a`, symmetrized harmonic $(1, h)$-convexity is equivalent to symmetrized
harmonic $h$-convexity. -/
theorem symmHarmonicallyPHConvexOn_one_iff {a b : ℝ} (ha : 0 < a) {h f : ℝ → ℝ} :
    SymmHarmonicallyPHConvexOn 1 a b h f ↔ SymmHarmonicallyHConvexOn a b h f := by
  rw [symmHarmonicallyPHConvexOn_iff, symmHarmonicallyHConvexOn_iff]
  exact harmonicallyPHConvexOn_one_iff (fun (_ : ℝ) (hx : _ ∈ Icc a b) ↦ ha.trans_le hx.1)

/-- Symmetrized harmonic $(p, h)$-convexity with `h = id` coincides with symmetrized harmonic
$p$-convexity. -/
theorem symmHarmonicallyPHConvexOn_id_iff {p a b : ℝ} {f : ℝ → ℝ} :
    SymmHarmonicallyPHConvexOn p a b id f ↔ SymmHarmonicallyPConvexOn p a b f := by
  rw [symmHarmonicallyPHConvexOn_iff, symmHarmonicallyPConvexOn_iff, harmonicallyPHConvexOn_id_iff]

private lemma self_le_sqrt_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t ≤ Real.sqrt t :=
  (Real.le_sqrt ht.1 ht.1).mpr (by nlinarith [ht.1, ht.2])

private lemma cube_anti_nonneg_on_Icc {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    0 ≤ 1 + 1 / 4 * (x⁻¹ - 3 / 4) ^ 3 := by
  have hinv_ge : (1 / 2 : ℝ) ≤ x⁻¹ := by simpa using inv_anti₀ (zero_lt_one.trans_le hx.1) hx.2
  have hid : (x⁻¹ - 3 / 4) ^ 3 + 1 / 64 = (x⁻¹ - 1 / 2) * ((x⁻¹ - 7 / 8) ^ 2 + 3 / 64) := by ring
  linarith [mul_nonneg (show 0 ≤ x⁻¹ - 1 / 2 by linarith)
    (show 0 ≤ (x⁻¹ - 7 / 8) ^ 2 + 3 / 64 by positivity)]

/-- Positive and negative witnesses for `SymmHarmonicallyPHConvexOn` at `p = 2` and `h = Real.sqrt`
on `[1, 2]`. -/
theorem exists_symmHarmonicallyPHConvexOn_and_not :
    (∃ f : ℝ → ℝ, f ≠ 0 ∧ (∀ x ∈ Icc (1 : ℝ) 2, 0 ≤ f x) ∧
        SymmHarmonicallyPHConvexOn 2 1 2 Real.sqrt f) ∧
      (∃ g : ℝ → ℝ, (∀ x ∈ Icc (1 : ℝ) 2, 0 ≤ g x) ∧
        ¬ SymmHarmonicallyPHConvexOn 2 1 2 Real.sqrt g) := by
  have h0 : (0 : ℝ) ∉ Icc (1 : ℝ) 2 := fun h ↦ by linarith [h.1]
  have hmem : ∀ ⦃x : ℝ⦄, x ∈ Icc (1 : ℝ) 2 → ∀ ⦃y : ℝ⦄, y ∈ Icc (1 : ℝ) 2 →
      ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      (x ^ (2 : ℝ) * y ^ (2 : ℝ) / (t * x ^ (2 : ℝ) + (1 - t) * y ^ (2 : ℝ))) ^ (2 : ℝ)⁻¹ ∈
        Icc (1 : ℝ) 2 :=
    fun _ hx _ hy _ ht ↦ harmonicPComb_mem_Icc (by norm_num) (by norm_num) hx hy ht
  let f : ℝ → ℝ := fun w ↦ 1 + 1 / 4 * (w⁻¹ - 3 / 4) ^ 3
  have hf_symm : ∀ u ∈ Icc (1 : ℝ) 2, symmHarmonicTransform 1 2 f u = 1 := fun u hu ↦ by
    rw [symmHarmonicTransform_real_apply, show f (harmonicMirror 1 2 u) =
        1 - 1 / 4 * (u⁻¹ - 3 / 4) ^ 3 by dsimp only [f]; rw [harmonicMirror_inv h0 hu]; ring]
    dsimp only [f]; ring
  have hf_ph : SymmHarmonicallyPHConvexOn 2 1 2 Real.sqrt f := by
    rw [symmHarmonicallyPHConvexOn_iff, harmonicallyPHConvexOn_iff]
    refine ⟨by norm_num, fun (_ : ℝ) (hx : _ ∈ Icc 1 2) ↦ zero_lt_one.trans_le hx.1,
      hmem, fun x hx y hy t ht ↦ ?_⟩
    rw [hf_symm _ (hmem hx hy ht), hf_symm y hy, hf_symm x hx]
    linarith [self_le_sqrt_of_mem_Icc ht,
      self_le_sqrt_of_mem_Icc ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩]
  refine ⟨⟨f, fun hzero ↦ by have h1 := congrFun hzero 1; dsimp only [f] at h1; norm_num at h1,
      fun _ hx ↦ cube_anti_nonneg_on_Icc hx, hf_ph⟩,
    ⟨fun w : ℝ ↦ (1 - w⁻¹) * (w⁻¹ - 1 / 2), fun x hx ↦ ?_, fun hg ↦ ?_⟩⟩
  · have hlo : (1 / 2 : ℝ) ≤ x⁻¹ := by simpa using inv_anti₀ (zero_lt_one.trans_le hx.1) hx.2
    have hhi : x⁻¹ ≤ 1 := by simpa using inv_anti₀ zero_lt_one hx.1
    exact mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)
  · rw [symmHarmonicallyPHConvexOn_iff, harmonicallyPHConvexOn_iff] at hg
    have ht_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hmid := hg.2.2.2 (show (1 : ℝ) ∈ Icc 1 2 by norm_num)
      (show (2 : ℝ) ∈ Icc 1 2 by norm_num) ht_mem
    set z : ℝ := ((1 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (2 : ℝ) /
      ((1 / 2 : ℝ) * (1 : ℝ) ^ (2 : ℝ) + (1 - 1 / 2) * (2 : ℝ) ^ (2 : ℝ))) ^ (2 : ℝ)⁻¹
    have hz_mem : z ∈ Icc (1 : ℝ) 2 := hmem (by norm_num) (by norm_num) ht_mem
    have hz_sq : z ^ (2 : ℕ) = 8 / 5 := by
      rw [← Real.rpow_natCast, show ((2 : ℕ) : ℝ) = 2 by norm_num]; dsimp only [z]
      rw [show (1 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (2 : ℝ) /
          ((1 / 2 : ℝ) * (1 : ℝ) ^ (2 : ℝ) + (1 - 1 / 2) * (2 : ℝ) ^ (2 : ℝ)) = 8 / 5 by norm_num,
        ← Real.rpow_mul (by norm_num)]; norm_num
    have hz_inv_sq : z⁻¹ ^ 2 = 5 / 8 := by rw [inv_pow, hz_sq]; norm_num
    have hz_nn : 0 ≤ z⁻¹ := inv_nonneg.mpr (zero_le_one.trans hz_mem.1)
    have hG1 : symmHarmonicTransform 1 2 (fun w : ℝ ↦ (1 - w⁻¹) * (w⁻¹ - 1 / 2)) 1 = 0 := by
      rw [symmHarmonicTransform_left (by norm_num) (by norm_num)]; norm_num
    have hG2 : symmHarmonicTransform 1 2 (fun w : ℝ ↦ (1 - w⁻¹) * (w⁻¹ - 1 / 2)) 2 = 0 := by
      rw [symmHarmonicTransform_right (by norm_num) (by norm_num)]; norm_num
    have hGz_pos : 0 < symmHarmonicTransform 1 2 (fun w : ℝ ↦ (1 - w⁻¹) * (w⁻¹ - 1 / 2)) z := by
      rw [symmHarmonicTransform_real_apply, harmonicMirror_inv h0 hz_mem]
      have hterm : 0 < (1 - z⁻¹) * (z⁻¹ - 1 / 2) :=
        mul_pos (sub_pos.mpr (by nlinarith)) (sub_pos.mpr (by nlinarith))
      rw [show (1 - ((1 : ℝ)⁻¹ + 2⁻¹ - z⁻¹)) * ((1 : ℝ)⁻¹ + 2⁻¹ - z⁻¹ - 1 / 2) =
          (1 - z⁻¹) * (z⁻¹ - 1 / 2) by ring]; linarith
    rw [hG1, hG2] at hmid; linarith

/-! ### 3. Hermite–Hadamard Inequalities for Symmetrized Harmonically $h$-Convex Functions -/

private lemma harmonicallyConvexOn_const_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (c : ℝ) :
    HarmonicallyConvexOn (Icc a b) (fun _ ↦ c) :=
  (harmonicallyConvexOn_iff_convexOn_inv_Icc_pos ha hab).mpr (convexOn_const c (convex_Icc _ _))

private lemma integrableOn_of_sandwich {s : Set ℝ} (hs : MeasurableSet s) {L M U : ℝ → ℝ}
    (hL : IntegrableOn L s volume) (hU : IntegrableOn U s volume)
    (hM : AEStronglyMeasurable M (volume.restrict s))
    (hpt : ∀ x ∈ s, L x ≤ M x ∧ M x ≤ U x) : IntegrableOn M s volume := by
  refine (hL.norm.add hU.norm).mono' hM ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  obtain ⟨hlo, hhi⟩ := hpt x hx
  simp only [Real.norm_eq_abs, Pi.add_apply]; rw [abs_le]
  exact ⟨by linarith [neg_abs_le (L x), abs_nonneg (U x)],
    by linarith [le_abs_self (U x), abs_nonneg (L x)]⟩

private lemma harmonicMirror_two_mul_div_add {a b x y : ℝ} (h0 : (0 : ℝ) ∉ Icc a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    x + y ≠ 0 ∧ harmonicMirror a b (2 * x * y / (x + y)) =
      2 * a * b * x * y / (2 * x * y * (a + b) - a * b * (x + y)) := by
  obtain ⟨hsign, _⟩ := zero_notMem_Icc_dichotomy (hx.1.trans hx.2) h0
  have hxy_sum_ne : x + y ≠ 0 := by
    rcases hsign with ha | hb
    · exact (add_pos (ha.trans_le hx.1) (ha.trans_le hy.1)).ne'
    · exact (add_neg (hx.2.trans_lt hb) (hy.2.trans_lt hb)).ne
  exact ⟨hxy_sum_ne, by rw [harmonicMirror_apply]; field_simp [hxy_sum_ne]⟩

private lemma unit_integral_eq_mul_div_sq {F : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (h0 : (0 : ℝ) ∉ Icc x y) (hFi : IntervalIntegrable F volume x y) :
    IntervalIntegrable (fun s : ℝ ↦ F (x * y / (s * x + (1 - s) * y))) volume 0 1 ∧
      (∫ s in (0 : ℝ)..1, F (x * y / (s * x + (1 - s) * y))) =
        x * y / (y - x) * ∫ t in x..y, F t / t ^ 2 := by
  obtain ⟨hsign, hx_ne, hy_ne, _, _⟩ := zero_notMem_Icc_dichotomy hxy.le h0
  obtain ⟨hyx_inv, hint_iff, hval⟩ := integral_div_sq_eq_integral_inv (f := F) hxy h0
  have hu_int := (hint_iff.mp (intervalIntegrable_div_sq_of_zero_notMem hxy.le h0 hFi)).symm
  set c : ℝ := y⁻¹ - x⁻¹
  have hc_ne : c ≠ 0 := sub_ne_zero.mpr hyx_inv.ne
  have haff_int : IntervalIntegrable (fun s : ℝ ↦ F (c * s + x⁻¹)⁻¹) volume 0 1 := by
    have hcomp := (hu_int.comp_add_right x⁻¹).comp_mul_left (c := c)
    rwa [sub_self, zero_div, show (y⁻¹ - x⁻¹) / c = 1 from div_self hc_ne] at hcomp
  have hcongr : EqOn (fun s : ℝ ↦ F (c * s + x⁻¹)⁻¹)
      (fun s : ℝ ↦ F (x * y / (s * x + (1 - s) * y))) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]; intro s hs; dsimp only [c]; congr 1
    have hden_ne : s * x + (1 - s) * y ≠ 0 := by
      rcases hsign with hx_pos | hy_neg
      · rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · simpa using (hx_pos.trans hxy).ne'
        · exact (add_pos_of_pos_of_nonneg (mul_pos hs_pos hx_pos)
            (mul_nonneg (sub_nonneg.mpr hs.2) (hx_pos.trans hxy).le)).ne'
      · rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · simpa using hy_neg.ne
        · exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hs_pos (hxy.trans hy_neg))
            (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) hy_neg.le)).ne
    field_simp [hx_ne, hy_ne, hden_ne]; ring
  have hp_int := haff_int.congr fun s hs ↦ hcongr (uIoc_subset_uIcc hs)
  refine ⟨hp_int, ?_⟩
  rw [← intervalIntegral.integral_congr hcongr]
  have hcomp_val := intervalIntegral.integral_comp_mul_add (fun u : ℝ ↦ F u⁻¹) hc_ne x⁻¹
    (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, zero_add, mul_one, c, sub_add_cancel, smul_eq_mul] at hcomp_val
  rw [hcomp_val, intervalIntegral.integral_symm y⁻¹ x⁻¹, ← hval]
  have hyx_ne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
  have hinv_eq : (y⁻¹ - x⁻¹)⁻¹ = -(x * y / (y - x)) := by
    apply mul_left_cancel₀ hc_ne
    rw [mul_inv_cancel₀ hc_ne]; dsimp only [c]; field_simp [hx_ne, hy_ne, hyx_ne]; ring
  rw [hinv_eq]; ring

private lemma subinterval_hermiteHadamard_bounds_of_lt {a b : ℝ} {h f : ℝ → ℝ}
    (hf : SymmHarmonicallyHConvexOn a b h f) (hhalf : 0 < h (1 / 2))
    (hhi : IntervalIntegrable h volume 0 1) (hfi : IntervalIntegrable f volume a b)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y) :
    1 / (4 * h (1 / 2)) * (f (2 * x * y / (x + y)) +
        f (2 * a * b * x * y / (2 * x * y * (a + b) - a * b * (x + y)))) ≤
      x * y / (2 * (y - x)) * ((∫ t in x..y, f t / t ^ 2) +
        ∫ t in harmonicMirror a b y..harmonicMirror a b x, f t / t ^ 2) ∧
    x * y / (2 * (y - x)) * ((∫ t in x..y, f t / t ^ 2) +
        ∫ t in harmonicMirror a b y..harmonicMirror a b x, f t / t ^ 2) ≤
      1 / 2 * (f x + f (harmonicMirror a b x) + f y + f (harmonicMirror a b y)) *
        ∫ t in (0 : ℝ)..1, h t := by
  rw [symmHarmonicallyHConvexOn_iff, harmonicallyHConvexOn_iff] at hf
  have hab : a ≤ b := hx.1.trans hx.2
  have h0 : (0 : ℝ) ∉ Icc a b := hf.1
  have h0_xy : (0 : ℝ) ∉ Icc x y := fun hmem ↦ h0 ⟨hx.1.trans hmem.1, hmem.2.trans hy.2⟩
  set F : ℝ → ℝ := symmHarmonicTransform a b f
  have hFi_xy := (IntervalIntegrable.symmHarmonicTransform hab h0 hfi).mono_set
    ((uIcc_of_le hab).symm ▸ uIcc_subset_Icc hx hy)
  obtain ⟨hp_int, hp_val⟩ := unit_integral_eq_mul_div_sq hxy h0_xy hFi_xy
  set p : ℝ → ℝ := fun s ↦ x * y / (s * x + (1 - s) * y)
  have hq_int : IntervalIntegrable (fun s : ℝ ↦ F (p (1 - s))) volume 0 1 := by
    simpa only [sub_zero, sub_self] using (hp_int.comp_sub_left 1).symm
  have hq_val : (∫ s in (0 : ℝ)..1, F (p (1 - s))) = ∫ s in (0 : ℝ)..1, F (p s) := by
    simpa only [sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ F (p s)) 1 (a := (0 : ℝ)) (b := 1)
  obtain ⟨_, hx_ne, hy_ne, _, _⟩ := zero_notMem_Icc_dichotomy hxy.le h0_xy
  obtain ⟨hxy_sum_ne, hmir_mid⟩ := harmonicMirror_two_mul_div_add h0 hx hy
  have ht_half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlo_pt : ∀ s ∈ Icc (0 : ℝ) 1,
      1 / (2 * h (1 / 2)) * F (2 * x * y / (x + y)) ≤ (F (p s) + F (p (1 - s))) / 2 := by
    intro s hs
    obtain ⟨hp_den, hp_mem⟩ := hf.2.1 hx hy hs
    obtain ⟨hq_den, hq_mem⟩ := hf.2.1 hx hy ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
    have hp_ne : p s ≠ 0 := div_ne_zero (mul_ne_zero hx_ne hy_ne) hp_den
    have hq_ne : p (1 - s) ≠ 0 := div_ne_zero (mul_ne_zero hx_ne hy_ne) hq_den
    have hpq_mid : p s * p (1 - s) / ((1 / 2 : ℝ) * p s + (1 - 1 / 2) * p (1 - s)) =
        2 * x * y / (x + y) := by
      obtain ⟨hpq_den, _⟩ := hf.2.1 hp_mem hq_mem ht_half
      apply inv_injective
      rw [show (p s * p (1 - s) / ((1 / 2 : ℝ) * p s + (1 - 1 / 2) * p (1 - s)))⁻¹ =
            (1 / 2 : ℝ) * (p (1 - s))⁻¹ + (1 - 1 / 2) * (p s)⁻¹ by
          field_simp [hp_ne, hq_ne, hpq_den],
        show (p s)⁻¹ = s * y⁻¹ + (1 - s) * x⁻¹ by dsimp only [p]; field_simp [hx_ne, hy_ne, hp_den],
        show (p (1 - s))⁻¹ = (1 - s) * y⁻¹ + s * x⁻¹ by
          dsimp only [p]; rw [sub_sub_cancel]; field_simp [hx_ne, hy_ne, hq_den],
        show (2 * x * y / (x + y))⁻¹ = (x⁻¹ + y⁻¹) / 2 by
          field_simp [hx_ne, hy_ne, hxy_sum_ne]; ring]
      ring
    have hmid := hf.2.2 hp_mem hq_mem ht_half
    change F (p s * p (1 - s) / ((1 / 2 : ℝ) * p s + (1 - 1 / 2) * p (1 - s))) ≤
        h (1 / 2) * F (p (1 - s)) + h (1 - 1 / 2) * F (p s) at hmid
    rw [hpq_mid, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hmid
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
  have hlo_int := intervalIntegral.integral_mono_on zero_le_one
    intervalIntegrable_const ((hp_int.add hq_int).div_const 2) hlo_pt
  rw [intervalIntegral.integral_const, sub_zero, one_smul, intervalIntegral.integral_div,
    intervalIntegral.integral_add hp_int hq_int, hq_val] at hlo_int
  have hhi_sub : IntervalIntegrable (fun s : ℝ ↦ h (1 - s)) volume 0 1 := by
    simpa only [sub_zero, sub_self] using (hhi.comp_sub_left 1).symm
  have hhi_sub_val : (∫ s in (0 : ℝ)..1, h (1 - s)) = ∫ s in (0 : ℝ)..1, h s := by
    simpa only [sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left h 1 (a := (0 : ℝ)) (b := 1)
  have hup_int := intervalIntegral.integral_mono_on zero_le_one hp_int
    ((hhi.mul_const (F y)).add (hhi_sub.mul_const (F x))) fun s hs ↦ hf.2.2 hx hy hs
  rw [intervalIntegral.integral_add (hhi.mul_const (F y)) (hhi_sub.mul_const (F x)),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    hhi_sub_val] at hup_int
  have hf1_int := intervalIntegrable_div_sq_of_zero_notMem hxy.le h0_xy
    (hfi.mono_set ((uIcc_of_le hab).symm ▸ uIcc_subset_Icc hx hy))
  have hf2_int := intervalIntegrable_comp_harmonicMirror_div_sq h0 hx hy hfi
  have hmid_split : x * y / (y - x) * (∫ t in x..y, F t / t ^ 2) =
      x * y / (2 * (y - x)) * ((∫ t in x..y, f t / t ^ 2) +
        ∫ t in harmonicMirror a b y..harmonicMirror a b x, f t / t ^ 2) := by
    rw [show (fun t : ℝ ↦ F t / t ^ 2) =
        fun t : ℝ ↦ (2 : ℝ)⁻¹ * (f t / t ^ 2 + f (harmonicMirror a b t) / t ^ 2) by
      ext t; dsimp only [F]; rw [symmHarmonicTransform_real_apply]; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add hf1_int hf2_int,
      integral_comp_harmonicMirror_div_sq_subinterval h0 hx hy]
    field_simp [sub_ne_zero.mpr hxy.ne']
  have hlhs_eq : 1 / (2 * h (1 / 2)) * F (2 * x * y / (x + y)) = 1 / (4 * h (1 / 2)) *
      (f (2 * x * y / (x + y)) + f (2 * a * b * x * y / (2 * x * y * (a + b) - a * b * (x + y)))) :=
    by dsimp only [F]; rw [symmHarmonicTransform_real_apply, hmir_mid]; field_simp [hhalf.ne']; ring
  have hrhs_eq : (∫ s in (0 : ℝ)..1, h s) * F y + (∫ s in (0 : ℝ)..1, h s) * F x =
      1 / 2 * (f x + f (harmonicMirror a b x) + f y + f (harmonicMirror a b y)) *
        ∫ t in (0 : ℝ)..1, h t := by
    dsimp only [F]; rw [symmHarmonicTransform_real_apply, symmHarmonicTransform_real_apply]; ring
  refine ⟨?_, by rwa [hp_val, hmid_split, hrhs_eq] at hup_int⟩
  have h1 : 1 / (2 * h (1 / 2)) * F (2 * x * y / (x + y)) ≤ ∫ s in (0 : ℝ)..1, F (p s) := by
    linarith
  rwa [hlhs_eq, hp_val, hmid_split] at h1

/-- Subinterval Hermite–Hadamard double inequality for symmetrized harmonically $h$-convex
functions on `[a, b]`, valid for all `x, y ∈ [a, b]` with `x ≠ y`. -/
theorem SymmHarmonicallyHConvexOn.subinterval_hermiteHadamard_bounds {a b : ℝ} {h f : ℝ → ℝ}
    (hf : SymmHarmonicallyHConvexOn a b h f) (hhalf : 0 < h (1 / 2))
    (hhi : IntervalIntegrable h volume 0 1) (hfi : IntervalIntegrable f volume a b)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≠ y) :
    1 / (4 * h (1 / 2)) * (f (2 * x * y / (x + y)) +
        f (2 * a * b * x * y / (2 * x * y * (a + b) - a * b * (x + y)))) ≤
      x * y / (2 * (y - x)) * ((∫ t in x..y, f t / t ^ 2) +
        ∫ t in harmonicMirror a b y..harmonicMirror a b x, f t / t ^ 2) ∧
    x * y / (2 * (y - x)) * ((∫ t in x..y, f t / t ^ 2) +
        ∫ t in harmonicMirror a b y..harmonicMirror a b x, f t / t ^ 2) ≤
      1 / 2 * (f x + f (harmonicMirror a b x) + f y + f (harmonicMirror a b y)) *
        ∫ t in (0 : ℝ)..1, h t := by
  rcases hxy.lt_or_gt with hlt | hgt
  · exact subinterval_hermiteHadamard_bounds_of_lt hf hhalf hhi hfi hx hy hlt
  · have hswap := subinterval_hermiteHadamard_bounds_of_lt hf hhalf hhi hfi hy hx hgt
    have hmid : y * x / (2 * (x - y)) * ((∫ t in y..x, f t / t ^ 2) +
          ∫ t in harmonicMirror a b x..harmonicMirror a b y, f t / t ^ 2) =
        x * y / (2 * (y - x)) * ((∫ t in x..y, f t / t ^ 2) +
          ∫ t in harmonicMirror a b y..harmonicMirror a b x, f t / t ^ 2) := by
      rw [intervalIntegral.integral_symm x y,
        intervalIntegral.integral_symm (harmonicMirror a b y) (harmonicMirror a b x),
        show y - x = -(x - y) by ring]; field_simp [sub_ne_zero.mpr hgt.ne']; ring
    rwa [show 2 * y * x / (y + x) = 2 * x * y / (x + y) by ring,
      show 2 * a * b * y * x / (2 * y * x * (a + b) - a * b * (y + x)) =
        2 * a * b * x * y / (2 * x * y * (a + b) - a * b * (x + y)) by ring, hmid,
      show f y + f (harmonicMirror a b y) + f x + f (harmonicMirror a b x) =
        f x + f (harmonicMirror a b x) + f y + f (harmonicMirror a b y) by ring] at hswap

/-- Full-interval Hermite–Hadamard double inequality for `SymmHarmonicallyHConvexOn` (`a < b`). -/
theorem SymmHarmonicallyHConvexOn.hermiteHadamard_bounds {a b : ℝ} {h f : ℝ → ℝ}
    (hab : a < b) (hf : SymmHarmonicallyHConvexOn a b h f) (hhalf : 0 < h (1 / 2))
    (hhi : IntervalIntegrable h volume 0 1) (hfi : IntervalIntegrable f volume a b) :
    1 / (2 * h (1 / 2)) * f (2 * a * b / (a + b)) ≤ a * b / (b - a) * (∫ t in a..b, f t / t ^ 2) ∧
      a * b / (b - a) * (∫ t in a..b, f t / t ^ 2) ≤ (f a + f b) * ∫ t in (0 : ℝ)..1, h t := by
  obtain ⟨_, ha_ne, hb_ne, _, hab_sum_ne⟩ := zero_notMem_Icc_dichotomy hab.le hf.zero_notMem
  have hsub := hf.subinterval_hermiteHadamard_bounds hhalf hhi hfi
    ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.ne
  have hlhs : 1 / (4 * h (1 / 2)) * (f (2 * a * b / (a + b)) +
      f (2 * a * b * a * b / (2 * a * b * (a + b) - a * b * (a + b)))) =
      1 / (2 * h (1 / 2)) * f (2 * a * b / (a + b)) := by
    rw [show 2 * a * b * a * b / (2 * a * b * (a + b) - a * b * (a + b)) = 2 * a * b / (a + b) by
      rw [show 2 * a * b * (a + b) - a * b * (a + b) = a * b * (a + b) by ring]
      field_simp [ha_ne, hb_ne, hab_sum_ne]]; field_simp [hhalf.ne']; ring
  have hmid : a * b / (2 * (b - a)) * ((∫ t in a..b, f t / t ^ 2) +
      ∫ t in harmonicMirror a b b..harmonicMirror a b a, f t / t ^ 2) =
      a * b / (b - a) * (∫ t in a..b, f t / t ^ 2) := by
    rw [harmonicMirror_right ha_ne hb_ne, harmonicMirror_left ha_ne hb_ne]
    field_simp [sub_ne_zero.mpr hab.ne']; ring
  have hrhs : 1 / 2 * (f a + f (harmonicMirror a b a) + f b + f (harmonicMirror a b b)) =
      f a + f b := by rw [harmonicMirror_left ha_ne hb_ne, harmonicMirror_right ha_ne hb_ne]; ring
  rwa [hlhs, hmid, hrhs] at hsub

/-- Subinterval Hermite–Hadamard double inequality for `SymmHarmonicallyHConcaveOn`. -/
theorem SymmHarmonicallyHConcaveOn.subinterval_hermiteHadamard_bounds {a b : ℝ} {h f : ℝ → ℝ}
    (hf : SymmHarmonicallyHConcaveOn a b h f) (hhalf : 0 < h (1 / 2))
    (hhi : IntervalIntegrable h volume 0 1) (hfi : IntervalIntegrable f volume a b)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≠ y) :
    1 / 2 * (f x + f (harmonicMirror a b x) + f y + f (harmonicMirror a b y)) *
        (∫ t in (0 : ℝ)..1, h t) ≤
      x * y / (2 * (y - x)) * ((∫ t in x..y, f t / t ^ 2) +
        ∫ t in harmonicMirror a b y..harmonicMirror a b x, f t / t ^ 2) ∧
    x * y / (2 * (y - x)) * ((∫ t in x..y, f t / t ^ 2) +
        ∫ t in harmonicMirror a b y..harmonicMirror a b x, f t / t ^ 2) ≤
      1 / (4 * h (1 / 2)) * (f (2 * x * y / (x + y)) +
        f (2 * a * b * x * y / (2 * x * y * (a + b) - a * b * (x + y)))) := by
  have hneg := (symmHarmonicallyHConcaveOn_iff_neg.mp hf).subinterval_hermiteHadamard_bounds
    hhalf hhi hfi.neg hx hy hxy
  simp only [Pi.neg_apply, neg_div, intervalIntegral.integral_neg] at hneg
  exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩

/-- Full-interval Hermite–Hadamard double inequality for `SymmHarmonicallyHConcaveOn` (`a < b`). -/
theorem SymmHarmonicallyHConcaveOn.hermiteHadamard_bounds {a b : ℝ} {h f : ℝ → ℝ}
    (hab : a < b) (hf : SymmHarmonicallyHConcaveOn a b h f) (hhalf : 0 < h (1 / 2))
    (hhi : IntervalIntegrable h volume 0 1) (hfi : IntervalIntegrable f volume a b) :
    (f a + f b) * (∫ t in (0 : ℝ)..1, h t) ≤ a * b / (b - a) * (∫ t in a..b, f t / t ^ 2) ∧
      a * b / (b - a) * (∫ t in a..b, f t / t ^ 2) ≤
        1 / (2 * h (1 / 2)) * f (2 * a * b / (a + b)) := by
  have hneg := (symmHarmonicallyHConcaveOn_iff_neg.mp hf).hermiteHadamard_bounds
    hab hhalf hhi hfi.neg
  simp only [Pi.neg_apply, neg_div, intervalIntegral.integral_neg] at hneg
  exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩

/-! ### 4. Repaired Harmonic-Mirror Specializations, Integrated Refinements, and Counterexamples -/

private lemma harmonicMean_self_harmonicMirror {a b x : ℝ} (h0 : (0 : ℝ) ∉ Icc a b)
    (hx : x ∈ Icc a b) :
    2 * x * harmonicMirror a b x / (x + harmonicMirror a b x) = 2 * a * b / (a + b) := by
  obtain ⟨_, ha_ne, hb_ne, _, hab_sum_ne⟩ := zero_notMem_Icc_dichotomy (hx.1.trans hx.2) h0
  have hmx := harmonicMirror_mem_Icc h0 hx
  obtain ⟨hx_ne, _⟩ := harmonicMirror_denom_pos h0 hx
  obtain ⟨hmx_ne, _⟩ := harmonicMirror_denom_pos h0 hmx
  obtain ⟨hsum_ne, _⟩ := harmonicMirror_two_mul_div_add h0 hx hmx
  apply inv_injective
  rw [show (2 * x * harmonicMirror a b x / (x + harmonicMirror a b x))⁻¹ =
        (x⁻¹ + (harmonicMirror a b x)⁻¹) / 2 by field_simp [hx_ne, hmx_ne, hsum_ne]; ring,
    harmonicMirror_inv h0 hx,
    show (2 * a * b / (a + b))⁻¹ = (a⁻¹ + b⁻¹) / 2 by field_simp [ha_ne, hb_ne, hab_sum_ne]; ring]
  ring

/-- Pointwise harmonic-mirror specialization of the subinterval Hermite–Hadamard inequality at
`y = harmonicMirror a b x` for `x ∈ [a, b]` with `x ≠ 2 * a * b / (a + b)`. -/
theorem SymmHarmonicallyHConvexOn.mirror_subinterval_bounds {a b : ℝ} {h f : ℝ → ℝ}
    (hf : SymmHarmonicallyHConvexOn a b h f) (hhalf : 0 < h (1 / 2))
    (hhi : IntervalIntegrable h volume 0 1) (hfi : IntervalIntegrable f volume a b)
    {x : ℝ} (hx : x ∈ Icc a b) (hx_ne : x ≠ 2 * a * b / (a + b)) :
    1 / (2 * h (1 / 2)) * f (2 * a * b / (a + b)) ≤
      a * b * x / (2 * a * b - (a + b) * x) * (∫ t in x..harmonicMirror a b x, f t / t ^ 2) ∧
    a * b * x / (2 * a * b - (a + b) * x) * (∫ t in x..harmonicMirror a b x, f t / t ^ 2) ≤
      (f x + f (harmonicMirror a b x)) * ∫ t in (0 : ℝ)..1, h t := by
  have h0 : (0 : ℝ) ∉ Icc a b := hf.zero_notMem
  obtain ⟨_, ha_ne, hb_ne, _, hab_sum_ne⟩ := zero_notMem_Icc_dichotomy (hx.1.trans hx.2) h0
  set y : ℝ := harmonicMirror a b x; have hy : y ∈ Icc a b := harmonicMirror_mem_Icc h0 hx
  have hxy : x ≠ y := fun heq ↦ hx_ne ((harmonicMirror_eq_self_iff h0 hx).mp heq.symm)
  have hsub := hf.subinterval_hermiteHadamard_bounds hhalf hhi hfi hx hy hxy
  obtain ⟨_, hmir2⟩ := harmonicMirror_two_mul_div_add h0 hx hy
  have hlhs : 1 / (4 * h (1 / 2)) * (f (2 * x * y / (x + y)) +
      f (2 * a * b * x * y / (2 * x * y * (a + b) - a * b * (x + y)))) =
      1 / (2 * h (1 / 2)) * f (2 * a * b / (a + b)) := by
    rw [← hmir2, harmonicMean_self_harmonicMirror h0 hx,
      harmonicMirror_harmonicMean ha_ne hb_ne hab_sum_ne]; field_simp [hhalf.ne']; ring
  have hmy : harmonicMirror a b y = x := harmonicMirror_involutive h0 hx
  obtain ⟨hx0, _, hden_ne⟩ := harmonicMirror_denom_pos h0 hx
  have hcoeff : x * y / (y - x) = a * b * x / (2 * a * b - (a + b) * x) := by
    have hy_sub : y - x = x * (2 * a * b - (a + b) * x) / ((a + b) * x - a * b) := by
      dsimp only [y]; rw [harmonicMirror_apply]; apply mul_right_cancel₀ hden_ne
      rw [sub_mul, div_mul_cancel₀ _ hden_ne, div_mul_cancel₀ _ hden_ne]; ring
    have hxy_mul : x * y = a * b * x ^ 2 / ((a + b) * x - a * b) := by
      dsimp only [y]; rw [harmonicMirror_apply]; ring
    rw [hxy_mul, hy_sub, div_div_div_cancel_right₀ hden_ne,
      show a * b * x ^ 2 = x * (a * b * x) by ring, mul_div_mul_left _ _ hx0]
  have hyx_ne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hmid : x * y / (2 * (y - x)) * ((∫ t in x..y, f t / t ^ 2) +
      ∫ t in harmonicMirror a b y..harmonicMirror a b x, f t / t ^ 2) =
      a * b * x / (2 * a * b - (a + b) * x) * (∫ t in x..y, f t / t ^ 2) := by
    rw [hmy, show harmonicMirror a b x = y from rfl,
      show x * y / (2 * (y - x)) * ((∫ t in x..y, f t / t ^ 2) + ∫ t in x..y, f t / t ^ 2) =
        x * y / (y - x) * ∫ t in x..y, f t / t ^ 2 by field_simp [hyx_ne]; ring, hcoeff]
  have hrhs : 1 / 2 * (f x + f (harmonicMirror a b x) + f y + f (harmonicMirror a b y)) =
      f x + f y := by rw [hmy]; dsimp only [y]; ring
  rwa [hlhs, hmid, hrhs] at hsub

private lemma mirror_subinterval_integrable_and_integral_bounds {a b u v : ℝ} {h f : ℝ → ℝ}
    (hab : a < b) (hf : SymmHarmonicallyHConvexOn a b h f) (hhalf : 0 < h (1 / 2))
    (hhi : IntervalIntegrable h volume 0 1) (hfi : IntervalIntegrable f volume a b)
    (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b) (hm : ∀ x ∈ Ioo u v, x ≠ 2 * a * b / (a + b)) :
    IntervalIntegrable (fun x : ℝ ↦ a * b * x / (2 * a * b - (a + b) * x) *
        ∫ t in x..harmonicMirror a b x, f t / t ^ 2) volume u v ∧
      (∫ _ in u..v, (1 / (2 * h (1 / 2)) * f (2 * a * b / (a + b)))) ≤
        (∫ x in u..v, a * b * x / (2 * a * b - (a + b) * x) *
          ∫ t in x..harmonicMirror a b x, f t / t ^ 2) ∧
      (∫ x in u..v, a * b * x / (2 * a * b - (a + b) * x) *
          ∫ t in x..harmonicMirror a b x, f t / t ^ 2) ≤
        ∫ x in u..v, ((f x + f (harmonicMirror a b x)) * ∫ t in (0 : ℝ)..1, h t) := by
  have h0 : (0 : ℝ) ∉ Icc a b := hf.zero_notMem
  obtain ⟨_, _, _, _, hab_sum_ne⟩ := zero_notMem_Icc_dichotomy hab.le h0
  set g : ℝ → ℝ := fun t ↦ f t / t ^ 2
  set M : ℝ → ℝ := fun x ↦
    a * b * x / (2 * a * b - (a + b) * x) * ∫ t in x..harmonicMirror a b x, g t
  set L : ℝ → ℝ := fun _ ↦ 1 / (2 * h (1 / 2)) * f (2 * a * b / (a + b))
  set U : ℝ → ℝ := fun x ↦ (f x + f (harmonicMirror a b x)) * ∫ t in (0 : ℝ)..1, h t
  have hg_int : IntervalIntegrable g volume a b :=
    intervalIntegrable_div_sq_of_zero_notMem hab.le h0 hfi
  have hprim_cont : ContinuousOn (fun w : ℝ ↦ ∫ t in a..w, g t) (Icc a b) :=
    uIcc_of_le hab.le ▸ intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc
  have hmir_cont : ContinuousOn (harmonicMirror a b) (Icc a b) :=
    ContinuousOn.div (continuousOn_const.mul continuousOn_id)
      ((continuousOn_const.mul continuousOn_id).sub continuousOn_const)
      fun t ht ↦ (harmonicMirror_denom_pos h0 ht).2.2
  have hinner_cont : ContinuousOn (fun x : ℝ ↦ ∫ t in x..harmonicMirror a b x, g t) (Icc a b) := by
    refine ((hprim_cont.comp hmir_cont fun _ ht ↦ harmonicMirror_mem_Icc h0 ht).sub
      hprim_cont).congr fun x hx ↦ ?_
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hg_int.mono_set ((uIcc_of_le hab.le).symm ▸ uIcc_subset_Icc ⟨le_rfl, hab.le⟩ hx))
      (hg_int.mono_set ((uIcc_of_le hab.le).symm ▸
        uIcc_subset_Icc hx (harmonicMirror_mem_Icc h0 hx)))
    simp only [Pi.sub_apply, Function.comp_apply]; linarith
  have hsub_uv : Ioo u v ⊆ Icc a b := fun x hx ↦ ⟨hau.trans hx.1.le, hx.2.le.trans hvb⟩
  have hrat_cont : ContinuousOn (fun x : ℝ ↦ a * b * x / (2 * a * b - (a + b) * x)) (Ioo u v) :=
    ContinuousOn.div (continuousOn_const.mul continuousOn_id)
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun x hx hzero ↦
        hm x hx ((harmonicMean_sub_eq_zero_iff hab_sum_ne).mp (by linarith))
  have hM_meas : AEStronglyMeasurable M (volume.restrict (Ioo u v)) :=
    (hrat_cont.mul (hinner_cont.mono hsub_uv)).aestronglyMeasurable measurableSet_Ioo
  have hU_ab := (hfi.add ((intervalIntegrable_comp_harmonicMirror_iff hab.le h0).mpr hfi)).mul_const
    (∫ t in (0 : ℝ)..1, h t)
  have hU_int := hU_ab.mono_set ((uIcc_of_le hab.le).symm ▸
    uIcc_subset_Icc ⟨hau, huv.le.trans hvb⟩ ⟨hau.trans huv.le, hvb⟩)
  have hL_ioo : IntegrableOn L (Ioo u v) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le huv.le).mp intervalIntegrable_const
  have hU_ioo := (intervalIntegrable_iff_integrableOn_Ioo_of_le huv.le).mp hU_int
  have hpt : ∀ x ∈ Ioo u v, L x ≤ M x ∧ M x ≤ U x :=
    fun x hx ↦ hf.mirror_subinterval_bounds hhalf hhi hfi (hsub_uv hx) (hm x hx)
  have hM_ioo := integrableOn_of_sandwich measurableSet_Ioo hL_ioo hU_ioo hM_meas hpt
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le huv.le).mpr hM_ioo, ?_, ?_⟩
  · rw [intervalIntegral.integral_of_le huv.le, intervalIntegral.integral_of_le huv.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_on hL_ioo hM_ioo measurableSet_Ioo fun x hx ↦ (hpt x hx).1
  · rw [intervalIntegral.integral_of_le huv.le, intervalIntegral.integral_of_le huv.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_on hM_ioo hU_ioo measurableSet_Ioo fun x hx ↦ (hpt x hx).2

/-- Integrated harmonic-mirror double inequality on `[a, b]` (`a < b`, unhalved normalization). -/
theorem SymmHarmonicallyHConvexOn.integral_mirror_subinterval_bounds {a b : ℝ} {h f : ℝ → ℝ}
    (hab : a < b) (hf : SymmHarmonicallyHConvexOn a b h f) (hhalf : 0 < h (1 / 2))
    (hhi : IntervalIntegrable h volume 0 1) (hfi : IntervalIntegrable f volume a b) :
    1 / (2 * h (1 / 2)) * f (2 * a * b / (a + b)) ≤
      1 / (b - a) * (∫ x in a..b, a * b * x / (2 * a * b - (a + b) * x) *
        ∫ t in x..harmonicMirror a b x, f t / t ^ 2) ∧
    1 / (b - a) * (∫ x in a..b, a * b * x / (2 * a * b - (a + b) * x) *
        ∫ t in x..harmonicMirror a b x, f t / t ^ 2) ≤
      2 / (b - a) * (∫ x in a..b, symmHarmonicTransform a b f x) * ∫ t in (0 : ℝ)..1, h t := by
  have h0 : (0 : ℝ) ∉ Icc a b := hf.zero_notMem; set m : ℝ := 2 * a * b / (a + b)
  obtain ⟨ham, hmb⟩ := harmonicMean_mem_Ioo hab h0
  obtain ⟨hM_am, hlo_am, hhi_am⟩ := mirror_subinterval_integrable_and_integral_bounds
    hab hf hhalf hhi hfi le_rfl ham hmb.le fun _ hx ↦ hx.2.ne
  obtain ⟨hM_mb, hlo_mb, hhi_mb⟩ := mirror_subinterval_integrable_and_integral_bounds
    hab hf hhalf hhi hfi ham.le hmb le_rfl fun _ hx ↦ hx.1.ne'
  set L : ℝ → ℝ := fun _ ↦ 1 / (2 * h (1 / 2)) * f m
  set U : ℝ → ℝ := fun x ↦ (f x + f (harmonicMirror a b x)) * ∫ t in (0 : ℝ)..1, h t
  have hU_ab : IntervalIntegrable U volume a b :=
    (hfi.add ((intervalIntegrable_comp_harmonicMirror_iff hab.le h0).mpr hfi)).mul_const _
  have hL_adj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_const (μ := volume) (a := a) (b := m) (c := 1 / (2 * h (1 / 2)) * f m))
    (intervalIntegrable_const (μ := volume) (a := m) (b := b) (c := 1 / (2 * h (1 / 2)) * f m))
  have hM_adj := intervalIntegral.integral_add_adjacent_intervals hM_am hM_mb
  have hU_adj := intervalIntegral.integral_add_adjacent_intervals
    (hU_ab.mono_set ((uIcc_of_le hab.le).symm ▸ uIcc_subset_Icc ⟨le_rfl, hab.le⟩ ⟨ham.le, hmb.le⟩))
    (hU_ab.mono_set ((uIcc_of_le hab.le).symm ▸ uIcc_subset_Icc ⟨ham.le, hmb.le⟩ ⟨hab.le, le_rfl⟩))
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hL_val : 1 / (b - a) * (∫ x in a..b, L x) = 1 / (2 * h (1 / 2)) * f m := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hba_pos.ne']
  have hU_val : 1 / (b - a) * (∫ x in a..b, U x) =
      2 / (b - a) * (∫ x in a..b, symmHarmonicTransform a b f x) * ∫ t in (0 : ℝ)..1, h t := by
    rw [show U = fun x ↦ (2 * ∫ t in (0 : ℝ)..1, h t) * symmHarmonicTransform a b f x by
      ext x; dsimp only [U]; rw [symmHarmonicTransform_real_apply]; ring,
      intervalIntegral.integral_const_mul]; ring
  exact ⟨hL_val ▸ mul_le_mul_of_nonneg_left (by linarith) (by positivity),
    hU_val ▸ mul_le_mul_of_nonneg_left (by linarith) (by positivity)⟩

/-- Halved normalization of `SymmHarmonicallyHConvexOn.integral_mirror_subinterval_bounds`. -/
theorem SymmHarmonicallyHConvexOn.integral_mirror_subinterval_bounds_halved {a b : ℝ} {h f : ℝ → ℝ}
    (hab : a < b) (hf : SymmHarmonicallyHConvexOn a b h f) (hhalf : 0 < h (1 / 2))
    (hhi : IntervalIntegrable h volume 0 1) (hfi : IntervalIntegrable f volume a b) :
    1 / (4 * h (1 / 2)) * f (2 * a * b / (a + b)) ≤
      1 / (2 * (b - a)) * (∫ x in a..b, a * b * x / (2 * a * b - (a + b) * x) *
        ∫ t in x..harmonicMirror a b x, f t / t ^ 2) ∧
    1 / (2 * (b - a)) * (∫ x in a..b, a * b * x / (2 * a * b - (a + b) * x) *
        ∫ t in x..harmonicMirror a b x, f t / t ^ 2) ≤
      1 / (b - a) * (∫ x in a..b, symmHarmonicTransform a b f x) * ∫ t in (0 : ℝ)..1, h t := by
  obtain ⟨hlo, hhi_bd⟩ := hf.integral_mirror_subinterval_bounds hab hhalf hhi hfi
  have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  set I : ℝ := ∫ x in a..b, a * b * x / (2 * a * b - (a + b) * x) *
    ∫ t in x..harmonicMirror a b x, f t / t ^ 2
  rw [show 1 / (4 * h (1 / 2)) * f (2 * a * b / (a + b)) =
        (1 / 2) * (1 / (2 * h (1 / 2)) * f (2 * a * b / (a + b))) by field_simp [hhalf.ne']; ring,
    show 1 / (2 * (b - a)) * I = (1 / 2) * (1 / (b - a) * I) by field_simp [hba_ne],
    show 1 / (b - a) * (∫ x in a..b, symmHarmonicTransform a b f x) * (∫ t in (0 : ℝ)..1, h t) =
        (1 / 2) * (2 / (b - a) * (∫ x in a..b, symmHarmonicTransform a b f x) *
          ∫ t in (0 : ℝ)..1, h t) by ring]; exact ⟨by linarith, by linarith⟩

/-- Counterexample on `[1, 2]` with `h = id`, `f = 1`, `x = 1` refuting an extra `1 / 2` factor in
the pointwise (`1 ≤ 1 / 2`) and integrated (`1 / 2 ≤ 1 / 4`) harmonic-mirror bounds. -/
theorem exists_symmHarmonicallyHConvexOn_not_printed_h_mirror_bounds :
    ∃ (a b x : ℝ) (h f : ℝ → ℝ),
      0 < a ∧ a < b ∧ x ∈ Icc a b ∧ x ≠ (a + b) / 2 ∧ x ≠ 2 * a * b / (a + b) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ h t) ∧ 0 < h (1 / 2) ∧ (∀ t ∈ Icc a b, 0 ≤ f t) ∧
      SymmHarmonicallyHConvexOn a b h f ∧
      IntervalIntegrable h volume 0 1 ∧ IntervalIntegrable f volume a b ∧
      ¬ (1 / (2 * h (1 / 2)) * f (2 * a * b / (a + b)) ≤
          1 / 2 * (a * b * x / (2 * a * b - (a + b) * x)) *
            ∫ t in x..harmonicMirror a b x, f t / t ^ 2) ∧
      ¬ (1 / (4 * h (1 / 2)) * f (2 * a * b / (a + b)) ≤
          1 / (4 * (b - a)) * ∫ z in a..b, a * b * z / (2 * a * b - (a + b) * z) *
            ∫ t in z..harmonicMirror a b z, f t / t ^ 2) := by
  have h0 : (0 : ℝ) ∉ Icc (1 : ℝ) 2 := fun h ↦ by linarith [h.1]
  have hshc : SymmHarmonicallyHConvexOn 1 2 id (fun _ ↦ 1) :=
    symmHarmonicallyHConvexOn_id_iff.mpr (HarmonicallyConvexOn.symmHarmonicallyConvexOn
      (harmonicallyConvexOn_const_Icc zero_lt_one (by norm_num) 1))
  have hinner : ∀ z ∈ Icc (1 : ℝ) 2,
      (∫ t in z..harmonicMirror 1 2 z, (1 : ℝ) / t ^ 2) = (4 - 3 * z) / (2 * z) := fun z hz ↦ by
    have hmz := harmonicMirror_mem_Icc h0 hz
    have hder : ∀ t ∈ uIcc z (harmonicMirror 1 2 z),
        HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) * s⁻¹) ((1 : ℝ) / t ^ 2) t := fun t ht ↦ by
      have ht_ne : t ≠ 0 := (zero_lt_one.trans_le (uIcc_subset_Icc hz hmz ht).1).ne'
      convert (hasDerivAt_inv ht_ne).const_mul (-1 : ℝ) using 1; ring
    have hint_sub :=
      (intervalIntegrable_div_sq_of_zero_notMem (by norm_num) h0
        (intervalIntegrable_const (c := (1 : ℝ)))).mono_set
        ((uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)).symm ▸ uIcc_subset_Icc hz hmz)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_sub, harmonicMirror_inv h0 hz]
    field_simp [(zero_lt_one.trans_le hz.1).ne']; ring
  refine ⟨1, 2, 1, id, fun _ ↦ 1, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, fun _ ht ↦ ht.1, by norm_num, fun _ _ ↦ by norm_num, hshc,
    continuous_id.intervalIntegrable 0 1, intervalIntegrable_const,
    by rw [hinner 1 ⟨by norm_num, by norm_num⟩]; norm_num, ?_⟩
  have hae_one : ∀ᵐ z ∂volume, z ∈ Ioc (1 : ℝ) 2 → (1 : ℝ) * 2 * z / (2 * 1 * 2 - (1 + 2) * z) *
      (∫ t in z..harmonicMirror 1 2 z, (1 : ℝ) / t ^ 2) = 1 := by
    filter_upwards [Measure.ae_ne volume (4 / 3 : ℝ)] with z hz_ne hz
    rw [hinner z ⟨hz.1.le, hz.2⟩]; have hz0 : z ≠ 0 := (zero_lt_one.trans hz.1).ne'
    have hden_ne : (4 : ℝ) - 3 * z ≠ 0 := fun hzero ↦ hz_ne (by linarith)
    rw [show (2 : ℝ) * 1 * 2 - (1 + 2) * z = 4 - 3 * z by ring,
      show (1 : ℝ) * 2 * z = 2 * z by ring, div_mul_div_comm, mul_comm (2 * z),
      div_self (mul_ne_zero hden_ne (mul_ne_zero two_ne_zero hz0))]
  rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
    setIntegral_congr_ae measurableSet_Ioc hae_one]; simp; norm_num

/-! ### 5. Pointwise Bounds on the Symmetrical Harmonic Transform and Pythagorean Counterexample -/

private lemma harmonicEndpointWeight_mem_Icc {a b x : ℝ} (hab : a < b)
    (h0 : (0 : ℝ) ∉ Icc a b) (hx : x ∈ Icc a b) :
    b * (a - x) / (x * (a - b)) ∈ Icc (0 : ℝ) 1 ∧
      1 - b * (a - x) / (x * (a - b)) = a * (x - b) / (x * (a - b)) ∧
      a * b / (b * (a - x) / (x * (a - b)) * a +
        (1 - b * (a - x) / (x * (a - b))) * b) = x := by
  obtain ⟨hsign, ha_ne, hb_ne, _, _⟩ := zero_notMem_Icc_dichotomy hab.le h0
  obtain ⟨hx_ne, _⟩ := harmonicMirror_denom_pos h0 hx
  have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab.ne; have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hsub1 : 1 - b * (a - x) / (x * (a - b)) = a * (x - b) / (x * (a - b)) := by
    field_simp [hx_ne, hab_ne]; ring
  have hbx_pos : 0 < b / x := by
    rcases hsign with ha | hb
    · exact div_pos (ha.trans hab) (ha.trans_le hx.1)
    · exact div_pos_of_neg_of_neg hb (hx.2.trans_lt hb)
  have hax_pos : 0 < a / x := by
    rcases hsign with ha | hb
    · exact div_pos ha (ha.trans_le hx.1)
    · exact div_pos_of_neg_of_neg (hab.trans hb) (hx.2.trans_lt hb)
  have ht0 : 0 ≤ b * (a - x) / (x * (a - b)) := by
    rw [show b * (a - x) / (x * (a - b)) = (b / x) * ((x - a) / (b - a)) by
      field_simp [hx_ne, hab_ne, hba_pos.ne']; ring]
    exact mul_nonneg hbx_pos.le (div_nonneg (sub_nonneg.mpr hx.1) hba_pos.le)
  have ht1_nn : 0 ≤ a * (x - b) / (x * (a - b)) := by
    rw [show a * (x - b) / (x * (a - b)) = (a / x) * ((b - x) / (b - a)) by
      field_simp [hx_ne, hab_ne, hba_pos.ne']; ring]
    exact mul_nonneg hax_pos.le (div_nonneg (sub_nonneg.mpr hx.2) hba_pos.le)
  refine ⟨⟨ht0, by linarith [hsub1, ht1_nn]⟩, hsub1, ?_⟩
  rw [hsub1, show b * (a - x) / (x * (a - b)) * a + a * (x - b) / (x * (a - b)) * b =
      a * b / x by field_simp [hx_ne, hab_ne]; ring]; field_simp [ha_ne, hb_ne, hx_ne]

/-- Pointwise lower and upper bounds on `symmHarmonicTransform a b f x` for `x ∈ [a, b]`. -/
theorem SymmHarmonicallyHConvexOn.pointwise_bounds {a b : ℝ} {h f : ℝ → ℝ}
    (hab : a < b) (hf : SymmHarmonicallyHConvexOn a b h f) (hhalf : 0 < h (1 / 2))
    {x : ℝ} (hx : x ∈ Icc a b) :
    1 / (2 * h (1 / 2)) * f (2 * a * b / (a + b)) ≤ symmHarmonicTransform a b f x ∧
      symmHarmonicTransform a b f x ≤
        (h (b * (a - x) / (x * (a - b))) + h (a * (x - b) / (x * (a - b)))) *
          ((f a + f b) / 2) := by
  rw [symmHarmonicallyHConvexOn_iff, harmonicallyHConvexOn_iff] at hf
  have h0 : (0 : ℝ) ∉ Icc a b := hf.1
  obtain ⟨_, ha_ne, hb_ne, _, hab_sum_ne⟩ := zero_notMem_Icc_dichotomy hab.le h0; refine ⟨?_, ?_⟩
  · have hmid := hf.2.2 hx (harmonicMirror_mem_Icc h0 hx) (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
    have harg : x * harmonicMirror a b x /
        ((1 / 2 : ℝ) * x + (1 - 1 / 2) * harmonicMirror a b x) = 2 * a * b / (a + b) := by
      rw [show (1 / 2 : ℝ) * x + (1 - 1 / 2) * harmonicMirror a b x =
          (x + harmonicMirror a b x) / 2 by ring, div_div_eq_mul_div,
        show x * harmonicMirror a b x * 2 = 2 * x * harmonicMirror a b x by ring]
      exact harmonicMean_self_harmonicMirror h0 hx
    rw [harg, symmHarmonicTransform_harmonicMean ha_ne hb_ne hab_sum_ne,
      symmHarmonicTransform_harmonicMirror h0 hx, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hmid
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
  · obtain ⟨ht_mem, hsub1, hcomb⟩ := harmonicEndpointWeight_mem_Icc hab h0 hx
    have hup := hf.2.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ ht_mem
    rw [hcomb, hsub1, symmHarmonicTransform_left ha_ne hb_ne,
      symmHarmonicTransform_right ha_ne hb_ne] at hup; linarith

/-- Pointwise bounds on `symmHarmonicTransform a b f x` for `SymmHarmonicallyHConcaveOn`. -/
theorem SymmHarmonicallyHConcaveOn.pointwise_bounds {a b : ℝ} {h f : ℝ → ℝ}
    (hab : a < b) (hf : SymmHarmonicallyHConcaveOn a b h f) (hhalf : 0 < h (1 / 2))
    {x : ℝ} (hx : x ∈ Icc a b) :
    (h (b * (a - x) / (x * (a - b))) + h (a * (x - b) / (x * (a - b)))) * ((f a + f b) / 2) ≤
        symmHarmonicTransform a b f x ∧
      symmHarmonicTransform a b f x ≤ 1 / (2 * h (1 / 2)) * f (2 * a * b / (a + b)) := by
  have hneg := (symmHarmonicallyHConcaveOn_iff_neg.mp hf).pointwise_bounds hab hhalf hx
  simp only [symmHarmonicTransform_neg, Pi.neg_apply] at hneg
  exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩

private lemma sqrt_add_le_add_sqrt {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
  refine (Real.sqrt_le_left (by positivity)).mpr ?_
  calc u + v = Real.sqrt u ^ 2 + Real.sqrt v ^ 2 := by rw [Real.sq_sqrt hu, Real.sq_sqrt hv]
    _ ≤ (Real.sqrt u + Real.sqrt v) ^ 2 := by nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v]

private noncomputable def brecknerTestFun (x : ℝ) : ℝ :=
  1 / 2 * (Real.sqrt ((2 - x) / x) + Real.sqrt ((2 * x - 2) / x))

private lemma brecknerTestFun_props :
    brecknerTestFun 1 = 1 / 2 ∧ brecknerTestFun 2 = 1 / 2 ∧
      (∀ x ∈ Icc (1 : ℝ) 2, 0 ≤ brecknerTestFun x) ∧
      (∀ x ∈ Icc (1 : ℝ) 2, symmHarmonicTransform 1 2 brecknerTestFun x = brecknerTestFun x) ∧
      HarmonicallyHConvexOn (Icc (1 : ℝ) 2) Real.sqrt brecknerTestFun ∧
      SymmHarmonicallyHConvexOn 1 2 Real.sqrt brecknerTestFun := by
  have h0 : (0 : ℝ) ∉ Icc (1 : ℝ) 2 := fun h ↦ by linarith [h.1]
  have hf1 : brecknerTestFun 1 = 1 / 2 := by
    dsimp only [brecknerTestFun]; rw [show ((2 : ℝ) - 1) / 1 = 1 by norm_num,
      show (2 * (1 : ℝ) - 2) / 1 = 0 by norm_num, Real.sqrt_one, Real.sqrt_zero]; norm_num
  have hf2 : brecknerTestFun 2 = 1 / 2 := by
    dsimp only [brecknerTestFun]; rw [show ((2 : ℝ) - 2) / 2 = 0 by norm_num,
      show (2 * (2 : ℝ) - 2) / 2 = 1 by norm_num, Real.sqrt_zero, Real.sqrt_one]; norm_num
  have hnn : ∀ x ∈ Icc (1 : ℝ) 2, 0 ≤ brecknerTestFun x := fun _ _ ↦ by
    dsimp only [brecknerTestFun]; positivity
  have hmir_eq : ∀ x ∈ Icc (1 : ℝ) 2, brecknerTestFun (harmonicMirror 1 2 x) = brecknerTestFun x :=
    fun x hx ↦ by
    have hx_ne : x ≠ 0 := (zero_lt_one.trans_le hx.1).ne'
    have hmx_ne : harmonicMirror 1 2 x ≠ 0 :=
      (zero_lt_one.trans_le (harmonicMirror_mem_Icc h0 hx).1).ne'
    have hinv := harmonicMirror_inv h0 hx
    have h1 : (2 - harmonicMirror 1 2 x) / harmonicMirror 1 2 x = (2 * x - 2) / x := by
      rw [show (2 - harmonicMirror 1 2 x) / harmonicMirror 1 2 x =
        2 * (harmonicMirror 1 2 x)⁻¹ - 1 by field_simp [hmx_ne], hinv]; field_simp [hx_ne]; ring
    have h2 : (2 * harmonicMirror 1 2 x - 2) / harmonicMirror 1 2 x = (2 - x) / x := by
      rw [show (2 * harmonicMirror 1 2 x - 2) / harmonicMirror 1 2 x =
        2 - 2 * (harmonicMirror 1 2 x)⁻¹ by field_simp [hmx_ne], hinv]; field_simp [hx_ne]; ring
    dsimp only [brecknerTestFun]; rw [h1, h2, add_comm]
  have hsymm : ∀ x ∈ Icc (1 : ℝ) 2,
      symmHarmonicTransform 1 2 brecknerTestFun x = brecknerTestFun x := fun x hx ↦ by
    rw [symmHarmonicTransform_real_apply, hmir_eq x hx]; ring
  have hclosed := (harmonicallyConvexOn_const_Icc zero_lt_one (by norm_num : (1 : ℝ) ≤ 2) 1).2.1
  have hhconv : HarmonicallyHConvexOn (Icc (1 : ℝ) 2) Real.sqrt brecknerTestFun := by
    rw [harmonicallyHConvexOn_iff]
    refine ⟨h0, hclosed, fun x hx y hy t ht ↦ ?_⟩
    have hx_pos : 0 < x := zero_lt_one.trans_le hx.1
    have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
    obtain ⟨hden_ne, hz_mem⟩ := hclosed hx hy ht
    set z : ℝ := x * y / (t * x + (1 - t) * y)
    have hz_ne : z ≠ 0 := (zero_lt_one.trans_le hz_mem.1).ne'
    have hz_inv : z⁻¹ = t * y⁻¹ + (1 - t) * x⁻¹ := by
      dsimp only [z]; field_simp [hx_pos.ne', hy_pos.ne', hden_ne]
    have ha_id : (2 - z) / z = t * ((2 - y) / y) + (1 - t) * ((2 - x) / x) := by
      rw [show (2 - z) / z = 2 * z⁻¹ - 1 by field_simp [hz_ne], hz_inv]
      field_simp [hx_pos.ne', hy_pos.ne']; ring
    have hb_id : (2 * z - 2) / z = t * ((2 * y - 2) / y) + (1 - t) * ((2 * x - 2) / x) := by
      rw [show (2 * z - 2) / z = 2 - 2 * z⁻¹ by field_simp [hz_ne], hz_inv]
      field_simp [hx_pos.ne', hy_pos.ne']; ring
    have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hsq1 : Real.sqrt ((2 - z) / z) ≤
        Real.sqrt t * Real.sqrt ((2 - y) / y) + Real.sqrt (1 - t) * Real.sqrt ((2 - x) / x) := by
      rw [ha_id, ← Real.sqrt_mul ht.1, ← Real.sqrt_mul h1t_nn]
      exact sqrt_add_le_add_sqrt (mul_nonneg ht.1 (div_nonneg (sub_nonneg.mpr hy.2) hy_pos.le))
        (mul_nonneg h1t_nn (div_nonneg (sub_nonneg.mpr hx.2) hx_pos.le))
    have hsq2 : Real.sqrt ((2 * z - 2) / z) ≤
        Real.sqrt t * Real.sqrt ((2 * y - 2) / y) +
          Real.sqrt (1 - t) * Real.sqrt ((2 * x - 2) / x) := by
      rw [hb_id, ← Real.sqrt_mul ht.1, ← Real.sqrt_mul h1t_nn]
      exact sqrt_add_le_add_sqrt (mul_nonneg ht.1 (div_nonneg (by linarith [hy.1]) hy_pos.le))
        (mul_nonneg h1t_nn (div_nonneg (by linarith [hx.1]) hx_pos.le))
    dsimp only [brecknerTestFun]; linarith
  exact ⟨hf1, hf2, hnn, hsymm, hhconv, hhconv.symmHarmonicallyHConvexOn⟩

/-- Counterexample on `[a, b] = [1, 2]` with `h = Real.sqrt` and `x = 25 / 17` refuting omission of
`h` on `b * (a - x) / (x * (a - b))` in the pointwise upper bound (`7 / 10 > 31 / 50`). -/
theorem exists_symmHarmonicallyHConvexOn_not_printed_h_pointwise_upper :
    ∃ (a b x : ℝ) (h f : ℝ → ℝ),
      0 < a ∧ a < b ∧ x ∈ Icc a b ∧ (∀ t, 0 ≤ h t) ∧ h ≠ 0 ∧ 0 < h (1 / 2) ∧
      IntervalIntegrable h volume 0 1 ∧ (∀ t ∈ Icc a b, 0 ≤ f t) ∧
      SymmHarmonicallyHConvexOn a b h f ∧
      ¬ (symmHarmonicTransform a b f x ≤
          (b * (a - x) / (x * (a - b)) + h (a * (x - b) / (x * (a - b)))) * ((f a + f b) / 2)) := by
  obtain ⟨hf1, hf2, hnn, hsymm, _, hshc⟩ := brecknerTestFun_props
  refine ⟨1, 2, 25 / 17, Real.sqrt, brecknerTestFun, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, Real.sqrt_nonneg,
    fun hzero ↦ by have h1 := congrFun hzero 1; simp at h1, by positivity,
    Real.continuous_sqrt.intervalIntegrable 0 1, hnn, hshc, ?_⟩
  rw [hsymm (25 / 17) ⟨by norm_num, by norm_num⟩]
  have hfx : brecknerTestFun (25 / 17) = 7 / 10 := by
    dsimp only [brecknerTestFun]
    rw [show ((2 : ℝ) - 25 / 17) / (25 / 17) = (3 / 5 : ℝ) ^ 2 by norm_num,
      show (2 * (25 / 17 : ℝ) - 2) / (25 / 17) = (4 / 5 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]; norm_num
  rw [hfx, hf1, hf2,
    show (1 : ℝ) * (25 / 17 - 2) / ((25 / 17) * (1 - 2)) = (3 / 5 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]; norm_num

/-! ### 6. Weighted Integral Bounds (Two-Weight Form, Jacobian Form, and Counterexample) -/

/-- Two-weight Fejér-type integral double inequality for symmetrized harmonically $h$-convex
functions on `[a, b]` (`a < b`), with automatic integrability of the middle weighted sum. -/
theorem SymmHarmonicallyHConvexOn.weighted_integral_bounds_two_weights {a b : ℝ} {h f w : ℝ → ℝ}
    (hab : a < b) (hf : SymmHarmonicallyHConvexOn a b h f) (hhalf : 0 < h (1 / 2))
    (hfi : IntervalIntegrable f volume a b) (hw0 : ∀ t ∈ Icc a b, 0 ≤ w t)
    (hwi : IntervalIntegrable w volume a b)
    (hwh₁ : IntervalIntegrable (fun t ↦ h (b * (a - t) / (t * (a - b))) * w t) volume a b)
    (hwh₂ : IntervalIntegrable (fun t ↦ h (a * (t - b) / (t * (a - b))) * w t) volume a b) :
    1 / (2 * h (1 / 2)) * f (2 * a * b / (a + b)) * (∫ t in a..b, w t) ≤
      1 / 2 * (∫ t in a..b, w t * (f t + f (harmonicMirror a b t))) ∧
    1 / 2 * (∫ t in a..b, w t * (f t + f (harmonicMirror a b t))) ≤
      (f a + f b) / 2 * ∫ t in a..b,
        (h (b * (a - t) / (t * (a - b))) + h (a * (t - b) / (t * (a - b)))) * w t := by
  have h0 : (0 : ℝ) ∉ Icc a b := hf.zero_notMem
  set M : ℝ → ℝ := fun t ↦ w t * (f t + f (harmonicMirror a b t))
  set L : ℝ → ℝ := fun t ↦ 1 / h (1 / 2) * f (2 * a * b / (a + b)) * w t
  set U : ℝ → ℝ := fun t ↦
    (f a + f b) * ((h (b * (a - t) / (t * (a - b))) + h (a * (t - b) / (t * (a - b)))) * w t)
  have hfm_int := (intervalIntegrable_comp_harmonicMirror_iff hab.le h0).mpr hfi
  have hw_ioo := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hwi
  have hfsum_ioo := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp (hfi.add hfm_int)
  have hL_int : IntervalIntegrable L volume a b :=
    hwi.const_mul (1 / h (1 / 2) * f (2 * a * b / (a + b)))
  have hU_int : IntervalIntegrable U volume a b :=
    ((hwh₁.add hwh₂).congr fun t _ ↦ by ring).const_mul (f a + f b)
  have hpt : ∀ t ∈ Icc a b, L t ≤ M t ∧ M t ≤ U t := by
    intro t ht
    obtain ⟨hlo, hup⟩ := hf.pointwise_bounds hab hhalf ht
    rw [symmHarmonicTransform_real_apply] at hlo hup
    have hwt : 0 ≤ w t := hw0 t ht
    have hlo2 : 1 / h (1 / 2) * f (2 * a * b / (a + b)) ≤ f t + f (harmonicMirror a b t) := by
      have h2 : 2 * (1 / (2 * h (1 / 2)) * f (2 * a * b / (a + b))) ≤
          f t + f (harmonicMirror a b t) := by linarith
      rwa [show 2 * (1 / (2 * h (1 / 2)) * f (2 * a * b / (a + b))) =
          1 / h (1 / 2) * f (2 * a * b / (a + b)) by field_simp [hhalf.ne']] at h2
    have hup2 : f t + f (harmonicMirror a b t) ≤
        (f a + f b) * (h (b * (a - t) / (t * (a - b))) + h (a * (t - b) / (t * (a - b)))) := by
      linarith
    exact ⟨by simpa only [L, M, mul_comm (w t)] using mul_le_mul_of_nonneg_right hlo2 hwt,
      by simpa only [M, U, mul_comm (w t), mul_assoc] using mul_le_mul_of_nonneg_left hup2 hwt⟩
  have hM_int : IntervalIntegrable M volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr
      (integrableOn_of_sandwich measurableSet_Ioo
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hL_int)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hU_int)
        (hw_ioo.aestronglyMeasurable.mul hfsum_ioo.aestronglyMeasurable)
        fun t ht ↦ hpt t ⟨ht.1.le, ht.2.le⟩)
  have hlo_int := intervalIntegral.integral_mono_on hab.le hL_int hM_int fun t ht ↦ (hpt t ht).1
  have hup_int := intervalIntegral.integral_mono_on hab.le hM_int hU_int fun t ht ↦ (hpt t ht).2
  rw [intervalIntegral.integral_const_mul] at hlo_int hup_int
  refine ⟨?_, by linarith⟩
  rw [show 1 / (2 * h (1 / 2)) * f (2 * a * b / (a + b)) * (∫ t in a..b, w t) =
      1 / 2 * (1 / h (1 / 2) * f (2 * a * b / (a + b)) * ∫ t in a..b, w t) by
    field_simp [hhalf.ne']]; linarith

/-- Jacobian-corrected single-weight Fejér-type integral double inequality for symmetrized
harmonically $h$-convex functions on `[a, b]` (`a < b`). -/
theorem SymmHarmonicallyHConvexOn.weighted_integral_bounds {a b : ℝ} {h f w : ℝ → ℝ}
    (hab : a < b) (hf : SymmHarmonicallyHConvexOn a b h f) (hhalf : 0 < h (1 / 2))
    (hfi : IntervalIntegrable f volume a b) (hw0 : ∀ t ∈ Icc a b, 0 ≤ w t)
    (hwi : IntervalIntegrable w volume a b)
    (hwh₁ : IntervalIntegrable (fun t ↦ h (b * (a - t) / (t * (a - b))) * w t) volume a b)
    (hwh₂ : IntervalIntegrable (fun t ↦ h (a * (t - b) / (t * (a - b))) * w t) volume a b) :
    1 / (2 * h (1 / 2)) * f (2 * a * b / (a + b)) * (∫ t in a..b, w t) ≤
      1 / 2 * (∫ t in a..b, w t * (f t + f (harmonicMirror a b t))) ∧
    1 / 2 * (∫ t in a..b, w t * (f t + f (harmonicMirror a b t))) ≤
      (f a + f b) / 2 * ∫ t in a..b, h (b * (a - t) / (t * (a - b))) *
        (w t + a ^ 2 * b ^ 2 / ((a + b) * t - a * b) ^ 2 * w (harmonicMirror a b t)) := by
  have h0 : (0 : ℝ) ∉ Icc a b := hf.zero_notMem
  obtain ⟨_, ha_ne, hb_ne, _, _⟩ := zero_notMem_Icc_dichotomy hab.le h0
  have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab.ne
  obtain ⟨hlo, hup⟩ := hf.weighted_integral_bounds_two_weights hab hhalf hfi hw0 hwi hwh₁ hwh₂
  refine ⟨hlo, ?_⟩
  set g : ℝ → ℝ := fun t ↦ h (a * (t - b) / (t * (a - b))) * w t
  have hg_jac_int := (intervalIntegrable_comp_harmonicMirror_mul_deriv_iff hab.le h0).mpr hwh₂
  have hmir_arg : ∀ s ∈ Icc a b,
      a * (harmonicMirror a b s - b) / (harmonicMirror a b s * (a - b)) =
        b * (a - s) / (s * (a - b)) := by
    intro s hs
    obtain ⟨hs_ne, _⟩ := harmonicMirror_denom_pos h0 hs
    obtain ⟨hms_ne, _⟩ := harmonicMirror_denom_pos h0 (harmonicMirror_mem_Icc h0 hs)
    rw [show a * (harmonicMirror a b s - b) / (harmonicMirror a b s * (a - b)) =
        a * (1 - b * (harmonicMirror a b s)⁻¹) / (a - b) by field_simp [hms_ne, hab_ne],
      harmonicMirror_inv h0 hs]
    field_simp [ha_ne, hb_ne, hs_ne, hab_ne]; ring
  have hg_congr : EqOn
      (fun s : ℝ ↦ h (b * (a - s) / (s * (a - b))) *
        (a ^ 2 * b ^ 2 / ((a + b) * s - a * b) ^ 2 * w (harmonicMirror a b s)))
      (fun s : ℝ ↦ g (harmonicMirror a b s) * (a ^ 2 * b ^ 2 / ((a + b) * s - a * b) ^ 2))
      (uIcc a b) := by
    rw [uIcc_of_le hab.le]; intro s hs; dsimp only [g]; rw [hmir_arg s hs]; ring
  have hwh₂_trans_int := hg_jac_int.congr fun s hs ↦ (hg_congr (uIoc_subset_uIcc hs)).symm
  have hwh₂_val : (∫ t in a..b, g t) =
      ∫ s in a..b, h (b * (a - s) / (s * (a - b))) *
        (a ^ 2 * b ^ 2 / ((a + b) * s - a * b) ^ 2 * w (harmonicMirror a b s)) := by
    rw [← integral_comp_harmonicMirror_mul_deriv hab.le h0,
      intervalIntegral.integral_congr hg_congr]
  have hsplit : (∫ t in a..b,
      (h (b * (a - t) / (t * (a - b))) + h (a * (t - b) / (t * (a - b)))) * w t) =
      ∫ t in a..b, h (b * (a - t) / (t * (a - b))) *
        (w t + a ^ 2 * b ^ 2 / ((a + b) * t - a * b) ^ 2 * w (harmonicMirror a b t)) := by
    rw [show (fun t ↦ (h (b * (a - t) / (t * (a - b))) + h (a * (t - b) / (t * (a - b)))) * w t) =
        fun t ↦ h (b * (a - t) / (t * (a - b))) * w t + g t by ext t; dsimp only [g]; ring,
      intervalIntegral.integral_add hwh₁ hwh₂, hwh₂_val,
      show (fun t ↦ h (b * (a - t) / (t * (a - b))) *
          (w t + a ^ 2 * b ^ 2 / ((a + b) * t - a * b) ^ 2 * w (harmonicMirror a b t))) =
        fun t ↦ h (b * (a - t) / (t * (a - b))) * w t +
          h (b * (a - t) / (t * (a - b))) *
            (a ^ 2 * b ^ 2 / ((a + b) * t - a * b) ^ 2 * w (harmonicMirror a b t)) by ext t; ring,
      intervalIntegral.integral_add hwh₁ hwh₂_trans_int]
  rwa [hsplit] at hup

private lemma intervalIntegrable_endpointWeight_comp {a b : ℝ} {k : ℝ → ℝ}
    (hab : a < b) (h0 : (0 : ℝ) ∉ Icc a b) (hki : IntervalIntegrable k volume 0 1) :
    IntervalIntegrable (fun t : ℝ ↦ k (b * (a - t) / (t * (a - b)))) volume a b := by
  obtain ⟨_, ha_ne, hb_ne, hab_pos, _⟩ := zero_notMem_Icc_dichotomy hab.le h0
  have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab.ne
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  set φ : ℝ → ℝ := fun t ↦ b * (a - t) / (t * (a - b))
  set φ' : ℝ → ℝ := fun t ↦ a * b / ((b - a) * t ^ 2)
  have hφ_cont : ContinuousOn φ (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact ContinuousOn.div (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      (continuousOn_id.mul continuousOn_const) fun t ht ↦
        mul_ne_zero (harmonicMirror_denom_pos h0 ht).1 hab_ne
  have hφ_der : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt φ (φ' t) t := by
    rw [min_eq_left hab.le, max_eq_right hab.le]
    intro t ht
    have ht_ne : t ≠ 0 := (harmonicMirror_denom_pos h0 ⟨ht.1.le, ht.2.le⟩).1
    have hfun : EqOn (fun s : ℝ ↦ (a * b / (a - b)) * s⁻¹ - b / (a - b)) φ (Ioo a b) :=
      fun s hs ↦ by
        have hs_ne : s ≠ 0 := (harmonicMirror_denom_pos h0 ⟨hs.1.le, hs.2.le⟩).1
        dsimp only [φ]; field_simp [hs_ne, hab_ne]
    have hd1 := ((hasDerivAt_inv ht_ne).const_mul (a * b / (a - b))).sub_const (b / (a - b))
    have hd2 : HasDerivAt φ ((a * b / (a - b)) * -(t ^ 2)⁻¹) t :=
      hd1.congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun _ hs ↦ (hfun hs).symm)
    convert hd2 using 1
    dsimp only [φ']; rw [show a - b = -(b - a) by ring]; field_simp [hba_pos.ne', ht_ne]
  have hφ'_nn : ∀ t ∈ Ioo (min a b) (max a b), 0 ≤ φ' t := fun _ _ ↦
    div_nonneg hab_pos.le (mul_nonneg hba_pos.le (sq_nonneg _))
  have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (g := k) hφ_cont hφ_der hφ'_nn
  rw [show φ a = 0 by dsimp only [φ]; simp,
    show φ b = 1 by dsimp only [φ]; field_simp [hb_ne, hab_ne]] at hiff
  have hinv_cont : ContinuousOn (fun t : ℝ ↦ (b - a) * t ^ 2 / (a * b)) (uIcc a b) :=
    (continuousOn_const.mul (continuousOn_id.pow 2)).div_const (a * b)
  refine ((hiff.mpr hki).continuousOn_mul hinv_cont).congr fun t ht ↦ ?_
  rw [uIoc_of_le hab.le] at ht
  have ht_ne : t ≠ 0 := (harmonicMirror_denom_pos h0 ⟨ht.1.le, ht.2⟩).1
  simp only [Function.comp_apply, φ', φ]
  field_simp [ha_ne, hb_ne, hba_pos.ne', ht_ne]

/-- Automatic product-integrability version of `SymmHarmonicallyHConvexOn.weighted_integral_bounds`
when `w` is bounded above on `[a, b]` and `h` is interval integrable on `0..1`. -/
theorem SymmHarmonicallyHConvexOn.weighted_integral_bounds_of_bddAbove {a b : ℝ} {h f w : ℝ → ℝ}
    (hab : a < b) (hf : SymmHarmonicallyHConvexOn a b h f) (hhalf : 0 < h (1 / 2))
    (hhi : IntervalIntegrable h volume 0 1) (hfi : IntervalIntegrable f volume a b)
    (hw0 : ∀ t ∈ Icc a b, 0 ≤ w t) (hbdd : BddAbove (w '' Icc a b))
    (hwi : IntervalIntegrable w volume a b) :
    1 / (2 * h (1 / 2)) * f (2 * a * b / (a + b)) * (∫ t in a..b, w t) ≤
      1 / 2 * (∫ t in a..b, w t * (f t + f (harmonicMirror a b t))) ∧
    1 / 2 * (∫ t in a..b, w t * (f t + f (harmonicMirror a b t))) ≤
      (f a + f b) / 2 * ∫ t in a..b, h (b * (a - t) / (t * (a - b))) *
        (w t + a ^ 2 * b ^ 2 / ((a + b) * t - a * b) ^ 2 * w (harmonicMirror a b t)) := by
  have h0 : (0 : ℝ) ∉ Icc a b := hf.zero_notMem
  obtain ⟨C, hC⟩ := hbdd
  set M : ℝ := max C 0
  have hw_le : ∀ t ∈ Icc a b, ‖w t‖ ≤ M := fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hw0 t ht)]
    exact (hC ⟨t, ht, rfl⟩).trans (le_max_left C 0)
  have hw_ioo := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hwi
  have mul_w_int : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume a b →
      IntervalIntegrable (fun t ↦ g t * w t) volume a b := fun hgi ↦ by
    have hg_ioo := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hgi
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr
      ((hg_ioo.norm.const_mul M).mono'
        (hg_ioo.aestronglyMeasurable.mul hw_ioo.aestronglyMeasurable) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hw_le t ⟨ht.1.le, ht.2.le⟩) (norm_nonneg _)
  have hk₁ := intervalIntegrable_endpointWeight_comp hab h0 hhi
  have hhi_sub : IntervalIntegrable (fun s ↦ h (1 - s)) volume 0 1 := by
    simpa only [sub_zero, sub_self] using (hhi.comp_sub_left 1).symm
  have hk₂ : IntervalIntegrable (fun t ↦ h (a * (t - b) / (t * (a - b)))) volume a b :=
    (intervalIntegrable_endpointWeight_comp hab h0 hhi_sub).congr fun t ht ↦ by
      rw [uIoc_of_le hab.le] at ht
      exact congrArg h (harmonicEndpointWeight_mem_Icc hab h0 ⟨ht.1.le, ht.2⟩).2.1
  exact hf.weighted_integral_bounds hab hhalf hfi hw0 hwi (mul_w_int hk₁) (mul_w_int hk₂)

/-- Jacobian-corrected single-weight Fejér-type integral double inequality for symmetrized
harmonically $h$-concave functions on `[a, b]` (`a < b`, reversed inequalities). -/
theorem SymmHarmonicallyHConcaveOn.weighted_integral_bounds {a b : ℝ} {h f w : ℝ → ℝ}
    (hab : a < b) (hf : SymmHarmonicallyHConcaveOn a b h f) (hhalf : 0 < h (1 / 2))
    (hfi : IntervalIntegrable f volume a b) (hw0 : ∀ t ∈ Icc a b, 0 ≤ w t)
    (hwi : IntervalIntegrable w volume a b)
    (hwh₁ : IntervalIntegrable (fun t ↦ h (b * (a - t) / (t * (a - b))) * w t) volume a b)
    (hwh₂ : IntervalIntegrable (fun t ↦ h (a * (t - b) / (t * (a - b))) * w t) volume a b) :
    (f a + f b) / 2 * (∫ t in a..b, h (b * (a - t) / (t * (a - b))) *
        (w t + a ^ 2 * b ^ 2 / ((a + b) * t - a * b) ^ 2 * w (harmonicMirror a b t))) ≤
      1 / 2 * (∫ t in a..b, w t * (f t + f (harmonicMirror a b t))) ∧
    1 / 2 * (∫ t in a..b, w t * (f t + f (harmonicMirror a b t))) ≤
      1 / (2 * h (1 / 2)) * f (2 * a * b / (a + b)) * (∫ t in a..b, w t) := by
  have hneg := (symmHarmonicallyHConcaveOn_iff_neg.mp hf).weighted_integral_bounds
    hab hhalf hfi.neg hw0 hwi hwh₁ hwh₂
  have hmid : (∫ t in a..b, w t * ((-f) t + (-f) (harmonicMirror a b t))) =
      -∫ t in a..b, w t * (f t + f (harmonicMirror a b t)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp only [Pi.neg_apply]; ring
  rw [hmid] at hneg; simp only [Pi.neg_apply] at hneg
  exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩

/-- Smooth polynomial counterexample on `[a, b] = [1, 30]` with `h = id`, `f = 1`, and
`w(t) = t * (t - 1) ^ 2` refuting omission of the Jacobian factor in the single-weight upper
bound. -/
theorem exists_symmHarmonicallyHConvexOn_not_printed_weighted_upper :
    ∃ (a b : ℝ) (h f w : ℝ → ℝ),
      0 < a ∧ a < b ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ h t) ∧ 0 < h (1 / 2) ∧
      (∀ t ∈ Icc a b, 0 ≤ f t) ∧ SymmHarmonicallyHConvexOn a b h f ∧
      IntervalIntegrable h volume 0 1 ∧ IntervalIntegrable f volume a b ∧
      (∀ t ∈ Icc a b, 0 ≤ w t) ∧ Continuous w ∧ IntervalIntegrable w volume a b ∧
      ¬ (1 / 2 * (∫ t in a..b, w t * (f t + f (harmonicMirror a b t))) ≤
          (f a + f b) / 2 * ∫ t in a..b,
            h (b * (a - t) / (t * (a - b))) * (w t + w (harmonicMirror a b t))) := by
  let w : ℝ → ℝ := fun t ↦ t * (t - 1) ^ 2
  have hw_cont : Continuous w := continuous_id.mul ((continuous_id.sub continuous_const).pow 2)
  have hshc : SymmHarmonicallyHConvexOn 1 30 id (fun _ ↦ 1) :=
    symmHarmonicallyHConvexOn_id_iff.mpr (HarmonicallyConvexOn.symmHarmonicallyConvexOn
      (harmonicallyConvexOn_const_Icc zero_lt_one (by norm_num) 1))
  refine ⟨1, 30, id, fun _ ↦ 1, w, by norm_num, by norm_num, fun _ ht ↦ ht.1, by norm_num,
    fun _ _ ↦ by norm_num, hshc, continuous_id.intervalIntegrable 0 1, intervalIntegrable_const,
    fun t ht ↦ mul_nonneg (zero_le_one.trans ht.1) (sq_nonneg _), hw_cont,
    hw_cont.intervalIntegrable 1 30, ?_⟩
  have hmid_val : 1 / 2 * (∫ t in (1 : ℝ)..30, w t * ((1 : ℝ) + 1)) = 2219399 / 12 := by
    have hder : ∀ t ∈ uIcc (1 : ℝ) 30,
        HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 4 / 4 + (s - 1) ^ 3 / 3) (t * (t - 1) ^ 2) t := by
      intro t _
      have hd1 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
      convert ((hd1.pow 4).div_const 4).add ((hd1.pow 3).div_const 3) using 1; ring
    rw [show (fun t : ℝ ↦ w t * ((1 : ℝ) + 1)) = fun t ↦ 2 * (t * (t - 1) ^ 2) by
        ext t; dsimp only [w]; ring,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hw_cont.intervalIntegrable 1 30)]
    norm_num
  set g₁ : ℝ → ℝ := fun t ↦ (30 / 29 : ℝ) * (t - 1) ^ 3
  set g₂ : ℝ → ℝ := fun t ↦ (900 / 29 : ℝ) * (t - 1) * (30 - t) ^ 2 / (31 * t - 30) ^ 3
  have hg₁_int : IntervalIntegrable g₁ volume 1 30 :=
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 3)).intervalIntegrable 1 30
  have hg₂_int : IntervalIntegrable g₂ volume 1 30 :=
    (ContinuousOn.div
      ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).mul
        ((continuousOn_const.sub continuousOn_id).pow 2))
      (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).pow 3)
      fun t ht ↦ pow_ne_zero 3 (by simp only [Pi.sub_apply, Pi.mul_apply, id_eq]; linarith [ht.1])
    ).intervalIntegrable_of_Icc (by norm_num)
  have hrhs_congr : EqOn
      (fun t : ℝ ↦ id (30 * (1 - t) / (t * (1 - 30))) * (w t + w (harmonicMirror 1 30 t)))
      (fun t : ℝ ↦ g₁ t + g₂ t) (uIcc (1 : ℝ) 30) := by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 30)]
    intro t ht
    have ht_ne : t ≠ 0 := (zero_lt_one.trans_le ht.1).ne'
    let d : ℝ := 31 * t - 30
    have hd_ne : d ≠ 0 := by dsimp only [d]; linarith [ht.1]
    have hmir_val : harmonicMirror 1 30 t = 30 * t / d := by
      rw [harmonicMirror_apply]; congr 1 <;> [ring; (dsimp only [d]; ring)]
    have hmir_sub : harmonicMirror 1 30 t - 1 = (30 - t) / d := by
      rw [hmir_val]; apply mul_right_cancel₀ hd_ne
      rw [sub_mul, div_mul_cancel₀ _ hd_ne, one_mul, div_mul_cancel₀ _ hd_ne]; dsimp only [d]; ring
    have hw_mir : w (harmonicMirror 1 30 t) = 30 * t * (30 - t) ^ 2 / d ^ 3 := by
      dsimp only [w]
      rw [hmir_sub, hmir_val, div_pow, div_mul_div_comm, show d * d ^ 2 = d ^ 3 by ring]
    have h1 : 30 * (1 - t) / (t * (1 - 30)) * w t = g₁ t := by
      dsimp only [w, g₁]; field_simp [ht_ne]; ring
    have h2 : 30 * (1 - t) / (t * (1 - 30)) * w (harmonicMirror 1 30 t) = g₂ t := by
      rw [hw_mir]; change 30 * (1 - t) / (t * (1 - 30)) * (30 * t * (30 - t) ^ 2 / d ^ 3) =
        (900 / 29 : ℝ) * (t - 1) * (30 - t) ^ 2 / d ^ 3
      field_simp [ht_ne, hd_ne]; ring
    simp only [id_eq, mul_add, h1, h2]
  have hg₁_val : (∫ t in (1 : ℝ)..30, g₁ t) = 365835 / 2 := by
    have hder : ∀ t ∈ uIcc (1 : ℝ) 30,
        HasDerivAt (fun s : ℝ ↦ (30 / 29 : ℝ) * ((s - 1) ^ 4 / 4)) (g₁ t) t := fun t _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
      convert ((hd1.pow 4).div_const 4).const_mul (30 / 29 : ℝ) using 1
      dsimp only [g₁]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hg₁_int]; norm_num
  have hsub12 : uIcc (1 : ℝ) 2 ⊆ uIcc 1 30 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact fun _ hx ↦ ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hsub230 : uIcc (2 : ℝ) 30 ⊆ uIcc 1 30 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact fun _ hx ↦ ⟨(by norm_num : (1 : ℝ) ≤ 2).trans hx.1, hx.2⟩
  have hg₂_12 : (∫ t in (1 : ℝ)..2, g₂ t) ≤ 26100 / 31 := by
    have hbd := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2)
      (hg₂_int.mono_set hsub12) (intervalIntegrable_const (c := (26100 / 31 : ℝ))) fun t ht ↦ by
        dsimp only [g₂]
        have hden_pos : 0 < 31 * t - 30 := by linarith [ht.1]
        rw [div_le_iff₀ (pow_pos hden_pos 3)]
        have hmul1 := mul_le_mul (show t - 1 ≤ (1 / 31 : ℝ) * (31 * t - 30) by linarith)
          (show (30 - t) ^ 2 ≤ (29 : ℝ) ^ 2 by nlinarith [ht.1, ht.2]) (sq_nonneg _) (by positivity)
        have hmul2 : (31 * t - 30) ≤ (31 * t - 30) ^ 3 := by
          nlinarith [hden_pos, show (1 : ℝ) ≤ (31 * t - 30) ^ 2 by nlinarith [ht.1]]
        nlinarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbd; linarith
  have hg₂_230 : (∫ t in (2 : ℝ)..30, g₂ t) ≤ 28 * (756900 / 32768) := by
    have hbd := intervalIntegral.integral_mono_on (by norm_num : (2 : ℝ) ≤ 30)
      (hg₂_int.mono_set hsub230) (intervalIntegrable_const (c := (756900 / 32768 : ℝ)))
      fun t ht ↦ by
        dsimp only [g₂]
        have hden_ge : (32 : ℝ) ≤ 31 * t - 30 := by linarith [ht.1]
        have hden_pos : 0 < 31 * t - 30 := by linarith [hden_ge]
        rw [div_le_iff₀ (pow_pos hden_pos 3)]
        have hnum_le := mul_le_mul (show t - 1 ≤ 29 by linarith [ht.2])
          (show (30 - t) ^ 2 ≤ (29 : ℝ) ^ 2 by nlinarith [ht.1, ht.2]) (sq_nonneg _) (by norm_num)
        have hden_pow := mul_le_mul hden_ge
          (show (32 : ℝ) ^ 2 ≤ (31 * t - 30) ^ 2 by nlinarith [hden_ge]) (by norm_num) hden_pos.le
        nlinarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbd; linarith
  have hg₂_split := (intervalIntegral.integral_add_adjacent_intervals
    (hg₂_int.mono_set hsub12) (hg₂_int.mono_set hsub230)).symm
  rw [hmid_val, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, one_mul,
    intervalIntegral.integral_congr hrhs_congr,
    intervalIntegral.integral_add hg₁_int hg₂_int, hg₁_val, hg₂_split]; linarith

/-! ### 7. Joint Non-Degenerate Intended-Domain Witness -/

/-- Joint intended-domain witness on `[1, 2]` with Breckner weight `h = Real.sqrt`, asymmetric
function `f(x) = 1 + 1 / 2 * (sqrt ((2 - x) / x) + sqrt ((2 * x - 2) / x))` plus cubic
antisymmetric perturbation `1 / 4 * (x⁻¹ - 3 / 4) ^ 3`, and smooth weight `w(t) = t`: satisfies all
positivity, integrability, and symmetrized harmonic $h$-convexity hypotheses while being neither
harmonically convex nor symmetrized harmonically convex on `[1, 2]`. -/
theorem exists_nonHarmonicallyConvex_joint_witness_section4 :
    ∃ h f w : ℝ → ℝ,
      0 < h (1 / 2) ∧ SymmHarmonicallyHConvexOn 1 2 h f ∧
      ¬ SymmHarmonicallyConvexOn 1 2 f ∧ ¬ HarmonicallyConvexOn (Icc 1 2) f ∧
      (∀ x ∈ Icc 1 2, 0 ≤ f x) ∧ IntervalIntegrable h volume 0 1 ∧
      IntervalIntegrable f volume 1 2 ∧ (∀ t ∈ Icc 1 2, 0 ≤ w t) ∧
      BddAbove (w '' Icc 1 2) ∧ IntervalIntegrable w volume 1 2 := by
  obtain ⟨hf1, hf2, hnn₀, hsymm₀, hhconv₀, _⟩ := brecknerTestFun_props
  rw [harmonicallyHConvexOn_iff] at hhconv₀
  let f : ℝ → ℝ := fun x ↦ 1 + brecknerTestFun x + 1 / 4 * (x⁻¹ - 3 / 4) ^ 3
  have h0 : (0 : ℝ) ∉ Icc (1 : ℝ) 2 := fun h ↦ by linarith [h.1]
  have hsymm_f : ∀ x ∈ Icc (1 : ℝ) 2, symmHarmonicTransform 1 2 f x = 1 + brecknerTestFun x := by
    intro x hx
    have hcube : ((harmonicMirror 1 2 x)⁻¹ - 3 / 4) ^ 3 = -((x⁻¹ - 3 / 4) ^ 3) := by
      rw [harmonicMirror_inv h0 hx, show (1 : ℝ)⁻¹ + 2⁻¹ - x⁻¹ - 3 / 4 = -(x⁻¹ - 3 / 4) by ring]
      ring
    have hmir_f0 : brecknerTestFun (harmonicMirror 1 2 x) = brecknerTestFun x := by
      have h := hsymm₀ x hx; rw [symmHarmonicTransform_real_apply] at h; linarith
    rw [symmHarmonicTransform_real_apply]; dsimp only [f]; rw [hmir_f0, hcube]; ring
  have hf_shc : SymmHarmonicallyHConvexOn 1 2 Real.sqrt f := by
    rw [symmHarmonicallyHConvexOn_iff, harmonicallyHConvexOn_iff]
    refine ⟨h0, hhconv₀.2.1, fun x hx y hy t ht ↦ ?_⟩
    obtain ⟨_, hz_mem⟩ := hhconv₀.2.1 hx hy ht
    rw [hsymm_f _ hz_mem, hsymm_f y hy, hsymm_f x hx]
    linarith [hhconv₀.2.2 hx hy ht, self_le_sqrt_of_mem_Icc ht,
      self_le_sqrt_of_mem_Icc ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩]
  have hnot_symm : ¬ SymmHarmonicallyConvexOn 1 2 f := by
    intro hconv; rw [symmHarmonicallyConvexOn_iff] at hconv
    have hhm := hconv.harmonicMean_le (show (1 : ℝ) ∈ Icc 1 2 by norm_num)
      (show (2 : ℝ) ∈ Icc 1 2 by norm_num)
    rw [show (2 : ℝ) * 1 * 2 / (1 + 2) = 4 / 3 by norm_num,
      hsymm_f (4 / 3) ⟨by norm_num, by norm_num⟩,
      hsymm_f 1 ⟨by norm_num, by norm_num⟩, hsymm_f 2 ⟨by norm_num, by norm_num⟩] at hhm
    have hf43 : brecknerTestFun (4 / 3) = Real.sqrt (1 / 2) := by
      dsimp only [brecknerTestFun]
      rw [show ((2 : ℝ) - 4 / 3) / (4 / 3) = 1 / 2 by norm_num,
        show (2 * (4 / 3 : ℝ) - 2) / (4 / 3) = 1 / 2 by norm_num]; ring
    rw [hf1, hf2, hf43] at hhm
    have hsq : (1 / 2 : ℝ) ≤ (1 / 2) ^ 2 :=
      (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.trans_le
        (sq_le_sq' (by linarith [Real.sqrt_nonneg (1 / 2)]) (by linarith))
    norm_num at hsq
  have hf_cont : ContinuousOn f (Icc (1 : ℝ) 2) := by
    have hne : ∀ x ∈ Icc (1 : ℝ) 2, x ≠ 0 := fun x hx ↦ (zero_lt_one.trans_le hx.1).ne'
    have hc1 : ContinuousOn (fun x : ℝ ↦ Real.sqrt ((2 - x) / x)) (Icc (1 : ℝ) 2) :=
      Real.continuous_sqrt.comp_continuousOn
        ((continuousOn_const.sub continuousOn_id).div continuousOn_id hne)
    have hc2 : ContinuousOn (fun x : ℝ ↦ Real.sqrt ((2 * x - 2) / x)) (Icc (1 : ℝ) 2) :=
      Real.continuous_sqrt.comp_continuousOn
        (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).div continuousOn_id hne)
    have hc3 : ContinuousOn (fun x : ℝ ↦ 1 / 4 * (x⁻¹ - 3 / 4) ^ 3) (Icc (1 : ℝ) 2) :=
      continuousOn_const.mul (((continuousOn_inv₀.mono hne).sub continuousOn_const).pow 3)
    exact (continuousOn_const.add (continuousOn_const.mul (hc1.add hc2))).add hc3
  exact ⟨Real.sqrt, f, id, by positivity, hf_shc, hnot_symm,
    fun hhc ↦ hnot_symm (HarmonicallyConvexOn.symmHarmonicallyConvexOn hhc),
    fun x hx ↦ by dsimp only [f]; linarith [hnn₀ x hx, cube_anti_nonneg_on_Icc hx],
    Real.continuous_sqrt.intervalIntegrable 0 1, hf_cont.intervalIntegrable_of_Icc (by norm_num),
    fun _ ht ↦ zero_le_one.trans ht.1, ⟨2, by rintro _ ⟨t, ht, rfl⟩; exact ht.2⟩,
    continuous_id.intervalIntegrable 1 2⟩

end Papers.arxiv_1711_08051
