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

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pointwise Bounds, Subinterval Refinements, and Product Hermite–Hadamard Inequalities

This module formalizes the pointwise and extremal bounds for the symmetrical harmonic transform,
the subinterval Hermite–Hadamard inequalities and harmonic-mirror refinements, and the bilinear
product Hermite–Hadamard inequalities for a harmonically convex (or concave) function paired with
a symmetrized harmonically convex (or concave) function from Sections 2 and 3 of
Wu–Ali–Baloch–Haq (`arXiv:1711.08051v1`). All declarations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Pointwise and extremal bounds for `symmHarmonicTransform`:
  `SymmHarmonicallyConvexOn.pointwise_bounds`, `SymmHarmonicallyConcaveOn.pointwise_bounds`,
  `SymmHarmonicallyConvexOn.isLeast_symmHarmonicTransform`,
  `SymmHarmonicallyConvexOn.isGreatest_symmHarmonicTransform`,
  `SymmHarmonicallyConvexOn.sInf_symmHarmonicTransform`,
  `SymmHarmonicallyConvexOn.sSup_symmHarmonicTransform`,
  `SymmHarmonicallyConcaveOn.isGreatest_symmHarmonicTransform`,
  `SymmHarmonicallyConcaveOn.isLeast_symmHarmonicTransform`,
  `SymmHarmonicallyConcaveOn.sSup_symmHarmonicTransform`,
  `SymmHarmonicallyConcaveOn.sInf_symmHarmonicTransform`.
- Subinterval Hermite–Hadamard inequalities and harmonic-mirror specializations:
  `SymmHarmonicallyConvexOn.subinterval_hermiteHadamard_bounds`,
  `SymmHarmonicallyConcaveOn.subinterval_hermiteHadamard_bounds`,
  `exists_symmHarmonicallyConvexOn_not_printed_subinterval_bound`,
  `SymmHarmonicallyConvexOn.hermiteHadamard_bounds_of_subinterval`,
  `harmonicMirror_ne_self_iff`,
  `SymmHarmonicallyConvexOn.mirror_subinterval_bounds`,
  `SymmHarmonicallyConcaveOn.mirror_subinterval_bounds`,
  `SymmHarmonicallyConvexOn.intervalIntegrable_mirror_subinterval`,
  `SymmHarmonicallyConvexOn.integral_mirror_subinterval_bounds`,
  `SymmHarmonicallyConcaveOn.integral_mirror_subinterval_bounds`,
  `exists_symmHarmonicallyConvexOn_not_printed_mirror_bounds`,
  `HarmonicallyConvexOn.subinterval_symmetrized_bounds`,
  `HarmonicallyConcaveOn.subinterval_symmetrized_bounds`,
  `exists_harmonicallyConvexOn_not_printed_subinterval_bound`.
- Product Hermite–Hadamard inequalities and joint intended-domain witnesses:
  `SymmHarmonicallyConvexOn.intervalIntegrable_mul_div_sq`,
  `hermiteHadamard_product_lower_of_symmHarmonicallyConvexOn`,
  `hermiteHadamard_product_upper_of_symmHarmonicallyConvexOn`,
  `hermiteHadamard_product_bounds_of_symmHarmonicallyConvexOn`,
  `hermiteHadamard_product_lower_of_symmHarmonicallyConcaveOn`,
  `hermiteHadamard_product_upper_of_symmHarmonicallyConcaveOn`,
  `hermiteHadamard_product_bounds_of_symmHarmonicallyConcaveOn`,
  `exists_symmHarmonicallyConvexOn_not_printed_product_upper`,
  `exists_nonHarmonicallyConvex_joint_witness_sections2_3`.

## Source correspondence

- `IABBRAAH.tex`, Section 2 (lines 143–233):
  - Theorem 2, Eq. (2.6) (lines 143–164):
    `SymmHarmonicallyConvexOn.pointwise_bounds`, `SymmHarmonicallyConcaveOn.pointwise_bounds`.
  - Remark 1 (lines 165–170):
    `SymmHarmonicallyConvexOn.isLeast_symmHarmonicTransform`,
    `SymmHarmonicallyConvexOn.isGreatest_symmHarmonicTransform`,
    `SymmHarmonicallyConvexOn.sInf_symmHarmonicTransform`,
    `SymmHarmonicallyConvexOn.sSup_symmHarmonicTransform`.
  - Theorem 3, Eq. (2.7) (lines 187–214):
    `SymmHarmonicallyConvexOn.subinterval_hermiteHadamard_bounds`,
    `SymmHarmonicallyConcaveOn.subinterval_hermiteHadamard_bounds`,
    `exists_symmHarmonicallyConvexOn_not_printed_subinterval_bound`.
  - Remark 2 (lines 215–225):
    `SymmHarmonicallyConvexOn.hermiteHadamard_bounds_of_subinterval`,
    `SymmHarmonicallyConvexOn.mirror_subinterval_bounds`,
    `SymmHarmonicallyConvexOn.integral_mirror_subinterval_bounds`,
    `exists_symmHarmonicallyConvexOn_not_printed_mirror_bounds`.
  - Remark 3 (lines 227–233):
    `HarmonicallyConvexOn.subinterval_symmetrized_bounds`,
    `HarmonicallyConcaveOn.subinterval_symmetrized_bounds`,
    `exists_harmonicallyConvexOn_not_printed_subinterval_bound`.
- `IABBRAAH.tex`, Section 3 (lines 234–335):
  - Theorem 4, Eq. (3.1) and Eq. (3.2) (lines 236–335):
    `hermiteHadamard_product_lower_of_symmHarmonicallyConvexOn`,
    `hermiteHadamard_product_upper_of_symmHarmonicallyConvexOn`,
    `hermiteHadamard_product_bounds_of_symmHarmonicallyConvexOn`,
    `hermiteHadamard_product_bounds_of_symmHarmonicallyConcaveOn`,
    `exists_symmHarmonicallyConvexOn_not_printed_product_upper`.

## Formalization notes

- `IABBRAAH.tex`, Theorem 3, Eq. (2.7), line 190 (`arXiv:1711.08051v1`): The middle integral
  expression carries an extra factor of `1 / 2` before the second integral
  `∫_{aby/((a+b)y - ab)}^{abx/((a+b)x - ab)} f(t)/t^2 dt`. As shown in lines 208–209 of the proof,
  both integrals carry coefficient `1 / 2` inside `∫_x^y f^˘(t)/t^2 dt`; factoring `1 / 2` into
  `xy / (2(y - x))` leaves unit weight on both integrals
  (`SymmHarmonicallyConvexOn.subinterval_hermiteHadamard_bounds`). For `f = 1` on `[1, 2]` at
  `x = 1, y = 2`, the printed middle expression evaluates to `3 / 4 < 1`
  (`exists_symmHarmonicallyConvexOn_not_printed_subinterval_bound`).
- `IABBRAAH.tex`, Remark 2, lines 216–224 (`arXiv:1711.08051v1`): (1) Line 216 cites Eq. (2.6)
  where Theorem 1's Hermite–Hadamard double inequality (Eq. (2.4)) is recovered (`x = a, y = b`).
  (2) Lines 218 and 222 inherit an extra factor of `1 / 2` before `abx / (2ab - (a + b)x)` and
  `1 / (b - a)`, respectively; for `f = 1` on `[1, 2]`, both printed middle terms evaluate to
  `1 / 2 < 1`. (3) Line 219 excludes `x = (a + b) / 2`, whereas `y = abx / ((a + b)x - ab)`
  coincides with `x` (and `2ab - (a + b)x = 0`) precisely at the harmonic midpoint
  `x = 2ab / (a + b)` (`SymmHarmonicallyConvexOn.mirror_subinterval_bounds`,
  `SymmHarmonicallyConvexOn.integral_mirror_subinterval_bounds`,
  `exists_symmHarmonicallyConvexOn_not_printed_mirror_bounds`).
- `IABBRAAH.tex`, Remark 3, line 230 (`arXiv:1711.08051v1`): Propagates the extra `1 / 2` factor on
  the second integral from Theorem 3 (`HarmonicallyConvexOn.subinterval_symmetrized_bounds`,
  `exists_harmonicallyConvexOn_not_printed_subinterval_bound`).
- `IABBRAAH.tex`, Theorem 4, Eq. (3.2), lines 245 and 332 (`arXiv:1711.08051v1`): The first term on
  the right-hand side prints `f(2ab / (a + b)) * (ab / (b - a)) ∫_a^b f(t)/t^2 dt` instead of
  `((g(a) + g(b)) / 2) * (ab / (b - a)) ∫_a^b f(t)/t^2 dt` (established in lines 301–311 of the
  proof; note also the intermediate typo `f(ab / (2(a + b)))` in lines 321–328). For `f = 1` and
  `g = 2` on `[1, 2]`, the left-hand side is `2` while the printed right-hand side is `1`
  (`hermiteHadamard_product_upper_of_symmHarmonicallyConvexOn`,
  `exists_symmHarmonicallyConvexOn_not_printed_product_upper`). See `README.md`
  (`## Formalization Notes`).
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_1711_08051

/-! ### 1. Pointwise and Extremal Bounds for the Symmetrical Harmonic Transform -/

section PointwiseAndExtrema

private lemma harmonicMean_harmonicMirror {a b x : ℝ} (h0 : (0 : ℝ) ∉ Icc a b)
    (hx : x ∈ Icc a b) :
    2 * x * harmonicMirror a b x / (x + harmonicMirror a b x) = 2 * a * b / (a + b) := by
  obtain ⟨_, _, _, _, hab_ne⟩ := zero_notMem_Icc_dichotomy (hx.1.trans hx.2) h0
  obtain ⟨hx_ne, _, hden_ne⟩ := harmonicMirror_denom_pos h0 hx
  have hsum : x + harmonicMirror a b x = (a + b) * x ^ 2 / ((a + b) * x - a * b) := by
    rw [harmonicMirror_apply, eq_div_iff hden_ne, add_mul, div_mul_cancel₀ _ hden_ne]
    ring
  have hnum : 2 * x * harmonicMirror a b x = 2 * a * b * x ^ 2 / ((a + b) * x - a * b) := by
    rw [harmonicMirror_apply]; ring
  rw [hnum, hsum, div_div_div_cancel_right₀ hden_ne]
  field_simp [hx_ne, hab_ne]

/-- Pointwise bounds for the symmetrical harmonic transform: if `f` is symmetrized harmonically
convex on `[a, b]`, then for every `x ∈ [a, b]`,
`f (2 * a * b / (a + b)) ≤ symmHarmonicTransform a b f x ≤ (f a + f b) / 2`. -/
theorem SymmHarmonicallyConvexOn.pointwise_bounds {a b : ℝ} {f : ℝ → ℝ}
    (hf : SymmHarmonicallyConvexOn a b f) {x : ℝ} (hx : x ∈ Icc a b) :
    f (2 * a * b / (a + b)) ≤ symmHarmonicTransform a b f x ∧
      symmHarmonicTransform a b f x ≤ (f a + f b) / 2 := by
  have hab : a ≤ b := hx.1.trans hx.2
  have h0 : (0 : ℝ) ∉ Icc a b := hf.zero_notMem
  obtain ⟨_, ha_ne, hb_ne, _, hab_ne⟩ := zero_notMem_Icc_dichotomy hab h0
  have hf' : HarmonicallyConvexOn (Icc a b) (symmHarmonicTransform a b f) :=
    symmHarmonicallyConvexOn_iff.mp hf
  have hlo : f (2 * a * b / (a + b)) ≤ symmHarmonicTransform a b f x := by
    have hmid := hf'.harmonicMean_le hx (harmonicMirror_mem_Icc h0 hx)
    rw [harmonicMean_harmonicMirror h0 hx, symmHarmonicTransform_harmonicMean ha_ne hb_ne hab_ne,
      symmHarmonicTransform_harmonicMirror h0 hx] at hmid
    linarith
  have hhi : symmHarmonicTransform a b f x ≤ (f a + f b) / 2 := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · obtain rfl : x = a := le_antisymm hx.2 hx.1
      rw [symmHarmonicTransform_left ha_ne ha_ne]
    · have hbd := (harmonicallyConvexOn_bounds hlt.le hf' hx).2
      rwa [symmHarmonicTransform_left ha_ne hb_ne, symmHarmonicTransform_right ha_ne hb_ne,
        max_self] at hbd
  exact ⟨hlo, hhi⟩

/-- Pointwise bounds for the symmetrical harmonic transform of a symmetrized harmonically concave
function: for every `x ∈ [a, b]`,
`(f a + f b) / 2 ≤ symmHarmonicTransform a b f x ≤ f (2 * a * b / (a + b))`. -/
theorem SymmHarmonicallyConcaveOn.pointwise_bounds {a b : ℝ} {f : ℝ → ℝ}
    (hf : SymmHarmonicallyConcaveOn a b f) {x : ℝ} (hx : x ∈ Icc a b) :
    (f a + f b) / 2 ≤ symmHarmonicTransform a b f x ∧
      symmHarmonicTransform a b f x ≤ f (2 * a * b / (a + b)) := by
  have hneg := (symmHarmonicallyConcaveOn_iff_neg.mp hf).pointwise_bounds hx
  simp only [symmHarmonicTransform_neg, Pi.neg_apply] at hneg
  exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩

/-- When `a ≤ b` and `f` is symmetrized harmonically convex on `[a, b]`, `f (2 * a * b / (a + b))`
is the least element of the image `symmHarmonicTransform a b f '' Set.Icc a b`. -/
theorem SymmHarmonicallyConvexOn.isLeast_symmHarmonicTransform {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : SymmHarmonicallyConvexOn a b f) :
    IsLeast (symmHarmonicTransform a b f '' Icc a b) (f (2 * a * b / (a + b))) := by
  have h0 : (0 : ℝ) ∉ Icc a b := hf.zero_notMem
  obtain ⟨_, ha_ne, hb_ne, _, hab_ne⟩ := zero_notMem_Icc_dichotomy hab h0
  refine ⟨⟨2 * a * b / (a + b), harmonicMean_mem_Icc hab h0,
    symmHarmonicTransform_harmonicMean ha_ne hb_ne hab_ne f⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hf.pointwise_bounds hx).1

/-- When `a ≤ b` and `f` is symmetrized harmonically convex on `[a, b]`, `(f a + f b) / 2` is the
greatest element of the image `symmHarmonicTransform a b f '' Set.Icc a b`. -/
theorem SymmHarmonicallyConvexOn.isGreatest_symmHarmonicTransform {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : SymmHarmonicallyConvexOn a b f) :
    IsGreatest (symmHarmonicTransform a b f '' Icc a b) ((f a + f b) / 2) := by
  obtain ⟨_, ha_ne, hb_ne, _, _⟩ := zero_notMem_Icc_dichotomy hab hf.zero_notMem
  refine ⟨⟨a, ⟨le_rfl, hab⟩, symmHarmonicTransform_left ha_ne hb_ne f⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hf.pointwise_bounds hx).2

/-- Infimum of `symmHarmonicTransform a b f` over `[a, b]` for a symmetrized harmonically convex
function (`a ≤ b`). -/
theorem SymmHarmonicallyConvexOn.sInf_symmHarmonicTransform {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : SymmHarmonicallyConvexOn a b f) :
    sInf (symmHarmonicTransform a b f '' Icc a b) =
        symmHarmonicTransform a b f (2 * a * b / (a + b)) ∧
      symmHarmonicTransform a b f (2 * a * b / (a + b)) = f (2 * a * b / (a + b)) := by
  obtain ⟨_, ha_ne, hb_ne, _, hab_ne⟩ := zero_notMem_Icc_dichotomy hab hf.zero_notMem
  have hm := symmHarmonicTransform_harmonicMean ha_ne hb_ne hab_ne f
  exact ⟨(hf.isLeast_symmHarmonicTransform hab).csInf_eq.trans hm.symm, hm⟩

/-- Supremum of `symmHarmonicTransform a b f` over `[a, b]` for a symmetrized harmonically convex
function (`a ≤ b`). -/
theorem SymmHarmonicallyConvexOn.sSup_symmHarmonicTransform {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : SymmHarmonicallyConvexOn a b f) :
    sSup (symmHarmonicTransform a b f '' Icc a b) = symmHarmonicTransform a b f a ∧
      symmHarmonicTransform a b f a = symmHarmonicTransform a b f b ∧
      symmHarmonicTransform a b f b = (f a + f b) / 2 := by
  obtain ⟨_, ha_ne, hb_ne, _, _⟩ := zero_notMem_Icc_dichotomy hab hf.zero_notMem
  have hla := symmHarmonicTransform_left ha_ne hb_ne f
  have hrb := symmHarmonicTransform_right ha_ne hb_ne f
  exact ⟨(hf.isGreatest_symmHarmonicTransform hab).csSup_eq.trans hla.symm,
    hla.trans hrb.symm, hrb⟩

/-- Concave counterpart of `isLeast_symmHarmonicTransform`: for `a ≤ b`, `f (2 * a * b / (a + b))`
is the greatest element of `symmHarmonicTransform a b f '' Set.Icc a b`. -/
theorem SymmHarmonicallyConcaveOn.isGreatest_symmHarmonicTransform {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : SymmHarmonicallyConcaveOn a b f) :
    IsGreatest (symmHarmonicTransform a b f '' Icc a b) (f (2 * a * b / (a + b))) := by
  have h0 : (0 : ℝ) ∉ Icc a b := hf.zero_notMem
  obtain ⟨_, ha_ne, hb_ne, _, hab_ne⟩ := zero_notMem_Icc_dichotomy hab h0
  refine ⟨⟨2 * a * b / (a + b), harmonicMean_mem_Icc hab h0,
    symmHarmonicTransform_harmonicMean ha_ne hb_ne hab_ne f⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hf.pointwise_bounds hx).2

/-- Concave counterpart of `isGreatest_symmHarmonicTransform`: for `a ≤ b`, `(f a + f b) / 2` is
the least element of `symmHarmonicTransform a b f '' Set.Icc a b`. -/
theorem SymmHarmonicallyConcaveOn.isLeast_symmHarmonicTransform {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : SymmHarmonicallyConcaveOn a b f) :
    IsLeast (symmHarmonicTransform a b f '' Icc a b) ((f a + f b) / 2) := by
  obtain ⟨_, ha_ne, hb_ne, _, _⟩ := zero_notMem_Icc_dichotomy hab hf.zero_notMem
  refine ⟨⟨a, ⟨le_rfl, hab⟩, symmHarmonicTransform_left ha_ne hb_ne f⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hf.pointwise_bounds hx).1

/-- Supremum of `symmHarmonicTransform a b f` over `[a, b]` for a symmetrized harmonically concave
function (`a ≤ b`). -/
theorem SymmHarmonicallyConcaveOn.sSup_symmHarmonicTransform {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : SymmHarmonicallyConcaveOn a b f) :
    sSup (symmHarmonicTransform a b f '' Icc a b) =
        symmHarmonicTransform a b f (2 * a * b / (a + b)) ∧
      symmHarmonicTransform a b f (2 * a * b / (a + b)) = f (2 * a * b / (a + b)) := by
  obtain ⟨_, ha_ne, hb_ne, _, hab_ne⟩ := zero_notMem_Icc_dichotomy hab hf.zero_notMem
  have hm := symmHarmonicTransform_harmonicMean ha_ne hb_ne hab_ne f
  exact ⟨(hf.isGreatest_symmHarmonicTransform hab).csSup_eq.trans hm.symm, hm⟩

/-- Infimum of `symmHarmonicTransform a b f` over `[a, b]` for a symmetrized harmonically concave
function (`a ≤ b`). -/
theorem SymmHarmonicallyConcaveOn.sInf_symmHarmonicTransform {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : SymmHarmonicallyConcaveOn a b f) :
    sInf (symmHarmonicTransform a b f '' Icc a b) = symmHarmonicTransform a b f a ∧
      symmHarmonicTransform a b f a = symmHarmonicTransform a b f b ∧
      symmHarmonicTransform a b f b = (f a + f b) / 2 := by
  obtain ⟨_, ha_ne, hb_ne, _, _⟩ := zero_notMem_Icc_dichotomy hab hf.zero_notMem
  have hla := symmHarmonicTransform_left ha_ne hb_ne f
  have hrb := symmHarmonicTransform_right ha_ne hb_ne f
  exact ⟨(hf.isLeast_symmHarmonicTransform hab).csInf_eq.trans hla.symm,
    hla.trans hrb.symm, hrb⟩

end PointwiseAndExtrema

/-! ### 2. Subinterval Hermite–Hadamard Inequalities and Harmonic-Mirror Refinements -/

section SubintervalAndMirrorBounds

private lemma harmonicallyConvexOn_mono_uIcc {a b x y : ℝ} {F : ℝ → ℝ}
    (hf : HarmonicallyConvexOn (Icc a b) F) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    HarmonicallyConvexOn (uIcc x y) F := by
  have hab : a ≤ b := hx.1.trans hx.2
  have hsub : Icc (min x y) (max x y) ⊆ Icc a b := uIcc_subset_Icc hx hy
  have hmin_le : min x y ≤ max x y := min_le_max
  change HarmonicallyConvexOn (Icc (min x y) (max x y)) F
  rcases (zero_notMem_Icc_dichotomy hab hf.1).1 with ha | hb
  · exact hf.mono_Icc_pos (ha.trans_le (le_min hx.1 hy.1)) hsub
  · have hmax_neg : max x y < 0 := (max_le hx.2 hy.2).trans_lt hb
    rw [harmonicallyConvexOn_iff_convexOn_inv_Icc_neg hmin_le hmax_neg]
    have hconv := (harmonicallyConvexOn_iff_convexOn_inv_Icc_neg hab hb).mp hf
    refine hconv.subset (fun u hu ↦ ?_) (convex_Icc _ _)
    have ha_neg : a < 0 := hab.trans_lt hb
    have hmin_neg : min x y < 0 := hmin_le.trans_lt hmax_neg
    exact ⟨((inv_le_inv_of_neg hb hmax_neg).mpr (max_le hx.2 hy.2)).trans hu.1,
      hu.2.trans ((inv_le_inv_of_neg hmin_neg ha_neg).mpr (le_min hx.1 hy.1))⟩

private lemma harmonicMean_subinterval_mem_Icc {a b x y : ℝ} (h0 : (0 : ℝ) ∉ Icc a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    x + y ≠ 0 ∧ 2 * x * y / (x + y) ∈ Icc a b := by
  have hsub : Icc (min x y) (max x y) ⊆ Icc a b := uIcc_subset_Icc hx hy
  have h0_sub : (0 : ℝ) ∉ Icc (min x y) (max x y) := fun h ↦ h0 (hsub h)
  obtain ⟨_, _, _, _, hsum_ne⟩ := zero_notMem_Icc_dichotomy min_le_max h0_sub
  have hmem := hsub (harmonicMean_mem_Icc min_le_max h0_sub)
  have hxy_eq : 2 * min x y * max x y / (min x y + max x y) = 2 * x * y / (x + y) := by
    rcases le_total x y with hle | hge
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hge, max_eq_left hge]; ring
  have hsum_xy : x + y ≠ 0 := by
    rcases le_total x y with hle | hge
    · rwa [min_eq_left hle, max_eq_right hle] at hsum_ne
    · rw [min_eq_right hge, max_eq_left hge, add_comm] at hsum_ne; exact hsum_ne
  rw [hxy_eq] at hmem
  exact ⟨hsum_xy, hmem⟩

private lemma harmonicMirror_subinterval_harmonicMean {a b x y : ℝ} (h0 : (0 : ℝ) ∉ Icc a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    harmonicMirror a b (2 * x * y / (x + y)) =
      2 * a * b * x * y / (2 * x * y * (a + b) - a * b * (x + y)) := by
  obtain ⟨hsum_ne, _⟩ := harmonicMean_subinterval_mem_Icc h0 hx hy
  rw [harmonicMirror_apply]
  have hnum : a * b * (2 * x * y / (x + y)) = 2 * a * b * x * y / (x + y) := by ring
  have hden : (a + b) * (2 * x * y / (x + y)) - a * b =
      (2 * x * y * (a + b) - a * b * (x + y)) / (x + y) := by
    field_simp [hsum_ne]
  rw [hnum, hden, div_div_div_cancel_right₀ hsum_ne]

/-- Subinterval Hermite–Hadamard double inequality for symmetrized harmonically convex functions:
for any `x, y ∈ [a, b]` with `x ≠ y` (allowing both `x < y` and `y < x`),
`1 / 2 * (f (2 * x * y / (x + y)) +`
`f (2 * a * b * x * y / (2 * x * y * (a + b) - a * b * (x + y)))) ≤`
`x * y / (2 * (y - x)) * ((∫ t in x..y, f t / t ^ 2) +`
`∫ t in harmonicMirror a b y..harmonicMirror a b x, f t / t ^ 2) ≤`
`1 / 4 * (f x + f (harmonicMirror a b x) + f y + f (harmonicMirror a b y))`. -/
theorem SymmHarmonicallyConvexOn.subinterval_hermiteHadamard_bounds {a b : ℝ} {f : ℝ → ℝ}
    (hf : SymmHarmonicallyConvexOn a b f) (hfi : IntervalIntegrable f volume a b)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≠ y) :
    1 / 2 * (f (2 * x * y / (x + y)) +
        f (2 * a * b * x * y / (2 * x * y * (a + b) - a * b * (x + y)))) ≤
      x * y / (2 * (y - x)) *
        ((∫ t in x..y, f t / t ^ 2) +
          ∫ t in harmonicMirror a b y..harmonicMirror a b x, f t / t ^ 2) ∧
    x * y / (2 * (y - x)) *
        ((∫ t in x..y, f t / t ^ 2) +
          ∫ t in harmonicMirror a b y..harmonicMirror a b x, f t / t ^ 2) ≤
      1 / 4 * (f x + f (harmonicMirror a b x) + f y + f (harmonicMirror a b y)) := by
  have hab : a ≤ b := hx.1.trans hx.2
  have h0 : (0 : ℝ) ∉ Icc a b := hf.zero_notMem
  have hf_sub : HarmonicallyConvexOn (uIcc x y) (symmHarmonicTransform a b f) :=
    harmonicallyConvexOn_mono_uIcc (symmHarmonicallyConvexOn_iff.mp hf) hx hy
  have hhh := harmonicallyConvexOn_hermiteHadamard_bounds_ne hf_sub hxy
  have hlhs : symmHarmonicTransform a b f (2 * x * y / (x + y)) =
      1 / 2 * (f (2 * x * y / (x + y)) +
        f (2 * a * b * x * y / (2 * x * y * (a + b) - a * b * (x + y)))) := by
    rw [symmHarmonicTransform_real_apply, harmonicMirror_subinterval_harmonicMean h0 hx hy]
    ring
  have h1 : IntervalIntegrable (fun t : ℝ ↦ f t / t ^ 2) volume x y :=
    (intervalIntegrable_div_sq_of_zero_notMem hab h0 hfi).mono_set
      ((uIcc_of_le hab).symm ▸ uIcc_subset_Icc hx hy)
  have h2 : IntervalIntegrable (fun t : ℝ ↦ f (harmonicMirror a b t) / t ^ 2) volume x y :=
    intervalIntegrable_comp_harmonicMirror_div_sq h0 hx hy hfi
  have hint_eq : (∫ t in x..y, symmHarmonicTransform a b f t / t ^ 2) =
      (2 : ℝ)⁻¹ * ((∫ t in x..y, f t / t ^ 2) +
        ∫ t in harmonicMirror a b y..harmonicMirror a b x, f t / t ^ 2) := by
    have hfun : (fun t : ℝ ↦ symmHarmonicTransform a b f t / t ^ 2) =
        fun t : ℝ ↦ (2 : ℝ)⁻¹ * (f t / t ^ 2 + f (harmonicMirror a b t) / t ^ 2) := by
      ext t; rw [symmHarmonicTransform_real_apply]; ring
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2,
      integral_comp_harmonicMirror_div_sq_subinterval h0 hx hy]
  have hmid_eq : x * y / (y - x) * (∫ t in x..y, symmHarmonicTransform a b f t / t ^ 2) =
      x * y / (2 * (y - x)) *
        ((∫ t in x..y, f t / t ^ 2) +
          ∫ t in harmonicMirror a b y..harmonicMirror a b x, f t / t ^ 2) := by
    rw [hint_eq, show (2 : ℝ) * (y - x) = (y - x) * 2 by ring, ← div_div, div_eq_mul_inv]
    ring
  have hrhs : (symmHarmonicTransform a b f x + symmHarmonicTransform a b f y) / 2 =
      1 / 4 * (f x + f (harmonicMirror a b x) + f y + f (harmonicMirror a b y)) := by
    rw [symmHarmonicTransform_real_apply, symmHarmonicTransform_real_apply]; ring
  rwa [hlhs, hmid_eq, hrhs] at hhh

/-- Concave counterpart of `subinterval_hermiteHadamard_bounds`: for a symmetrized harmonically
concave function `f` on `[a, b]` and `x, y ∈ [a, b]` with `x ≠ y`, both subinterval
Hermite–Hadamard inequalities reverse direction. -/
theorem SymmHarmonicallyConcaveOn.subinterval_hermiteHadamard_bounds {a b : ℝ} {f : ℝ → ℝ}
    (hf : SymmHarmonicallyConcaveOn a b f) (hfi : IntervalIntegrable f volume a b)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≠ y) :
    1 / 4 * (f x + f (harmonicMirror a b x) + f y + f (harmonicMirror a b y)) ≤
      x * y / (2 * (y - x)) *
        ((∫ t in x..y, f t / t ^ 2) +
          ∫ t in harmonicMirror a b y..harmonicMirror a b x, f t / t ^ 2) ∧
    x * y / (2 * (y - x)) *
        ((∫ t in x..y, f t / t ^ 2) +
          ∫ t in harmonicMirror a b y..harmonicMirror a b x, f t / t ^ 2) ≤
      1 / 2 * (f (2 * x * y / (x + y)) +
        f (2 * a * b * x * y / (2 * x * y * (a + b) - a * b * (x + y)))) := by
  have hneg := (symmHarmonicallyConcaveOn_iff_neg.mp hf).subinterval_hermiteHadamard_bounds
    hfi.neg hx hy hxy
  have hdiv : ∀ u v : ℝ, (∫ t in u..v, (-f) t / t ^ 2) = -∫ t in u..v, f t / t ^ 2 := fun u v ↦ by
    simp only [Pi.neg_apply, neg_div, intervalIntegral.integral_neg]
  rw [hdiv x y, hdiv (harmonicMirror a b y) (harmonicMirror a b x)] at hneg
  simp only [Pi.neg_apply] at hneg
  exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩

private lemma harmonicallyConvexOn_const_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (c : ℝ) :
    HarmonicallyConvexOn (Icc a b) (fun _ : ℝ ↦ c) := by
  rw [harmonicallyConvexOn_iff_convexOn_inv_Icc_pos ha hab]
  exact convexOn_const c (convex_Icc _ _)

private lemma integral_one_div_sq_one_two :
    (∫ t in (1 : ℝ)..2, (1 : ℝ) / t ^ 2) = 1 / 2 := by
  have h0 : (0 : ℝ) ∉ Icc (1 : ℝ) 2 := fun h ↦ by linarith [h.1]
  have hval := (integral_div_sq_eq_integral_inv (f := fun _ : ℝ ↦ (1 : ℝ))
    (by norm_num : (1 : ℝ) < 2) h0).2.2
  rw [hval, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- Counterexample on `[1, 2]` with `f = 1`, `x = 1`, `y = 2` refuting the subinterval lower bound
when an extra `1 / 2` weight is inserted before the second integral: the left-hand side equals `1`
whereas the `1 / 2`-weighted middle expression equals `3 / 4`. -/
theorem exists_symmHarmonicallyConvexOn_not_printed_subinterval_bound :
    ∃ (a b : ℝ) (f : ℝ → ℝ) (x y : ℝ),
      0 < a ∧ a < b ∧
      SymmHarmonicallyConvexOn a b f ∧
      IntervalIntegrable f volume a b ∧
      x ∈ Icc a b ∧ y ∈ Icc a b ∧ x ≠ y ∧
      ¬ (1 / 2 * (f (2 * x * y / (x + y)) +
            f (2 * a * b * x * y / (2 * x * y * (a + b) - a * b * (x + y)))) ≤
          x * y / (2 * (y - x)) *
            ((∫ t in x..y, f t / t ^ 2) +
              1 / 2 * ∫ t in harmonicMirror a b y..harmonicMirror a b x, f t / t ^ 2)) := by
  refine ⟨1, 2, fun _ ↦ 1, 1, 2, by norm_num, by norm_num,
    HarmonicallyConvexOn.symmHarmonicallyConvexOn
      (harmonicallyConvexOn_const_Icc (by norm_num) (by norm_num) 1),
    intervalIntegrable_const, ⟨le_rfl, by norm_num⟩, ⟨by norm_num, le_rfl⟩, by norm_num, ?_⟩
  rw [harmonicMirror_left (by norm_num) (by norm_num),
    harmonicMirror_right (by norm_num) (by norm_num), integral_one_div_sq_one_two]
  norm_num

/-- Endpoint specialization `x = a, y = b` of `subinterval_hermiteHadamard_bounds`, recovering the
full-interval symmetrized harmonic Hermite–Hadamard double inequality. -/
theorem SymmHarmonicallyConvexOn.hermiteHadamard_bounds_of_subinterval {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : SymmHarmonicallyConvexOn a b f) (hfi : IntervalIntegrable f volume a b) :
    f (2 * a * b / (a + b)) ≤ a * b / (b - a) * (∫ t in a..b, f t / t ^ 2) ∧
      a * b / (b - a) * (∫ t in a..b, f t / t ^ 2) ≤ (f a + f b) / 2 := by
  obtain ⟨_, ha_ne, hb_ne, hab_pos, hab_ne⟩ := zero_notMem_Icc_dichotomy hab.le hf.zero_notMem
  have hsub := hf.subinterval_hermiteHadamard_bounds hfi ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.ne
  have harg : 2 * a * b * a * b / (2 * a * b * (a + b) - a * b * (a + b)) =
      2 * a * b / (a + b) := by
    rw [show 2 * a * b * (a + b) - a * b * (a + b) = (a * b) * (a + b) by ring,
      show 2 * a * b * a * b = (a * b) * (2 * a * b) by ring,
      mul_div_mul_left _ _ hab_pos.ne']
  have hmid : a * b / (2 * (b - a)) *
      ((∫ t in a..b, f t / t ^ 2) + ∫ t in a..b, f t / t ^ 2) =
      a * b / (b - a) * (∫ t in a..b, f t / t ^ 2) := by
    rw [show (2 : ℝ) * (b - a) = (b - a) * 2 by ring, ← div_div, div_eq_mul_inv]
    ring
  rw [harg, harmonicMirror_left ha_ne hb_ne, harmonicMirror_right ha_ne hb_ne, hmid] at hsub
  exact ⟨by linarith [hsub.1], by linarith [hsub.2]⟩

/-- Characterization of non-stationary points of `harmonicMirror a b` on `[a, b]` (`0 ∉ [a, b]`):
`harmonicMirror a b x ≠ x`, `2 * a * b - (a + b) * x ≠ 0`, and `x ≠ 2 * a * b / (a + b)` are all
mutually equivalent. -/
theorem harmonicMirror_ne_self_iff {a b x : ℝ} (h0 : (0 : ℝ) ∉ Icc a b) (hx : x ∈ Icc a b) :
    (harmonicMirror a b x ≠ x ↔ x ≠ 2 * a * b / (a + b)) ∧
      (2 * a * b - (a + b) * x ≠ 0 ↔ x ≠ 2 * a * b / (a + b)) := by
  obtain ⟨_, _, _, _, hab_ne⟩ := zero_notMem_Icc_dichotomy (hx.1.trans hx.2) h0
  refine ⟨not_congr (harmonicMirror_eq_self_iff h0 hx), not_congr ?_⟩
  rw [← harmonicMean_sub_eq_zero_iff hab_ne]
  constructor <;> intro h <;> linarith

/-- Pointwise harmonic-mirror specialization of `subinterval_hermiteHadamard_bounds` at
`y = harmonicMirror a b x` for `x ∈ [a, b]` with `x ≠ 2 * a * b / (a + b)`:
`f (2 * a * b / (a + b)) ≤`
`a * b * x / (2 * a * b - (a + b) * x) * ∫ t in x..harmonicMirror a b x, f t / t ^ 2 ≤`
`1 / 2 * (f x + f (harmonicMirror a b x))`. -/
theorem SymmHarmonicallyConvexOn.mirror_subinterval_bounds {a b : ℝ} {f : ℝ → ℝ}
    (hf : SymmHarmonicallyConvexOn a b f) (hfi : IntervalIntegrable f volume a b)
    {x : ℝ} (hx : x ∈ Icc a b) (hx_ne : x ≠ 2 * a * b / (a + b)) :
    f (2 * a * b / (a + b)) ≤
      a * b * x / (2 * a * b - (a + b) * x) *
        (∫ t in x..harmonicMirror a b x, f t / t ^ 2) ∧
    a * b * x / (2 * a * b - (a + b) * x) *
        (∫ t in x..harmonicMirror a b x, f t / t ^ 2) ≤
      1 / 2 * (f x + f (harmonicMirror a b x)) := by
  have h0 : (0 : ℝ) ∉ Icc a b := hf.zero_notMem
  obtain ⟨_, ha_ne, hb_ne, _, hab_ne⟩ := zero_notMem_Icc_dichotomy (hx.1.trans hx.2) h0
  obtain ⟨hx0, _, hden_ne⟩ := harmonicMirror_denom_pos h0 hx
  obtain ⟨hm_ne, hlin_ne⟩ := harmonicMirror_ne_self_iff h0 hx
  have hy : harmonicMirror a b x ∈ Icc a b := harmonicMirror_mem_Icc h0 hx
  have hxy : x ≠ harmonicMirror a b x := Ne.symm (hm_ne.mpr hx_ne)
  have hsub := hf.subinterval_hermiteHadamard_bounds hfi hx hy hxy
  have harg2 : 2 * a * b * x * harmonicMirror a b x /
      (2 * x * harmonicMirror a b x * (a + b) - a * b * (x + harmonicMirror a b x)) =
      2 * a * b / (a + b) := by
    rw [← harmonicMirror_subinterval_harmonicMean h0 hx hy, harmonicMean_harmonicMirror h0 hx,
      harmonicMirror_harmonicMean ha_ne hb_ne hab_ne]
  have hcoeff : x * harmonicMirror a b x / (2 * (harmonicMirror a b x - x)) *
      ((∫ t in x..harmonicMirror a b x, f t / t ^ 2) +
        ∫ t in x..harmonicMirror a b x, f t / t ^ 2) =
      a * b * x / (2 * a * b - (a + b) * x) *
        (∫ t in x..harmonicMirror a b x, f t / t ^ 2) := by
    have hrat : x * harmonicMirror a b x / (harmonicMirror a b x - x) =
        a * b * x / (2 * a * b - (a + b) * x) := by
      have hdiff : harmonicMirror a b x - x =
          x * (2 * a * b - (a + b) * x) / ((a + b) * x - a * b) := by
        rw [harmonicMirror_apply, eq_div_iff hden_ne, sub_mul, div_mul_cancel₀ _ hden_ne]
        ring
      have hprod : x * harmonicMirror a b x =
          a * b * x ^ 2 / ((a + b) * x - a * b) := by
        rw [harmonicMirror_apply]; ring
      rw [hprod, hdiff, div_div_div_cancel_right₀ hden_ne]
      rw [show a * b * x ^ 2 = x * (a * b * x) by ring,
        mul_div_mul_left _ _ hx0]
    calc x * harmonicMirror a b x / (2 * (harmonicMirror a b x - x)) *
          ((∫ t in x..harmonicMirror a b x, f t / t ^ 2) +
            ∫ t in x..harmonicMirror a b x, f t / t ^ 2)
        = (x * harmonicMirror a b x / (harmonicMirror a b x - x)) *
            (∫ t in x..harmonicMirror a b x, f t / t ^ 2) := by
          rw [show 2 * (harmonicMirror a b x - x) = (harmonicMirror a b x - x) * 2 by ring,
            ← div_div, div_eq_mul_inv]
          ring
      _ = a * b * x / (2 * a * b - (a + b) * x) *
            (∫ t in x..harmonicMirror a b x, f t / t ^ 2) := by rw [hrat]
  rw [harmonicMean_harmonicMirror h0 hx, harg2, harmonicMirror_involutive h0 hx, hcoeff] at hsub
  exact ⟨by linarith [hsub.1], by linarith [hsub.2]⟩

/-- Concave counterpart of `mirror_subinterval_bounds`: for a symmetrized harmonically concave
function `f` on `[a, b]` and `x ∈ [a, b]` with `x ≠ 2 * a * b / (a + b)`, the pointwise mirror
bounds reverse direction. -/
theorem SymmHarmonicallyConcaveOn.mirror_subinterval_bounds {a b : ℝ} {f : ℝ → ℝ}
    (hf : SymmHarmonicallyConcaveOn a b f) (hfi : IntervalIntegrable f volume a b)
    {x : ℝ} (hx : x ∈ Icc a b) (hx_ne : x ≠ 2 * a * b / (a + b)) :
    1 / 2 * (f x + f (harmonicMirror a b x)) ≤
      a * b * x / (2 * a * b - (a + b) * x) *
        (∫ t in x..harmonicMirror a b x, f t / t ^ 2) ∧
    a * b * x / (2 * a * b - (a + b) * x) *
        (∫ t in x..harmonicMirror a b x, f t / t ^ 2) ≤
      f (2 * a * b / (a + b)) := by
  have hneg := (symmHarmonicallyConcaveOn_iff_neg.mp hf).mirror_subinterval_bounds
    hfi.neg hx hx_ne
  have hdiv : (∫ t in x..harmonicMirror a b x, (-f) t / t ^ 2) =
      -∫ t in x..harmonicMirror a b x, f t / t ^ 2 := by
    simp only [Pi.neg_apply, neg_div, intervalIntegral.integral_neg]
  rw [hdiv] at hneg
  simp only [Pi.neg_apply] at hneg
  exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩

private lemma mirrorSubinterval_half_interval {a b u v : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : SymmHarmonicallyConvexOn a b f) (hfi : IntervalIntegrable f volume a b)
    (huv : u < v) (hsub : Icc u v ⊆ Icc a b)
    (hne : ∀ x ∈ Ioo u v, x ≠ 2 * a * b / (a + b)) :
    IntervalIntegrable
      (fun x : ℝ ↦ a * b * x / (2 * a * b - (a + b) * x) *
        (∫ t in x..harmonicMirror a b x, f t / t ^ 2)) volume u v ∧
    (∫ _ in u..v, f (2 * a * b / (a + b))) ≤
      (∫ x in u..v, a * b * x / (2 * a * b - (a + b) * x) *
        (∫ t in x..harmonicMirror a b x, f t / t ^ 2)) ∧
    (∫ x in u..v, a * b * x / (2 * a * b - (a + b) * x) *
        (∫ t in x..harmonicMirror a b x, f t / t ^ 2)) ≤
      ∫ x in u..v, symmHarmonicTransform a b f x := by
  have h0 : (0 : ℝ) ∉ Icc a b := hf.zero_notMem
  have hgi : IntervalIntegrable (fun t : ℝ ↦ f t / t ^ 2) volume a b :=
    intervalIntegrable_div_sq_of_zero_notMem hab.le h0 hfi
  let G : ℝ → ℝ := fun w ↦ ∫ t in a..w, f t / t ^ 2
  have hG_cont : ContinuousOn G (Icc a b) :=
    uIcc_of_le hab.le ▸ intervalIntegral.continuousOn_primitive_interval' hgi left_mem_uIcc
  have hm_cont : ContinuousOn (harmonicMirror a b) (Icc a b) := by
    refine ContinuousOn.div (continuousOn_const.mul continuousOn_id)
      ((continuousOn_const.mul continuousOn_id).sub continuousOn_const) fun t ht ↦ ?_
    exact (harmonicMirror_denom_pos h0 ht).2.2
  have hinner_cont : ContinuousOn
      (fun x : ℝ ↦ ∫ t in x..harmonicMirror a b x, f t / t ^ 2) (Icc a b) := by
    refine ((hG_cont.comp hm_cont fun x hx ↦ harmonicMirror_mem_Icc h0 hx).sub hG_cont).congr
      fun x hx ↦ ?_
    have hm_mem := harmonicMirror_mem_Icc h0 hx
    have h1 := hgi.mono_set ((uIcc_of_le hab.le).symm ▸ uIcc_subset_Icc ⟨le_rfl, hab.le⟩ hx)
    have h2 := hgi.mono_set ((uIcc_of_le hab.le).symm ▸ uIcc_subset_Icc hx hm_mem)
    have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
    dsimp only [Function.comp_apply, Pi.sub_apply, G]
    linarith
  let Φ : ℝ → ℝ := fun x ↦ a * b * x / (2 * a * b - (a + b) * x) *
    (∫ t in x..harmonicMirror a b x, f t / t ^ 2)
  have hrat_cont : ContinuousOn (fun x : ℝ ↦ a * b * x / (2 * a * b - (a + b) * x)) (Ioo u v) := by
    refine ContinuousOn.div (continuousOn_const.mul continuousOn_id)
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun x hx ↦ ?_
    exact ((harmonicMirror_ne_self_iff h0 (hsub ⟨hx.1.le, hx.2.le⟩)).2).mpr (hne x hx)
  have hΦ_cont : ContinuousOn Φ (Ioo u v) :=
    hrat_cont.mul (hinner_cont.mono (Ioo_subset_Icc_self.trans hsub))
  have hΦ_meas : AEStronglyMeasurable Φ (volume.restrict (Ioo u v)) :=
    hΦ_cont.aestronglyMeasurable measurableSet_Ioo
  set L := f (2 * a * b / (a + b))
  set U := (f a + f b) / 2
  set M := max |L| |U|
  have hΦ_int : IntervalIntegrable Φ volume u v := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le huv.le]
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M)).mono' hΦ_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_mem : x ∈ Icc a b := hsub ⟨hx.1.le, hx.2.le⟩
    obtain ⟨hlo, hhi⟩ := hf.mirror_subinterval_bounds hfi hx_mem (hne x hx)
    have hsym_eq : 1 / 2 * (f x + f (harmonicMirror a b x)) = symmHarmonicTransform a b f x := by
      rw [symmHarmonicTransform_real_apply]; ring
    have hhi' : Φ x ≤ U := (hhi.trans_eq hsym_eq).trans (hf.pointwise_bounds hx_mem).2
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le L, le_max_left |L| |U|],
      by linarith [le_abs_self U, le_max_right |L| |U|]⟩
  have hsym_int : IntervalIntegrable (symmHarmonicTransform a b f) volume u v := by
    refine (hf.intervalIntegrable_symmHarmonicTransform hab.le).mono_set ?_
    rw [uIcc_of_le huv.le, uIcc_of_le hab.le]
    exact hsub
  refine ⟨hΦ_int, ?_, ?_⟩
  · exact intervalIntegral.integral_mono_on_of_le_Ioo huv.le intervalIntegrable_const hΦ_int
      fun x hx ↦ (hf.mirror_subinterval_bounds hfi (hsub ⟨hx.1.le, hx.2.le⟩) (hne x hx)).1
  · refine intervalIntegral.integral_mono_on_of_le_Ioo huv.le hΦ_int hsym_int fun x hx ↦ ?_
    have h := (hf.mirror_subinterval_bounds hfi (hsub ⟨hx.1.le, hx.2.le⟩) (hne x hx)).2
    rwa [symmHarmonicTransform_real_apply, show (f x + f (harmonicMirror a b x)) / 2 =
      1 / 2 * (f x + f (harmonicMirror a b x)) by ring]

/-- Automatic interval integrability on `a..b` of the harmonic-mirror subinterval average
`x ↦ a * b * x / (2 * a * b - (a + b) * x) * ∫ t in x..harmonicMirror a b x, f t / t ^ 2`
whenever `a < b`, `f` is symmetrized harmonically convex on `[a, b]`, and `f` is interval
integrable on `a..b`. -/
theorem SymmHarmonicallyConvexOn.intervalIntegrable_mirror_subinterval {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : SymmHarmonicallyConvexOn a b f)
    (hfi : IntervalIntegrable f volume a b) :
    IntervalIntegrable
      (fun x : ℝ ↦ a * b * x / (2 * a * b - (a + b) * x) *
        (∫ t in x..harmonicMirror a b x, f t / t ^ 2)) volume a b := by
  have hx₀ := harmonicMean_mem_Ioo hab hf.zero_notMem
  have hleft := (mirrorSubinterval_half_interval hab hf hfi hx₀.1
    (fun _ hx ↦ ⟨hx.1, hx.2.trans hx₀.2.le⟩) fun _ hx ↦ hx.2.ne).1
  have hright := (mirrorSubinterval_half_interval hab hf hfi hx₀.2
    (fun _ hx ↦ ⟨hx₀.1.le.trans hx.1, hx.2⟩) fun _ hx ↦ hx.1.ne').1
  exact hleft.trans hright

/-- Integrated harmonic-mirror refinement of the symmetrized harmonic midpoint bound: for `a < b`,
if `f` is symmetrized harmonically convex on `[a, b]` and interval integrable on `a..b`, then
`f (2 * a * b / (a + b)) ≤`
`1 / (b - a) * ∫ x in a..b, a * b * x / (2 * a * b - (a + b) * x) *`
`(∫ t in x..harmonicMirror a b x, f t / t ^ 2) ≤`
`1 / (b - a) * ∫ x in a..b, symmHarmonicTransform a b f x`. -/
theorem SymmHarmonicallyConvexOn.integral_mirror_subinterval_bounds {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : SymmHarmonicallyConvexOn a b f)
    (hfi : IntervalIntegrable f volume a b) :
    f (2 * a * b / (a + b)) ≤
      1 / (b - a) * (∫ x in a..b,
        a * b * x / (2 * a * b - (a + b) * x) *
          (∫ t in x..harmonicMirror a b x, f t / t ^ 2)) ∧
    1 / (b - a) * (∫ x in a..b,
        a * b * x / (2 * a * b - (a + b) * x) *
          (∫ t in x..harmonicMirror a b x, f t / t ^ 2)) ≤
      1 / (b - a) * (∫ x in a..b, symmHarmonicTransform a b f x) := by
  have hx₀ := harmonicMean_mem_Ioo hab hf.zero_notMem
  obtain ⟨hInt1, hlo1, hhi1⟩ := mirrorSubinterval_half_interval hab hf hfi hx₀.1
    (fun _ hx ↦ ⟨hx.1, hx.2.trans hx₀.2.le⟩) fun _ hx ↦ hx.2.ne
  obtain ⟨hInt2, hlo2, hhi2⟩ := mirrorSubinterval_half_interval hab hf hfi hx₀.2
    (fun _ hx ↦ ⟨hx₀.1.le.trans hx.1, hx.2⟩) fun _ hx ↦ hx.1.ne'
  have hsym_int := hf.intervalIntegrable_symmHarmonicTransform hab.le
  have hsym1 : IntervalIntegrable (symmHarmonicTransform a b f) volume a (2 * a * b / (a + b)) := by
    refine hsym_int.mono_set ?_
    rw [uIcc_of_le hx₀.1.le, uIcc_of_le hab.le]
    exact fun _ hx ↦ ⟨hx.1, hx.2.trans hx₀.2.le⟩
  have hsym2 : IntervalIntegrable (symmHarmonicTransform a b f) volume (2 * a * b / (a + b)) b := by
    refine hsym_int.mono_set ?_
    rw [uIcc_of_le hx₀.2.le, uIcc_of_le hab.le]
    exact fun _ hx ↦ ⟨hx₀.1.le.trans hx.1, hx.2⟩
  have hadj_const := intervalIntegral.integral_add_adjacent_intervals
    (a := a) (b := 2 * a * b / (a + b)) (c := b) (μ := volume)
    (f := fun _ : ℝ ↦ f (2 * a * b / (a + b))) intervalIntegrable_const intervalIntegrable_const
  have hadj_Φ := intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2
  have hadj_sym := intervalIntegral.integral_add_adjacent_intervals hsym1 hsym2
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hinv_nn : 0 ≤ 1 / (b - a) := div_nonneg zero_le_one hba_pos.le
  have hconst_eval : 1 / (b - a) * (∫ _ in a..b, f (2 * a * b / (a + b))) =
      f (2 * a * b / (a + b)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hba_pos.ne']
  refine ⟨?_, ?_⟩
  · rw [← hconst_eval]
    exact mul_le_mul_of_nonneg_left (by linarith [hadj_const, hadj_Φ, hlo1, hlo2]) hinv_nn
  · exact mul_le_mul_of_nonneg_left (by linarith [hadj_Φ, hadj_sym, hhi1, hhi2]) hinv_nn

/-- Concave counterpart of `integral_mirror_subinterval_bounds`: for `a < b` and a symmetrized
harmonically concave function `f` on `[a, b]` that is interval integrable on `a..b`, both
integrated mirror inequalities reverse direction. -/
theorem SymmHarmonicallyConcaveOn.integral_mirror_subinterval_bounds {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : SymmHarmonicallyConcaveOn a b f)
    (hfi : IntervalIntegrable f volume a b) :
    1 / (b - a) * (∫ x in a..b, symmHarmonicTransform a b f x) ≤
      1 / (b - a) * (∫ x in a..b,
        a * b * x / (2 * a * b - (a + b) * x) *
          (∫ t in x..harmonicMirror a b x, f t / t ^ 2)) ∧
    1 / (b - a) * (∫ x in a..b,
        a * b * x / (2 * a * b - (a + b) * x) *
          (∫ t in x..harmonicMirror a b x, f t / t ^ 2)) ≤
      f (2 * a * b / (a + b)) := by
  have hneg := (symmHarmonicallyConcaveOn_iff_neg.mp hf).integral_mirror_subinterval_bounds
    hab hfi.neg
  have hΦ_neg :
      (∫ x in a..b, a * b * x / (2 * a * b - (a + b) * x) *
        (∫ t in x..harmonicMirror a b x, (-f) t / t ^ 2)) =
      -(∫ x in a..b, a * b * x / (2 * a * b - (a + b) * x) *
        (∫ t in x..harmonicMirror a b x, f t / t ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [Pi.neg_apply, neg_div, intervalIntegral.integral_neg, mul_neg]
  have hsym_neg :
      (∫ x in a..b, symmHarmonicTransform a b (-f) x) =
      -(∫ x in a..b, symmHarmonicTransform a b f x) := by
    simp only [symmHarmonicTransform_neg, Pi.neg_apply, intervalIntegral.integral_neg]
  rw [hΦ_neg, hsym_neg] at hneg
  simp only [Pi.neg_apply] at hneg
  exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩

/-- Counterexample on `[1, 2]` with `f = 1` demonstrating simultaneously:
(i) at `x = 1` (`x ≠ (1 + 2) / 2` and `x ≠ 2 * 1 * 2 / (1 + 2)`), inserting an extra factor of
`1 / 2` before `a * b * x / (2 * a * b - (a + b) * x)` makes the pointwise lower bound false
(`1 ≤ 1 / 2`);
(ii) inserting an extra factor of `1 / 2` in `1 / (2 * (b - a))` makes the integrated lower bound
false (`1 ≤ 1 / 2`);
(iii) the harmonic midpoint `x₀ = 2 * a * b / (a + b) = 4 / 3 ∈ [1, 2]` satisfies
`x₀ ≠ (a + b) / 2`, yet `harmonicMirror a b x₀ = x₀` and `2 * a * b - (a + b) * x₀ = 0`. -/
theorem exists_symmHarmonicallyConvexOn_not_printed_mirror_bounds :
    ∃ (a b : ℝ) (f : ℝ → ℝ) (x x₀ : ℝ),
      0 < a ∧ a < b ∧
      SymmHarmonicallyConvexOn a b f ∧
      IntervalIntegrable f volume a b ∧
      x ∈ Icc a b ∧ x ≠ (a + b) / 2 ∧ x ≠ 2 * a * b / (a + b) ∧
      ¬ (f (2 * a * b / (a + b)) ≤
          1 / 2 * (a * b * x / (2 * a * b - (a + b) * x)) *
            (∫ t in x..harmonicMirror a b x, f t / t ^ 2)) ∧
      ¬ (f (2 * a * b / (a + b)) ≤
          1 / (2 * (b - a)) * (∫ u in a..b,
            a * b * u / (2 * a * b - (a + b) * u) *
              (∫ t in u..harmonicMirror a b u, f t / t ^ 2))) ∧
      x₀ ∈ Icc a b ∧ x₀ ≠ (a + b) / 2 ∧
      harmonicMirror a b x₀ = x₀ ∧ 2 * a * b - (a + b) * x₀ = 0 := by
  have hf : SymmHarmonicallyConvexOn 1 2 (fun _ : ℝ ↦ (1 : ℝ)) :=
    HarmonicallyConvexOn.symmHarmonicallyConvexOn
      (harmonicallyConvexOn_const_Icc (by norm_num) (by norm_num) 1)
  refine ⟨1, 2, fun _ ↦ 1, 1, 4 / 3, by norm_num, by norm_num, hf, intervalIntegrable_const,
    ⟨le_rfl, by norm_num⟩, by norm_num, by norm_num, ?_, ?_,
    ⟨by norm_num, by norm_num⟩, by norm_num, ?_, by norm_num⟩
  · rw [harmonicMirror_left (by norm_num) (by norm_num), integral_one_div_sq_one_two]
    norm_num
  · have hbd := hf.integral_mirror_subinterval_bounds (by norm_num) intervalIntegrable_const
    have hsym_one : (∫ u in (1 : ℝ)..2, symmHarmonicTransform 1 2 (fun _ : ℝ ↦ (1 : ℝ)) u) = 1 := by
      have heq : symmHarmonicTransform 1 2 (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
        ext u; rw [symmHarmonicTransform_real_apply]; norm_num
      rw [heq, intervalIntegral.integral_const, smul_eq_mul]; norm_num
    rw [hsym_one] at hbd
    have hI_val : (∫ u in (1 : ℝ)..2,
        (1 : ℝ) * 2 * u / (2 * 1 * 2 - (1 + 2) * u) *
          (∫ t in u..harmonicMirror 1 2 u, (1 : ℝ) / t ^ 2)) = 1 := by
      linarith [hbd.1, hbd.2]
    rw [hI_val]; norm_num
  · rw [harmonicMirror_apply]; norm_num

/-- Three-step symmetrized subinterval inequality chain for harmonically convex functions on
`[a, b]`: for any `x, y ∈ [a, b]` with `x ≠ y` (with interval integrability deduced automatically
from harmonic convexity),
`f (2 * a * b / (a + b)) ≤`
`1 / 2 * (f (2 * x * y / (x + y)) +`
`f (2 * a * b * x * y / (2 * x * y * (a + b) - a * b * (x + y)))) ≤`
`x * y / (2 * (y - x)) * ((∫ t in x..y, f t / t ^ 2) +`
`∫ t in harmonicMirror a b y..harmonicMirror a b x, f t / t ^ 2) ≤`
`1 / 4 * (f x + f (harmonicMirror a b x) + f y + f (harmonicMirror a b y))`. -/
theorem HarmonicallyConvexOn.subinterval_symmetrized_bounds {a b : ℝ} {f : ℝ → ℝ}
    (hf : HarmonicallyConvexOn (Icc a b) f) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≠ y) :
    f (2 * a * b / (a + b)) ≤
      1 / 2 * (f (2 * x * y / (x + y)) +
        f (2 * a * b * x * y / (2 * x * y * (a + b) - a * b * (x + y)))) ∧
    1 / 2 * (f (2 * x * y / (x + y)) +
        f (2 * a * b * x * y / (2 * x * y * (a + b) - a * b * (x + y)))) ≤
      x * y / (2 * (y - x)) *
        ((∫ t in x..y, f t / t ^ 2) +
          ∫ t in harmonicMirror a b y..harmonicMirror a b x, f t / t ^ 2) ∧
    x * y / (2 * (y - x)) *
        ((∫ t in x..y, f t / t ^ 2) +
          ∫ t in harmonicMirror a b y..harmonicMirror a b x, f t / t ^ 2) ≤
      1 / 4 * (f x + f (harmonicMirror a b x) + f y + f (harmonicMirror a b y)) := by
  have hab : a ≤ b := hx.1.trans hx.2
  have hf_symm : SymmHarmonicallyConvexOn a b f :=
    HarmonicallyConvexOn.symmHarmonicallyConvexOn hf
  have hfi : IntervalIntegrable f volume a b := harmonicallyConvexOn_intervalIntegrable hab hf
  obtain ⟨_, hz_mem⟩ := harmonicMean_subinterval_mem_Icc hf.1 hx hy
  have hfirst := (hf_symm.pointwise_bounds hz_mem).1
  rw [symmHarmonicTransform_real_apply,
    harmonicMirror_subinterval_harmonicMean hf.1 hx hy] at hfirst
  have hrest := hf_symm.subinterval_hermiteHadamard_bounds hfi hx hy hxy
  exact ⟨by linarith, hrest.1, hrest.2⟩

/-- Concave counterpart of `HarmonicallyConvexOn.subinterval_symmetrized_bounds`: for a
harmonically concave function `f` on `[a, b]` and `x, y ∈ [a, b]` with `x ≠ y`, all three
inequalities reverse direction. -/
theorem HarmonicallyConcaveOn.subinterval_symmetrized_bounds {a b : ℝ} {f : ℝ → ℝ}
    (hf : HarmonicallyConcaveOn (Icc a b) f) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≠ y) :
    1 / 4 * (f x + f (harmonicMirror a b x) + f y + f (harmonicMirror a b y)) ≤
      x * y / (2 * (y - x)) *
        ((∫ t in x..y, f t / t ^ 2) +
          ∫ t in harmonicMirror a b y..harmonicMirror a b x, f t / t ^ 2) ∧
    x * y / (2 * (y - x)) *
        ((∫ t in x..y, f t / t ^ 2) +
          ∫ t in harmonicMirror a b y..harmonicMirror a b x, f t / t ^ 2) ≤
      1 / 2 * (f (2 * x * y / (x + y)) +
        f (2 * a * b * x * y / (2 * x * y * (a + b) - a * b * (x + y)))) ∧
    1 / 2 * (f (2 * x * y / (x + y)) +
        f (2 * a * b * x * y / (2 * x * y * (a + b) - a * b * (x + y)))) ≤
      f (2 * a * b / (a + b)) := by
  have hneg := HarmonicallyConvexOn.subinterval_symmetrized_bounds
    (harmonicallyConcaveOn_iff_neg.mp hf) hx hy hxy
  have hdiv : ∀ u v : ℝ, (∫ t in u..v, (-f) t / t ^ 2) = -∫ t in u..v, f t / t ^ 2 := fun u v ↦ by
    simp only [Pi.neg_apply, neg_div, intervalIntegral.integral_neg]
  rw [hdiv x y, hdiv (harmonicMirror a b y) (harmonicMirror a b x)] at hneg
  simp only [Pi.neg_apply] at hneg
  exact ⟨by linarith [hneg.2.2], by linarith [hneg.2.1], by linarith [hneg.1]⟩

/-- Harmonically convex counterexample (`f = 1` on `[1, 2]` at `x = 1, y = 2`) refuting the
subinterval bound when an extra `1 / 2` weight is inserted before the second integral. -/
theorem exists_harmonicallyConvexOn_not_printed_subinterval_bound :
    ∃ (a b : ℝ) (f : ℝ → ℝ) (x y : ℝ),
      0 < a ∧ a < b ∧
      HarmonicallyConvexOn (Icc a b) f ∧
      x ∈ Icc a b ∧ y ∈ Icc a b ∧ x ≠ y ∧
      ¬ (1 / 2 * (f (2 * x * y / (x + y)) +
            f (2 * a * b * x * y / (2 * x * y * (a + b) - a * b * (x + y)))) ≤
          x * y / (2 * (y - x)) *
            ((∫ t in x..y, f t / t ^ 2) +
              1 / 2 * ∫ t in harmonicMirror a b y..harmonicMirror a b x, f t / t ^ 2)) := by
  refine ⟨1, 2, fun _ ↦ 1, 1, 2, by norm_num, by norm_num,
    harmonicallyConvexOn_const_Icc (by norm_num) (by norm_num) 1,
    ⟨le_rfl, by norm_num⟩, ⟨by norm_num, le_rfl⟩, by norm_num, ?_⟩
  rw [harmonicMirror_left (by norm_num) (by norm_num),
    harmonicMirror_right (by norm_num) (by norm_num), integral_one_div_sq_one_two]
  norm_num

end SubintervalAndMirrorBounds

/-! ### 3. Product Hermite–Hadamard Inequalities and Non-Degenerate Domain Witnesses -/

section ProductInequalities

/-- Automatic interval integrability of `t ↦ symmHarmonicTransform a b f t * g t / t ^ 2` on `a..b`
whenever `a < b`, `g` is harmonically convex on `[a, b]`, and `f` is symmetrized harmonically
convex on `[a, b]`. -/
theorem SymmHarmonicallyConvexOn.intervalIntegrable_mul_div_sq {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hg : HarmonicallyConvexOn (Icc a b) g) (hf : SymmHarmonicallyConvexOn a b f) :
    IntervalIntegrable (fun t : ℝ ↦ symmHarmonicTransform a b f t * g t / t ^ 2) volume a b := by
  have hf' : HarmonicallyConvexOn (Icc a b) (symmHarmonicTransform a b f) :=
    symmHarmonicallyConvexOn_iff.mp hf
  have hprod_cont :
      ContinuousOn (fun t : ℝ ↦ symmHarmonicTransform a b f t * g t) (Ioo a b) :=
    (harmonicallyConvexOn_continuousOn_Ioo hab.le hf').mul
      (harmonicallyConvexOn_continuousOn_Ioo hab.le hg)
  have hmeas :
      AEStronglyMeasurable (fun t : ℝ ↦ symmHarmonicTransform a b f t * g t)
        (volume.restrict (Ioo a b)) :=
    hprod_cont.aestronglyMeasurable measurableSet_Ioo
  let Lf := f (2 * a * b / (a + b))
  let Uf := (f a + f b) / 2
  let Mf := max |Lf| |Uf|
  let Ug := max (g a) (g b)
  let Lg := 2 * g (2 * a * b / (a + b)) - Ug
  let Mg := max |Lg| |Ug|
  have hprod_int :
      IntervalIntegrable (fun t : ℝ ↦ symmHarmonicTransform a b f t * g t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := Mf * Mg)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_mem : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨hf_lo, hf_hi⟩ := hf.pointwise_bounds ht_mem
    obtain ⟨hg_lo, hg_hi⟩ := harmonicallyConvexOn_bounds hab.le hg ht_mem
    have habs_f : |symmHarmonicTransform a b f t| ≤ Mf := by
      dsimp only [Mf, Lf, Uf]
      exact abs_le.mpr
        ⟨by linarith [neg_abs_le (f (2 * a * b / (a + b))),
            le_max_left |f (2 * a * b / (a + b))| |(f a + f b) / 2|],
         by linarith [le_abs_self ((f a + f b) / 2),
            le_max_right |f (2 * a * b / (a + b))| |(f a + f b) / 2|]⟩
    have habs_g : |g t| ≤ Mg := by
      dsimp only [Mg, Lg, Ug]
      exact abs_le.mpr
        ⟨by linarith [neg_abs_le (2 * g (2 * a * b / (a + b)) - max (g a) (g b)),
            le_max_left |2 * g (2 * a * b / (a + b)) - max (g a) (g b)| |max (g a) (g b)|],
         by linarith [le_abs_self (max (g a) (g b)),
            le_max_right |2 * g (2 * a * b / (a + b)) - max (g a) (g b)| |max (g a) (g b)|]⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul habs_f habs_g (abs_nonneg _) (le_trans (abs_nonneg _) habs_f)
  exact intervalIntegrable_div_sq_of_zero_notMem hab.le hf.zero_notMem hprod_int

private noncomputable def harmonicChordWeight (a b t : ℝ) : ℝ :=
  b * (t - a) / (t * (b - a))

private noncomputable def harmonicChord (a b : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - harmonicChordWeight a b t) * g a + harmonicChordWeight a b t * g b

private lemma harmonicChord_properties {a b : ℝ} {g : ℝ → ℝ} (hab : a < b)
    (hg : HarmonicallyConvexOn (Icc a b) g) :
    (∀ t ∈ Icc a b, g t ≤ harmonicChord a b g t) ∧
    (∀ t ∈ Icc a b, harmonicChord a b g t + harmonicChord a b g (harmonicMirror a b t) =
      g a + g b) ∧
    ContinuousOn (harmonicChord a b g) (Icc a b) := by
  have h0 : (0 : ℝ) ∉ Icc a b := hg.1
  obtain ⟨hsign, ha_ne, hb_ne, _, _⟩ := zero_notMem_Icc_dichotomy hab.le h0
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hba_ne : b - a ≠ 0 := hba_pos.ne'
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · obtain ⟨ht_ne, _, _⟩ := harmonicMirror_denom_pos h0 ht
    have hw_mem : harmonicChordWeight a b t ∈ Icc (0 : ℝ) 1 := by
      have h1_sub : 1 - harmonicChordWeight a b t = a * (b - t) / (t * (b - a)) := by
        dsimp only [harmonicChordWeight]; field_simp [ht_ne, hba_ne]; ring
      refine ⟨?_, sub_nonneg.mp (h1_sub ▸ ?_)⟩
      · dsimp only [harmonicChordWeight]
        rcases hsign with ha_pos | hb_neg
        · exact div_nonneg (mul_nonneg (ha_pos.trans hab).le (sub_nonneg.mpr ht.1))
            (mul_nonneg (ha_pos.trans_le ht.1).le hba_pos.le)
        · have ht_neg : t < 0 := ht.2.trans_lt hb_neg
          exact div_nonneg_of_nonpos
            (mul_nonpos_of_nonpos_of_nonneg hb_neg.le (sub_nonneg.mpr ht.1))
            (mul_nonpos_of_nonpos_of_nonneg ht_neg.le hba_pos.le)
      · rcases hsign with ha_pos | hb_neg
        · exact div_nonneg (mul_nonneg ha_pos.le (sub_nonneg.mpr ht.2))
            (mul_nonneg (ha_pos.trans_le ht.1).le hba_pos.le)
        · have ha_neg : a < 0 := hab.trans hb_neg
          have ht_neg : t < 0 := ht.2.trans_lt hb_neg
          exact div_nonneg_of_nonpos
            (mul_nonpos_of_nonpos_of_nonneg ha_neg.le (sub_nonneg.mpr ht.2))
            (mul_nonpos_of_nonpos_of_nonneg ht_neg.le hba_pos.le)
    have hcomb : a * b / (harmonicChordWeight a b t * a +
        (1 - harmonicChordWeight a b t) * b) = t := by
      dsimp only [harmonicChordWeight]
      have hden_eq : b * (t - a) / (t * (b - a)) * a +
          (1 - b * (t - a) / (t * (b - a))) * b = a * b / t := by
        field_simp [ht_ne, hba_ne]; ring
      rw [hden_eq]; field_simp [ha_ne, hb_ne, ht_ne]
    have hle := hg.apply_le ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hw_mem
    rw [hcomb] at hle
    dsimp only [harmonicChord]
    linarith
  · obtain ⟨ht_ne, _, _⟩ := harmonicMirror_denom_pos h0 ht
    obtain ⟨hmt_ne, _, _⟩ := harmonicMirror_denom_pos h0 (harmonicMirror_mem_Icc h0 ht)
    have hw_inv : ∀ s : ℝ, s ≠ 0 →
        harmonicChordWeight a b s = (b - a * b * s⁻¹) / (b - a) := fun s hs ↦ by
      dsimp only [harmonicChordWeight]; field_simp [hs, hba_ne]
    have hw_sum : harmonicChordWeight a b t + harmonicChordWeight a b (harmonicMirror a b t) =
        1 := by
      rw [hw_inv t ht_ne, hw_inv (harmonicMirror a b t) hmt_ne, harmonicMirror_inv h0 ht]
      field_simp [ha_ne, hb_ne, hba_ne]
      ring
    dsimp only [harmonicChord]
    calc (1 - harmonicChordWeight a b t) * g a + harmonicChordWeight a b t * g b +
          ((1 - harmonicChordWeight a b (harmonicMirror a b t)) * g a +
            harmonicChordWeight a b (harmonicMirror a b t) * g b)
        = (2 - (harmonicChordWeight a b t + harmonicChordWeight a b (harmonicMirror a b t))) * g a +
            (harmonicChordWeight a b t + harmonicChordWeight a b (harmonicMirror a b t)) * g b := by
          ring
      _ = g a + g b := by rw [hw_sum]; ring
  · have hw_cont : ContinuousOn (harmonicChordWeight a b) (Icc a b) := by
      refine ContinuousOn.div (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
        (continuousOn_id.mul continuousOn_const) fun t ht ↦ ?_
      exact mul_ne_zero (harmonicMirror_denom_pos h0 ht).1 hba_ne
    exact ((continuousOn_const.sub hw_cont).mul continuousOn_const).add
      (hw_cont.mul continuousOn_const)

private lemma harmonicChord_integrals {a b : ℝ} {f g : ℝ → ℝ} (hab : a < b)
    (hg : HarmonicallyConvexOn (Icc a b) g) (hf : SymmHarmonicallyConvexOn a b f)
    (hfi : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t : ℝ ↦ harmonicChord a b g t / t ^ 2) volume a b ∧
    IntervalIntegrable
      (fun t : ℝ ↦ harmonicChord a b g t * symmHarmonicTransform a b f t / t ^ 2) volume a b ∧
    a * b / (b - a) * (∫ t in a..b, harmonicChord a b g t / t ^ 2) = (g a + g b) / 2 ∧
    a * b / (b - a) *
      (∫ t in a..b, harmonicChord a b g t * symmHarmonicTransform a b f t / t ^ 2) =
      (g a + g b) / 2 * (a * b / (b - a) * ∫ t in a..b, f t / t ^ 2) := by
  have h0 : (0 : ℝ) ∉ Icc a b := hf.zero_notMem
  obtain ⟨_, ha_ne, hb_ne, _, _⟩ := zero_notMem_Icc_dichotomy hab.le h0
  have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  obtain ⟨_, hL_sym, hL_cont⟩ := harmonicChord_properties hab hg
  have hL_int : IntervalIntegrable (harmonicChord a b g) volume a b :=
    hL_cont.intervalIntegrable_of_Icc hab.le
  have hL_div : IntervalIntegrable (fun t : ℝ ↦ harmonicChord a b g t / t ^ 2) volume a b :=
    intervalIntegrable_div_sq_of_zero_notMem hab.le h0 hL_int
  have hLm_div : IntervalIntegrable
      (fun t : ℝ ↦ harmonicChord a b g (harmonicMirror a b t) / t ^ 2) volume a b :=
    intervalIntegrable_comp_harmonicMirror_div_sq h0 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hL_int
  have hone_val : a * b / (b - a) * (∫ t in a..b, (1 : ℝ) / t ^ 2) = 1 := by
    have hval := (integral_div_sq_eq_integral_inv (f := fun _ : ℝ ↦ (1 : ℝ)) hab h0).2.2
    rw [hval, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    field_simp [ha_ne, hb_ne, hba_ne]
  have hpart1 : a * b / (b - a) * (∫ t in a..b, harmonicChord a b g t / t ^ 2) =
      (g a + g b) / 2 := by
    have hsum_int :
        (∫ t in a..b, harmonicChord a b g t / t ^ 2) +
          (∫ t in a..b, harmonicChord a b g (harmonicMirror a b t) / t ^ 2) =
        (g a + g b) * ∫ t in a..b, (1 : ℝ) / t ^ 2 := by
      rw [← intervalIntegral.integral_add hL_div hLm_div, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have ht_mem : t ∈ Icc a b := uIcc_of_le hab.le ▸ ht
      calc harmonicChord a b g t / t ^ 2 +
            harmonicChord a b g (harmonicMirror a b t) / t ^ 2
          = (harmonicChord a b g t + harmonicChord a b g (harmonicMirror a b t)) *
              ((1 : ℝ) / t ^ 2) := by ring
        _ = (g a + g b) * ((1 : ℝ) / t ^ 2) := by rw [hL_sym t ht_mem]
    rw [integral_comp_harmonicMirror_div_sq hab.le h0] at hsum_int
    have hhalf : (∫ t in a..b, harmonicChord a b g t / t ^ 2) =
        (g a + g b) / 2 * (∫ t in a..b, (1 : ℝ) / t ^ 2) := by linarith
    rw [hhalf]
    calc a * b / (b - a) * ((g a + g b) / 2 * ∫ t in a..b, (1 : ℝ) / t ^ 2)
        = (g a + g b) / 2 * (a * b / (b - a) * ∫ t in a..b, (1 : ℝ) / t ^ 2) := by ring
      _ = (g a + g b) / 2 := by rw [hone_val, mul_one]
  have hF_int : IntervalIntegrable (symmHarmonicTransform a b f) volume a b :=
    hf.intervalIntegrable_symmHarmonicTransform hab.le
  have hLF_int : IntervalIntegrable
      (fun t : ℝ ↦ harmonicChord a b g t * symmHarmonicTransform a b f t) volume a b :=
    hF_int.continuousOn_mul (uIcc_of_le hab.le ▸ hL_cont)
  have hLF_div : IntervalIntegrable
      (fun t : ℝ ↦ harmonicChord a b g t * symmHarmonicTransform a b f t / t ^ 2) volume a b :=
    intervalIntegrable_div_sq_of_zero_notMem hab.le h0 hLF_int
  have hLFm_div : IntervalIntegrable
      (fun t : ℝ ↦ (harmonicChord a b g (harmonicMirror a b t) *
        symmHarmonicTransform a b f (harmonicMirror a b t)) / t ^ 2) volume a b :=
    intervalIntegrable_comp_harmonicMirror_div_sq
      (f := fun s : ℝ ↦ harmonicChord a b g s * symmHarmonicTransform a b f s)
      h0 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hLF_int
  have hpart2 : a * b / (b - a) *
      (∫ t in a..b, harmonicChord a b g t * symmHarmonicTransform a b f t / t ^ 2) =
      (g a + g b) / 2 * (a * b / (b - a) * ∫ t in a..b, f t / t ^ 2) := by
    have hsum_LF :
        (∫ t in a..b, harmonicChord a b g t * symmHarmonicTransform a b f t / t ^ 2) +
          (∫ t in a..b, (harmonicChord a b g (harmonicMirror a b t) *
            symmHarmonicTransform a b f (harmonicMirror a b t)) / t ^ 2) =
        (g a + g b) * ∫ t in a..b, symmHarmonicTransform a b f t / t ^ 2 := by
      rw [← intervalIntegral.integral_add hLF_div hLFm_div, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have ht_mem : t ∈ Icc a b := uIcc_of_le hab.le ▸ ht
      rw [symmHarmonicTransform_harmonicMirror h0 ht_mem]
      calc harmonicChord a b g t * symmHarmonicTransform a b f t / t ^ 2 +
            harmonicChord a b g (harmonicMirror a b t) * symmHarmonicTransform a b f t / t ^ 2
          = (harmonicChord a b g t + harmonicChord a b g (harmonicMirror a b t)) *
              (symmHarmonicTransform a b f t / t ^ 2) := by ring
        _ = (g a + g b) * (symmHarmonicTransform a b f t / t ^ 2) := by rw [hL_sym t ht_mem]
    rw [integral_comp_harmonicMirror_div_sq
      (f := fun s : ℝ ↦ harmonicChord a b g s * symmHarmonicTransform a b f s) hab.le h0,
      integral_symmHarmonicTransform_div_sq hab.le h0 hfi] at hsum_LF
    have hhalf :
        (∫ t in a..b, harmonicChord a b g t * symmHarmonicTransform a b f t / t ^ 2) =
        (g a + g b) / 2 * (∫ t in a..b, f t / t ^ 2) := by linarith
    rw [hhalf]; ring
  exact ⟨hL_div, hLF_div, hpart1, hpart2⟩

/-- Lower Hermite–Hadamard product inequality for a harmonically convex function `g` and an
interval-integrable symmetrized harmonically convex function `f` on `[a, b]` (`a < b`):
`(f a + f b) / 2 * (a * b / (b - a) * ∫ t in a..b, g t / t ^ 2) +`
`(g a + g b) / 2 * (a * b / (b - a) * ∫ t in a..b, f t / t ^ 2) -`
`(f a + f b) / 2 * ((g a + g b) / 2) ≤`
`a * b / (b - a) * ∫ t in a..b, symmHarmonicTransform a b f t * g t / t ^ 2`. -/
theorem hermiteHadamard_product_lower_of_symmHarmonicallyConvexOn {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hg : HarmonicallyConvexOn (Icc a b) g)
    (hf : SymmHarmonicallyConvexOn a b f) (hfi : IntervalIntegrable f volume a b) :
    (f a + f b) / 2 * (a * b / (b - a) * ∫ t in a..b, g t / t ^ 2) +
        (g a + g b) / 2 * (a * b / (b - a) * ∫ t in a..b, f t / t ^ 2) -
        (f a + f b) / 2 * ((g a + g b) / 2) ≤
      a * b / (b - a) * ∫ t in a..b, symmHarmonicTransform a b f t * g t / t ^ 2 := by
  obtain ⟨_, _, _, hab_pos, _⟩ := zero_notMem_Icc_dichotomy hab.le hf.zero_notMem
  obtain ⟨hL_ge, _, _⟩ := harmonicChord_properties hab hg
  obtain ⟨hL_div, hLF_div, hI_L, hI_LF⟩ := harmonicChord_integrals hab hg hf hfi
  set M := (f a + f b) / 2
  have hg_div : IntervalIntegrable (fun t : ℝ ↦ g t / t ^ 2) volume a b :=
    harmonicallyConvexOn_div_sq_intervalIntegrable hab.le hg
  have hFg_div := hf.intervalIntegrable_mul_div_sq hab hg
  have hlhs_int : IntervalIntegrable
      (fun t : ℝ ↦ M * (g t / t ^ 2) +
        harmonicChord a b g t * symmHarmonicTransform a b f t / t ^ 2 -
        M * (harmonicChord a b g t / t ^ 2)) volume a b :=
    ((hg_div.const_mul M).add hLF_div).sub (hL_div.const_mul M)
  have hmono := intervalIntegral.integral_mono_on hab.le hlhs_int hFg_div fun t ht ↦ by
    have h1 : 0 ≤ harmonicChord a b g t - g t := sub_nonneg.mpr (hL_ge t ht)
    have h2 : 0 ≤ M - symmHarmonicTransform a b f t := sub_nonneg.mpr (hf.pointwise_bounds ht).2
    have hprod : 0 ≤ (harmonicChord a b g t - g t) * (M - symmHarmonicTransform a b f t) / t ^ 2 :=
      div_nonneg (mul_nonneg h1 h2) (sq_nonneg t)
    have hident : symmHarmonicTransform a b f t * g t / t ^ 2 -
        (M * (g t / t ^ 2) +
          harmonicChord a b g t * symmHarmonicTransform a b f t / t ^ 2 -
          M * (harmonicChord a b g t / t ^ 2)) =
        (harmonicChord a b g t - g t) * (M - symmHarmonicTransform a b f t) / t ^ 2 := by ring
    linarith
  have hsplit :
      (∫ t in a..b, M * (g t / t ^ 2) +
        harmonicChord a b g t * symmHarmonicTransform a b f t / t ^ 2 -
        M * (harmonicChord a b g t / t ^ 2)) =
      M * (∫ t in a..b, g t / t ^ 2) +
        (∫ t in a..b, harmonicChord a b g t * symmHarmonicTransform a b f t / t ^ 2) -
        M * (∫ t in a..b, harmonicChord a b g t / t ^ 2) := by
    rw [intervalIntegral.integral_sub ((hg_div.const_mul M).add hLF_div) (hL_div.const_mul M),
      intervalIntegral.integral_add (hg_div.const_mul M) hLF_div,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hscale_pos : 0 ≤ a * b / (b - a) := div_nonneg hab_pos.le (sub_pos.mpr hab).le
  have hscaled := mul_le_mul_of_nonneg_left hmono hscale_pos
  rw [hsplit] at hscaled
  calc M * (a * b / (b - a) * ∫ t in a..b, g t / t ^ 2) +
        (g a + g b) / 2 * (a * b / (b - a) * ∫ t in a..b, f t / t ^ 2) -
        M * ((g a + g b) / 2)
      = M * (a * b / (b - a) * ∫ t in a..b, g t / t ^ 2) +
          a * b / (b - a) *
            (∫ t in a..b, harmonicChord a b g t * symmHarmonicTransform a b f t / t ^ 2) -
          M * (a * b / (b - a) * ∫ t in a..b, harmonicChord a b g t / t ^ 2) := by
        rw [hI_LF, hI_L]
    _ = a * b / (b - a) * (M * (∫ t in a..b, g t / t ^ 2) +
          (∫ t in a..b, harmonicChord a b g t * symmHarmonicTransform a b f t / t ^ 2) -
          M * (∫ t in a..b, harmonicChord a b g t / t ^ 2)) := by ring
    _ ≤ a * b / (b - a) * ∫ t in a..b, symmHarmonicTransform a b f t * g t / t ^ 2 := hscaled

/-- Upper Hermite–Hadamard product inequality for a harmonically convex function `g` and an
interval-integrable symmetrized harmonically convex function `f` on `[a, b]` (`a < b`):
`a * b / (b - a) * ∫ t in a..b, symmHarmonicTransform a b f t * g t / t ^ 2 ≤`
`(g a + g b) / 2 * (a * b / (b - a) * ∫ t in a..b, f t / t ^ 2) +`
`f (2 * a * b / (a + b)) * (a * b / (b - a) * ∫ t in a..b, g t / t ^ 2) -`
`f (2 * a * b / (a + b)) * ((g a + g b) / 2)`. -/
theorem hermiteHadamard_product_upper_of_symmHarmonicallyConvexOn {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hg : HarmonicallyConvexOn (Icc a b) g)
    (hf : SymmHarmonicallyConvexOn a b f) (hfi : IntervalIntegrable f volume a b) :
    a * b / (b - a) * ∫ t in a..b, symmHarmonicTransform a b f t * g t / t ^ 2 ≤
      (g a + g b) / 2 * (a * b / (b - a) * ∫ t in a..b, f t / t ^ 2) +
        f (2 * a * b / (a + b)) * (a * b / (b - a) * ∫ t in a..b, g t / t ^ 2) -
        f (2 * a * b / (a + b)) * ((g a + g b) / 2) := by
  obtain ⟨_, _, _, hab_pos, _⟩ := zero_notMem_Icc_dichotomy hab.le hf.zero_notMem
  obtain ⟨hL_ge, _, _⟩ := harmonicChord_properties hab hg
  obtain ⟨hL_div, hLF_div, hI_L, hI_LF⟩ := harmonicChord_integrals hab hg hf hfi
  set m := f (2 * a * b / (a + b))
  have hg_div : IntervalIntegrable (fun t : ℝ ↦ g t / t ^ 2) volume a b :=
    harmonicallyConvexOn_div_sq_intervalIntegrable hab.le hg
  have hFg_div := hf.intervalIntegrable_mul_div_sq hab hg
  have hrhs_int : IntervalIntegrable
      (fun t : ℝ ↦ harmonicChord a b g t * symmHarmonicTransform a b f t / t ^ 2 +
        m * (g t / t ^ 2) - m * (harmonicChord a b g t / t ^ 2)) volume a b :=
    (hLF_div.add (hg_div.const_mul m)).sub (hL_div.const_mul m)
  have hmono := intervalIntegral.integral_mono_on hab.le hFg_div hrhs_int fun t ht ↦ by
    have h1 : 0 ≤ harmonicChord a b g t - g t := sub_nonneg.mpr (hL_ge t ht)
    have h2 : 0 ≤ symmHarmonicTransform a b f t - m := sub_nonneg.mpr (hf.pointwise_bounds ht).1
    have hprod : 0 ≤ (harmonicChord a b g t - g t) * (symmHarmonicTransform a b f t - m) / t ^ 2 :=
      div_nonneg (mul_nonneg h1 h2) (sq_nonneg t)
    have hident :
        (harmonicChord a b g t * symmHarmonicTransform a b f t / t ^ 2 +
          m * (g t / t ^ 2) - m * (harmonicChord a b g t / t ^ 2)) -
        symmHarmonicTransform a b f t * g t / t ^ 2 =
        (harmonicChord a b g t - g t) * (symmHarmonicTransform a b f t - m) / t ^ 2 := by ring
    linarith
  have hsplit :
      (∫ t in a..b, harmonicChord a b g t * symmHarmonicTransform a b f t / t ^ 2 +
        m * (g t / t ^ 2) - m * (harmonicChord a b g t / t ^ 2)) =
      (∫ t in a..b, harmonicChord a b g t * symmHarmonicTransform a b f t / t ^ 2) +
        m * (∫ t in a..b, g t / t ^ 2) -
        m * (∫ t in a..b, harmonicChord a b g t / t ^ 2) := by
    rw [intervalIntegral.integral_sub (hLF_div.add (hg_div.const_mul m)) (hL_div.const_mul m),
      intervalIntegral.integral_add hLF_div (hg_div.const_mul m),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hscale_pos : 0 ≤ a * b / (b - a) := div_nonneg hab_pos.le (sub_pos.mpr hab).le
  have hscaled := mul_le_mul_of_nonneg_left hmono hscale_pos
  rw [hsplit] at hscaled
  calc a * b / (b - a) * ∫ t in a..b, symmHarmonicTransform a b f t * g t / t ^ 2
      ≤ a * b / (b - a) *
          ((∫ t in a..b, harmonicChord a b g t * symmHarmonicTransform a b f t / t ^ 2) +
            m * (∫ t in a..b, g t / t ^ 2) -
            m * (∫ t in a..b, harmonicChord a b g t / t ^ 2)) := hscaled
    _ = a * b / (b - a) *
          (∫ t in a..b, harmonicChord a b g t * symmHarmonicTransform a b f t / t ^ 2) +
          m * (a * b / (b - a) * ∫ t in a..b, g t / t ^ 2) -
          m * (a * b / (b - a) * ∫ t in a..b, harmonicChord a b g t / t ^ 2) := by ring
    _ = (g a + g b) / 2 * (a * b / (b - a) * ∫ t in a..b, f t / t ^ 2) +
          m * (a * b / (b - a) * ∫ t in a..b, g t / t ^ 2) -
          m * ((g a + g b) / 2) := by rw [hI_LF, hI_L]

/-- Bundled two-sided Hermite–Hadamard product inequality for a harmonically convex function `g`
and an interval-integrable symmetrized harmonically convex function `f` on `[a, b]` (`a < b`). -/
theorem hermiteHadamard_product_bounds_of_symmHarmonicallyConvexOn {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hg : HarmonicallyConvexOn (Icc a b) g)
    (hf : SymmHarmonicallyConvexOn a b f) (hfi : IntervalIntegrable f volume a b) :
    (f a + f b) / 2 * (a * b / (b - a) * ∫ t in a..b, g t / t ^ 2) +
        (g a + g b) / 2 * (a * b / (b - a) * ∫ t in a..b, f t / t ^ 2) -
        (f a + f b) / 2 * ((g a + g b) / 2) ≤
      a * b / (b - a) * ∫ t in a..b, symmHarmonicTransform a b f t * g t / t ^ 2 ∧
    a * b / (b - a) * ∫ t in a..b, symmHarmonicTransform a b f t * g t / t ^ 2 ≤
      (g a + g b) / 2 * (a * b / (b - a) * ∫ t in a..b, f t / t ^ 2) +
        f (2 * a * b / (a + b)) * (a * b / (b - a) * ∫ t in a..b, g t / t ^ 2) -
        f (2 * a * b / (a + b)) * ((g a + g b) / 2) :=
  ⟨hermiteHadamard_product_lower_of_symmHarmonicallyConvexOn hab hg hf hfi,
   hermiteHadamard_product_upper_of_symmHarmonicallyConvexOn hab hg hf hfi⟩

/-- Lower Hermite–Hadamard product inequality for a harmonically concave function `g` and an
interval-integrable symmetrized harmonically concave function `f` on `[a, b]` (`a < b`): by
bilinearity in `(f, g)`, the inequality direction is identical to the convex case. -/
theorem hermiteHadamard_product_lower_of_symmHarmonicallyConcaveOn {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hg : HarmonicallyConcaveOn (Icc a b) g)
    (hf : SymmHarmonicallyConcaveOn a b f) (hfi : IntervalIntegrable f volume a b) :
    (f a + f b) / 2 * (a * b / (b - a) * ∫ t in a..b, g t / t ^ 2) +
        (g a + g b) / 2 * (a * b / (b - a) * ∫ t in a..b, f t / t ^ 2) -
        (f a + f b) / 2 * ((g a + g b) / 2) ≤
      a * b / (b - a) * ∫ t in a..b, symmHarmonicTransform a b f t * g t / t ^ 2 := by
  have hneg := hermiteHadamard_product_lower_of_symmHarmonicallyConvexOn hab
    (harmonicallyConcaveOn_iff_neg.mp hg) (symmHarmonicallyConcaveOn_iff_neg.mp hf) hfi.neg
  have hdiv : ∀ h : ℝ → ℝ, (∫ t in a..b, (-h) t / t ^ 2) = -∫ t in a..b, h t / t ^ 2 := fun h ↦ by
    simp only [Pi.neg_apply, neg_div, intervalIntegral.integral_neg]
  have hprod_eq :
      (∫ t in a..b, symmHarmonicTransform a b (-f) t * (-g) t / t ^ 2) =
      ∫ t in a..b, symmHarmonicTransform a b f t * g t / t ^ 2 := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [symmHarmonicTransform_neg, Pi.neg_apply, neg_mul_neg]
  rw [hdiv g, hdiv f, hprod_eq] at hneg
  simp only [Pi.neg_apply] at hneg
  linarith

/-- Upper Hermite–Hadamard product inequality for a harmonically concave function `g` and an
interval-integrable symmetrized harmonically concave function `f` on `[a, b]` (`a < b`). -/
theorem hermiteHadamard_product_upper_of_symmHarmonicallyConcaveOn {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hg : HarmonicallyConcaveOn (Icc a b) g)
    (hf : SymmHarmonicallyConcaveOn a b f) (hfi : IntervalIntegrable f volume a b) :
    a * b / (b - a) * ∫ t in a..b, symmHarmonicTransform a b f t * g t / t ^ 2 ≤
      (g a + g b) / 2 * (a * b / (b - a) * ∫ t in a..b, f t / t ^ 2) +
        f (2 * a * b / (a + b)) * (a * b / (b - a) * ∫ t in a..b, g t / t ^ 2) -
        f (2 * a * b / (a + b)) * ((g a + g b) / 2) := by
  have hneg := hermiteHadamard_product_upper_of_symmHarmonicallyConvexOn hab
    (harmonicallyConcaveOn_iff_neg.mp hg) (symmHarmonicallyConcaveOn_iff_neg.mp hf) hfi.neg
  have hdiv : ∀ h : ℝ → ℝ, (∫ t in a..b, (-h) t / t ^ 2) = -∫ t in a..b, h t / t ^ 2 := fun h ↦ by
    simp only [Pi.neg_apply, neg_div, intervalIntegral.integral_neg]
  have hprod_eq :
      (∫ t in a..b, symmHarmonicTransform a b (-f) t * (-g) t / t ^ 2) =
      ∫ t in a..b, symmHarmonicTransform a b f t * g t / t ^ 2 := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [symmHarmonicTransform_neg, Pi.neg_apply, neg_mul_neg]
  rw [hdiv g, hdiv f, hprod_eq] at hneg
  simp only [Pi.neg_apply] at hneg
  linarith

/-- Bundled two-sided Hermite–Hadamard product inequality for a harmonically concave function `g`
and an interval-integrable symmetrized harmonically concave function `f` on `[a, b]` (`a < b`). -/
theorem hermiteHadamard_product_bounds_of_symmHarmonicallyConcaveOn {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hg : HarmonicallyConcaveOn (Icc a b) g)
    (hf : SymmHarmonicallyConcaveOn a b f) (hfi : IntervalIntegrable f volume a b) :
    (f a + f b) / 2 * (a * b / (b - a) * ∫ t in a..b, g t / t ^ 2) +
        (g a + g b) / 2 * (a * b / (b - a) * ∫ t in a..b, f t / t ^ 2) -
        (f a + f b) / 2 * ((g a + g b) / 2) ≤
      a * b / (b - a) * ∫ t in a..b, symmHarmonicTransform a b f t * g t / t ^ 2 ∧
    a * b / (b - a) * ∫ t in a..b, symmHarmonicTransform a b f t * g t / t ^ 2 ≤
      (g a + g b) / 2 * (a * b / (b - a) * ∫ t in a..b, f t / t ^ 2) +
        f (2 * a * b / (a + b)) * (a * b / (b - a) * ∫ t in a..b, g t / t ^ 2) -
        f (2 * a * b / (a + b)) * ((g a + g b) / 2) :=
  ⟨hermiteHadamard_product_lower_of_symmHarmonicallyConcaveOn hab hg hf hfi,
   hermiteHadamard_product_upper_of_symmHarmonicallyConcaveOn hab hg hf hfi⟩

/-- Counterexample on `[1, 2]` with `f = 1` and `g = 2` refuting the upper product bound when the
prefactor `(g a + g b) / 2` on `∫ t in a..b, f t / t ^ 2` is replaced by
`f (2 * a * b / (a + b))`: the left-hand side equals `2` while the altered right-hand side
equals `1`. -/
theorem exists_symmHarmonicallyConvexOn_not_printed_product_upper :
    ∃ (a b : ℝ) (f g : ℝ → ℝ),
      0 < a ∧ a < b ∧
      HarmonicallyConvexOn (Icc a b) g ∧
      SymmHarmonicallyConvexOn a b f ∧
      IntervalIntegrable f volume a b ∧
      ¬ (a * b / (b - a) * ∫ t in a..b, symmHarmonicTransform a b f t * g t / t ^ 2 ≤
          f (2 * a * b / (a + b)) * (a * b / (b - a) * ∫ t in a..b, f t / t ^ 2) +
            f (2 * a * b / (a + b)) * (a * b / (b - a) * ∫ t in a..b, g t / t ^ 2) -
            f (2 * a * b / (a + b)) * ((g a + g b) / 2)) := by
  refine ⟨1, 2, fun _ ↦ 1, fun _ ↦ 2, by norm_num, by norm_num,
    harmonicallyConvexOn_const_Icc (by norm_num) (by norm_num) 2,
    HarmonicallyConvexOn.symmHarmonicallyConvexOn
      (harmonicallyConvexOn_const_Icc (by norm_num) (by norm_num) 1),
    intervalIntegrable_const, ?_⟩
  have hprod : (∫ t in (1 : ℝ)..2,
      symmHarmonicTransform 1 2 (fun _ : ℝ ↦ (1 : ℝ)) t * 2 / t ^ 2) = 1 := by
    have heq : (fun t : ℝ ↦ symmHarmonicTransform 1 2 (fun _ : ℝ ↦ (1 : ℝ)) t * 2 / t ^ 2) =
        fun t : ℝ ↦ 2 * ((1 : ℝ) / t ^ 2) := by
      ext t; rw [symmHarmonicTransform_real_apply]; ring
    rw [heq, intervalIntegral.integral_const_mul, integral_one_div_sq_one_two]; norm_num
  have hg_int : (∫ t in (1 : ℝ)..2, (2 : ℝ) / t ^ 2) = 1 := by
    have heq : (fun t : ℝ ↦ (2 : ℝ) / t ^ 2) = fun t : ℝ ↦ 2 * ((1 : ℝ) / t ^ 2) := by
      ext t; ring
    rw [heq, intervalIntegral.integral_const_mul, integral_one_div_sq_one_two]; norm_num
  rw [hprod, integral_one_div_sq_one_two, hg_int]
  norm_num

/-- Non-degenerate joint witness on `[1, 2]` inhabiting the hypotheses of all symmetrized and
product inequalities simultaneously while strictly separating `SymmHarmonicallyConvexOn` from
`HarmonicallyConvexOn` (`f(x) = x + 32 * (x⁻¹ - 3 / 4) ^ 3`, `g(x) = x ^ 2`). -/
theorem exists_nonHarmonicallyConvex_joint_witness_sections2_3 :
    ∃ f g : ℝ → ℝ,
      SymmHarmonicallyConvexOn 1 2 f ∧
      ¬ HarmonicallyConvexOn (Icc 1 2) f ∧
      HarmonicallyConvexOn (Icc 1 2) g ∧
      IntervalIntegrable f volume 1 2 ∧
      f (2 * 1 * 2 / (1 + 2)) < (f 1 + f 2) / 2 ∧
      g (2 * 1 * 2 / (1 + 2)) < (g 1 + g 2) / 2 := by
  let f : ℝ → ℝ := fun x ↦ x + 32 * (x⁻¹ - 3 / 4) ^ 3
  let g : ℝ → ℝ := fun x ↦ x ^ 2
  have h0 : (0 : ℝ) ∉ Icc (1 : ℝ) 2 := fun h ↦ by linarith [h.1]
  have hid_hc : HarmonicallyConvexOn (Icc (1 : ℝ) 2) id := by
    rw [harmonicallyConvexOn_iff_convexOn_inv_Icc_pos (by norm_num) (by norm_num)]
    refine ⟨convex_Icc _ _, fun u hu v hv s t hs ht hst ↦ ?_⟩
    have hu_pos : 0 < u := (by norm_num : (0 : ℝ) < 2⁻¹).trans_le hu.1
    have hv_pos : 0 < v := (by norm_num : (0 : ℝ) < 2⁻¹).trans_le hv.1
    have hcomb_pos : 0 < s * u + t * v := by
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · simpa [show t = 1 by linarith] using hv_pos
      · exact add_pos_of_pos_of_nonneg (mul_pos hs_pos hu_pos) (mul_nonneg ht hv_pos.le)
    simp only [id_eq, smul_eq_mul]
    rw [inv_le_iff_one_le_mul₀ hcomb_pos]
    have hsq : 0 ≤ s * t * (u - v) ^ 2 := mul_nonneg (mul_nonneg hs ht) (sq_nonneg _)
    have hprod_pos : 0 < u * v := mul_pos hu_pos hv_pos
    have hdiff : (s * u + t * v) * (s * u⁻¹ + t * v⁻¹) - 1 =
        (s * u + t * v) * (s * u⁻¹ + t * v⁻¹) - (s + t) ^ 2 := by rw [hst]; ring
    have halg : ((s * u + t * v) * (s * u⁻¹ + t * v⁻¹) - (s + t) ^ 2) * (u * v) =
        s * t * (u - v) ^ 2 := by
      field_simp [hu_pos.ne', hv_pos.ne']; ring
    nlinarith
  have hg_hc : HarmonicallyConvexOn (Icc (1 : ℝ) 2) g := by
    rw [harmonicallyConvexOn_iff_convexOn_inv_Icc_pos (by norm_num) (by norm_num)]
    have hinv_conv := (harmonicallyConvexOn_iff_convexOn_inv_Icc_pos
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2)).mp hid_hc
    refine ⟨convex_Icc _ _, fun u hu v hv s t hs ht hst ↦ ?_⟩
    have hcomb_mem : s • u + t • v ∈ Icc (2 : ℝ)⁻¹ (1 : ℝ)⁻¹ :=
      convex_Icc _ _ hu hv hs ht hst
    have hcomb_pos : 0 < s • u + t • v := (by norm_num : (0 : ℝ) < 2⁻¹).trans_le hcomb_mem.1
    have hstep1 := hinv_conv.2 hu hv hs ht hst
    simp only [id_eq, smul_eq_mul, g] at hstep1 hcomb_pos ⊢
    have hsq1 : ((s * u + t * v)⁻¹) ^ 2 ≤ (s * u⁻¹ + t * v⁻¹) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hcomb_pos.le) hstep1 2
    have hsq2 : (s * u⁻¹ + t * v⁻¹) ^ 2 ≤ s * (u⁻¹) ^ 2 + t * (v⁻¹) ^ 2 := by
      have h1 : s * (u⁻¹) ^ 2 + t * (v⁻¹) ^ 2 =
          (s + t) * (s * (u⁻¹) ^ 2 + t * (v⁻¹) ^ 2) := by rw [hst, one_mul]
      have hdiff : (s + t) * (s * (u⁻¹) ^ 2 + t * (v⁻¹) ^ 2) - (s * u⁻¹ + t * v⁻¹) ^ 2 =
          s * t * (u⁻¹ - v⁻¹) ^ 2 := by ring
      linarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (u⁻¹ - v⁻¹))]
    exact hsq1.trans hsq2
  have hf_symm : SymmHarmonicallyConvexOn 1 2 f := by
    rw [symmHarmonicallyConvexOn_iff]
    have hsym_id : HarmonicallyConvexOn (Icc (1 : ℝ) 2) (symmHarmonicTransform 1 2 id) :=
      symmHarmonicallyConvexOn_iff.mp (HarmonicallyConvexOn.symmHarmonicallyConvexOn hid_hc)
    have heq : EqOn (symmHarmonicTransform 1 2 f) (symmHarmonicTransform 1 2 id)
        (Icc (1 : ℝ) 2) := by
      intro x hx
      rw [symmHarmonicTransform_real_apply, symmHarmonicTransform_real_apply]
      have hinv := harmonicMirror_inv h0 hx
      dsimp only [f, id_eq]
      have hanti : (harmonicMirror 1 2 x)⁻¹ - 3 / 4 = -(x⁻¹ - 3 / 4) := by
        rw [hinv]; norm_num; ring
      rw [hanti]; ring
    refine ⟨h0, hsym_id.2.1, fun x hx y hy t ht ↦ ?_⟩
    rw [heq (hsym_id.2.1 hx hy ht).2, heq hy, heq hx]
    exact hsym_id.2.2 hx hy ht
  have hf_not_hc : ¬ HarmonicallyConvexOn (Icc (1 : ℝ) 2) f := by
    intro hhc
    have hmid := hhc.harmonicMean_le (show (2 : ℝ) ∈ Icc 1 2 by norm_num)
      (show (4 / 3 : ℝ) ∈ Icc 1 2 by norm_num)
    dsimp only [f] at hmid
    norm_num at hmid
  have hf_cont : ContinuousOn f (Icc (1 : ℝ) 2) := by
    refine continuousOn_id.add (continuousOn_const.mul ?_)
    refine ((ContinuousOn.inv₀ continuousOn_id fun x hx ↦ ?_).sub continuousOn_const).pow 3
    simp only [id_eq]; linarith [hx.1]
  refine ⟨f, g, hf_symm, hf_not_hc, hg_hc, hf_cont.intervalIntegrable_of_Icc (by norm_num),
    ?_, ?_⟩ <;> dsimp only [f, g] <;> norm_num

end ProductInequalities

end Papers.arxiv_1711_08051
