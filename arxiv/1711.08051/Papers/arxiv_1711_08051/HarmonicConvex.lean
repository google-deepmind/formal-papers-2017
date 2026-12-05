module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shanhe Wu, Basharat Rehman Ali, Imran Abbas
   Baloch, Absar Ul Haq, "Inequalities related to Symmetrized Harmonic Convex Functions",
   arXiv:1711.08051 (v1), https://arxiv.org/abs/1711.08051. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Harmonic Convexity and Hermite–Hadamard Preliminaries

This module provides the self-contained classical Hermite–Hadamard double inequality and basic
theory of harmonically convex and harmonically concave real functions on subsets of `ℝ \ {0}`
used throughout the formalization of Wu–Ali–Baloch–Haq (`arXiv:1711.08051v1`), built directly on
Mathlib under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Classical Hermite–Hadamard: `hermiteHadamard_bounds_of_intervalIntegrable`.
- Harmonic convexity and concavity: `HarmonicallyConvexOn`, `harmonicallyConvexOn_def`,
  `harmonicallyConvexOn_iff`, `HarmonicallyConcaveOn`, `harmonicallyConcaveOn_def`,
  `harmonicallyConcaveOn_iff`, `harmonicallyConcaveOn_iff_neg`, `HarmonicallyConvexOn.apply_le`,
  `HarmonicallyConvexOn.harmonicMean_le`, `HarmonicallyConvexOn.add`, `HarmonicallyConvexOn.smul`.
- Reciprocal convexity duality and harmonic Hermite–Hadamard:
  `harmonicallyConvexOn_iff_convexOn_inv_Icc_pos`,
  `harmonicallyConvexOn_iff_convexOn_inv_Icc_neg`, `HarmonicallyConvexOn.mono_Icc_pos`,
  `intervalIntegrable_div_sq_of_zero_notMem`, `integral_div_sq_eq_integral_inv`,
  `HarmonicallyConvexOn.hermiteHadamard_bounds`, `HarmonicallyConcaveOn.hermiteHadamard_bounds`.

## Formalization notes

See `README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_1711_08051

/-! ### 1. Classical Hermite–Hadamard Inequality -/

section ClassicalHermiteHadamard

private lemma mapsTo_affine_unit_left {a b : ℝ} (hab : a ≤ b) :
    MapsTo (fun t : ℝ ↦ (1 - t) * a + t * b) (Icc 0 1) (Icc a b) := fun _ ht ↦
  ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩

private lemma mapsTo_affine_unit_right {a b : ℝ} (hab : a ≤ b) :
    MapsTo (fun t : ℝ ↦ t * a + (1 - t) * b) (Icc 0 1) (Icc a b) := fun _ ht ↦
  ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩

private lemma intervalIntegrable_affine_unit {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfi : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t : ℝ ↦ f ((1 - t) * a + t * b)) volume 0 1 ∧
      IntervalIntegrable (fun t : ℝ ↦ f (t * a + (1 - t) * b)) volume 0 1 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hlin (t : ℝ) : (1 - t) * a + t * b = (b - a) * t + a := by ring
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ f ((1 - t) * a + t * b)) volume 0 1 := by
    simp_rw [hlin]
    simpa [hne] using (hfi.comp_add_right a).comp_mul_left (c := b - a)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ f (t * a + (1 - t) * b)) volume 0 1 := by
    have hswap : (fun t : ℝ ↦ f (t * a + (1 - t) * b)) =
        fun t ↦ f ((1 - (1 - t)) * a + (1 - t) * b) := by ext t; ring_nf
    rw [hswap]; simpa using (hint1.comp_sub_left 1).symm
  exact ⟨hint1, hint2⟩

private lemma inv_sub_mul_integral_eq_symm_unit {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfi : IntervalIntegrable f volume a b) :
    (b - a)⁻¹ * ∫ x in a..b, f x =
      ∫ t in (0 : ℝ)..1, (f ((1 - t) * a + t * b) + f (t * a + (1 - t) * b)) / 2 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hlin (t : ℝ) : (1 - t) * a + t * b = (b - a) * t + a := by ring
  obtain ⟨hint1, hint2⟩ := intervalIntegrable_affine_unit hab hfi
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add hint1 hint2]
  have hi1 : ∫ t in (0 : ℝ)..1, f ((1 - t) * a + t * b) = (b - a)⁻¹ * ∫ x in a..b, f x := by
    simp_rw [hlin]; rw [intervalIntegral.integral_comp_mul_add f hne a]; simp [smul_eq_mul]
  have hi2 : ∫ t in (0 : ℝ)..1, f (t * a + (1 - t) * b) = (b - a)⁻¹ * ∫ x in a..b, f x := by
    have hswap : (fun t : ℝ ↦ f (t * a + (1 - t) * b)) =
        fun t ↦ f ((1 - (1 - t)) * a + (1 - t) * b) := by ext t; ring_nf
    rw [hswap, intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ f ((1 - u) * a + u * b)) 1]
    simpa using hi1
  rw [hi1, hi2]; ring

private lemma convex_symm_pointwise_bounds {f : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Icc a b) f) (ht : t ∈ Icc (0 : ℝ) 1) :
    f ((a + b) / 2) ≤ (f ((1 - t) * a + t * b) + f (t * a + (1 - t) * b)) / 2 ∧
      (f ((1 - t) * a + t * b) + f (t * a + (1 - t) * b)) / 2 ≤ (f a + f b) / 2 := by
  have hp1 := mapsTo_affine_unit_left hab ht; have hp2 := mapsTo_affine_unit_right hab ht
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩; have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hmid_eq : (2⁻¹ : ℝ) • ((1 - t) * a + t * b) + (2⁻¹ : ℝ) • (t * a + (1 - t) * b) =
      (a + b) / 2 := by simp only [smul_eq_mul]; ring
  have hlow := @hf.2 _ hp1 _ hp2 2⁻¹ 2⁻¹ (by positivity) (by positivity) (by ring)
  rw [hmid_eq, smul_eq_mul, smul_eq_mul] at hlow
  have hup1 := @hf.2 _ ha_mem _ hb_mem (1 - t) t (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hup2 := @hf.2 _ ha_mem _ hb_mem t (1 - t) ht.1 (sub_nonneg.mpr ht.2) (by ring)
  simp only [smul_eq_mul] at hup1 hup2
  exact ⟨by linarith, by linarith⟩

/-- Normalized classical Hermite–Hadamard double inequality under `IntervalIntegrable`: for `a < b`
and `f` convex on `[a, b]` and interval integrable on `a..b`,
`f ((a + b) / 2) ≤ (b - a)⁻¹ * ∫ x in a..b, f x ≤ (f a + f b) / 2`. -/
theorem hermiteHadamard_bounds_of_intervalIntegrable {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Icc a b) f) (hfi : IntervalIntegrable f volume a b) :
    f ((a + b) / 2) ≤ (b - a)⁻¹ * ∫ x in a..b, f x ∧
      (b - a)⁻¹ * ∫ x in a..b, f x ≤ (f a + f b) / 2 := by
  obtain ⟨hint1, hint2⟩ := intervalIntegrable_affine_unit hab hfi
  have hsymm_int : IntervalIntegrable
      (fun t : ℝ ↦ (f ((1 - t) * a + t * b) + f (t * a + (1 - t) * b)) / 2) volume 0 1 := by
    simpa only [div_eq_mul_inv] using (hint1.add hint2).mul_const (2⁻¹ : ℝ)
  rw [inv_sub_mul_integral_eq_symm_unit hab hfi]
  refine ⟨?_, ?_⟩
  · simpa using intervalIntegral.integral_mono_on zero_le_one
      intervalIntegrable_const hsymm_int fun t ht ↦
        (convex_symm_pointwise_bounds hab.le hf ht).1
  · simpa using intervalIntegral.integral_mono_on zero_le_one
      hsymm_int intervalIntegrable_const fun t ht ↦
        (convex_symm_pointwise_bounds hab.le hf ht).2

end ClassicalHermiteHadamard

/-! ### 2. Harmonically Convex and Harmonically Concave Functions -/

section Defs

/-- A real-valued function `f` is *harmonically convex* on `s ⊆ ℝ` if `0 ∉ s`, every harmonic
combination `x * y / (t * x + (1 - t) * y)` of points `x, y ∈ s` with `t ∈ [0, 1]` has nonzero
denominator and belongs to `s`, and
`f (x * y / (t * x + (1 - t) * y)) ≤ t * f y + (1 - t) * f x`. -/
@[expose] def HarmonicallyConvexOn (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  (0 : ℝ) ∉ s ∧
    (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      t * x + (1 - t) * y ≠ 0 ∧ x * y / (t * x + (1 - t) * y) ∈ s) ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      f (x * y / (t * x + (1 - t) * y)) ≤ t * f y + (1 - t) * f x

/-- Definitional unfolding of `HarmonicallyConvexOn`. -/
theorem harmonicallyConvexOn_def (s : Set ℝ) (f : ℝ → ℝ) :
    HarmonicallyConvexOn s f =
      ((0 : ℝ) ∉ s ∧
        (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          t * x + (1 - t) * y ≠ 0 ∧ x * y / (t * x + (1 - t) * y) ∈ s) ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          f (x * y / (t * x + (1 - t) * y)) ≤ t * f y + (1 - t) * f x) := rfl

/-- Characterization of `HarmonicallyConvexOn`. -/
@[grind =]
theorem harmonicallyConvexOn_iff {s : Set ℝ} {f : ℝ → ℝ} :
    HarmonicallyConvexOn s f ↔
      (0 : ℝ) ∉ s ∧
        (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          t * x + (1 - t) * y ≠ 0 ∧ x * y / (t * x + (1 - t) * y) ∈ s) ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          f (x * y / (t * x + (1 - t) * y)) ≤ t * f y + (1 - t) * f x := Iff.rfl

/-- A real-valued function `f` is *harmonically concave* on `s ⊆ ℝ` if `0 ∉ s`, `s` is
harmonically closed, and `t * f y + (1 - t) * f x ≤ f (x * y / (t * x + (1 - t) * y))` for all
`x, y ∈ s` and `t ∈ [0, 1]`. -/
@[expose] def HarmonicallyConcaveOn (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  (0 : ℝ) ∉ s ∧
    (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      t * x + (1 - t) * y ≠ 0 ∧ x * y / (t * x + (1 - t) * y) ∈ s) ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      t * f y + (1 - t) * f x ≤ f (x * y / (t * x + (1 - t) * y))

/-- Definitional unfolding of `HarmonicallyConcaveOn`. -/
theorem harmonicallyConcaveOn_def (s : Set ℝ) (f : ℝ → ℝ) :
    HarmonicallyConcaveOn s f =
      ((0 : ℝ) ∉ s ∧
        (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          t * x + (1 - t) * y ≠ 0 ∧ x * y / (t * x + (1 - t) * y) ∈ s) ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          t * f y + (1 - t) * f x ≤ f (x * y / (t * x + (1 - t) * y))) := rfl

/-- Characterization of `HarmonicallyConcaveOn`. -/
@[grind =]
theorem harmonicallyConcaveOn_iff {s : Set ℝ} {f : ℝ → ℝ} :
    HarmonicallyConcaveOn s f ↔
      (0 : ℝ) ∉ s ∧
        (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          t * x + (1 - t) * y ≠ 0 ∧ x * y / (t * x + (1 - t) * y) ∈ s) ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          t * f y + (1 - t) * f x ≤ f (x * y / (t * x + (1 - t) * y)) := Iff.rfl

/-- Negation duality: `f` is harmonically concave on `s` iff `-f` is harmonically convex on `s`. -/
theorem harmonicallyConcaveOn_iff_neg {s : Set ℝ} {f : ℝ → ℝ} :
    HarmonicallyConcaveOn s f ↔ HarmonicallyConvexOn s (-f) := by
  rw [harmonicallyConcaveOn_iff, harmonicallyConvexOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ ?_
  simp only [Pi.neg_apply]
  constructor <;> intro h <;> linarith

/-- Pointwise inequality extracted from `HarmonicallyConvexOn`. -/
theorem HarmonicallyConvexOn.apply_le {s : Set ℝ} {f : ℝ → ℝ} (hf : HarmonicallyConvexOn s f)
    {x y t : ℝ} (hx : x ∈ s) (hy : y ∈ s) (ht : t ∈ Icc (0 : ℝ) 1) :
    f (x * y / (t * x + (1 - t) * y)) ≤ t * f y + (1 - t) * f x :=
  hf.2.2 hx hy ht

/-- Harmonic-mean midpoint bound `f (2 * x * y / (x + y)) ≤ (f x + f y) / 2` for harmonically
convex functions. -/
theorem HarmonicallyConvexOn.harmonicMean_le {s : Set ℝ} {f : ℝ → ℝ}
    (hf : HarmonicallyConvexOn s f) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    f (2 * x * y / (x + y)) ≤ (f x + f y) / 2 := by
  have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := hf.2.2 hx hy h12
  have harg : x * y / ((1 / 2 : ℝ) * x + (1 - 1 / 2) * y) = 2 * x * y / (x + y) := by
    rw [show (1 / 2 : ℝ) * x + (1 - 1 / 2) * y = (x + y) / 2 by ring, div_div_eq_mul_div]
    ring
  rw [harg] at h
  linarith

/-- Sum of two harmonically convex functions on `s` is harmonically convex on `s`. -/
theorem HarmonicallyConvexOn.add {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : HarmonicallyConvexOn s f) (hg : HarmonicallyConvexOn s g) :
    HarmonicallyConvexOn s (f + g) :=
  ⟨hf.1, hf.2.1, fun _ hx _ hy _ ht ↦ by
    simp only [Pi.add_apply]
    linarith [hf.2.2 hx hy ht, hg.2.2 hx hy ht]⟩

/-- Scaling a harmonically convex function by a nonnegative constant preserves harmonic
convexity. -/
theorem HarmonicallyConvexOn.smul {s : Set ℝ} {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : HarmonicallyConvexOn s f) : HarmonicallyConvexOn s (c • f) :=
  ⟨hf.1, hf.2.1, fun _ hx _ hy _ ht ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    have h := mul_le_mul_of_nonneg_left (hf.2.2 hx hy ht) hc
    linarith⟩

end Defs

/-! ### 3. Inversion Duality and Harmonic Hermite–Hadamard Double Inequality -/

section InversionAndHermiteHadamard

private lemma inv_le_inv_neg {x y : ℝ} (hx : x < 0) (hy : y < 0) (h : x ≤ y) : y⁻¹ ≤ x⁻¹ :=
  (inv_le_inv_of_neg hy hx).mpr h

private lemma inv_lt_inv_neg {x y : ℝ} (hx : x < 0) (hy : y < 0) (h : x < y) : y⁻¹ < x⁻¹ :=
  (inv_lt_inv_of_neg hy hx).mpr h

private lemma harmonic_comb_mem_Icc_pos {a b x y t : ℝ} (ha : 0 < a)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    t * x + (1 - t) * y ≠ 0 ∧ x * y / (t * x + (1 - t) * y) ∈ Icc a b := by
  have hx_pos : 0 < x := ha.trans_le hx.1
  have hy_pos : 0 < y := ha.trans_le hy.1
  have hden_pos : 0 < t * x + (1 - t) * y := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using hy_pos
    · exact add_pos_of_pos_of_nonneg (mul_pos ht_pos hx_pos)
        (mul_nonneg (sub_nonneg.mpr ht.2) hy_pos.le)
  refine ⟨hden_pos.ne', ⟨?_, ?_⟩⟩
  · rw [le_div_iff₀ hden_pos]
    have h1 : t * a * x ≤ t * y * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy.1 ht.1) hx_pos.le
    have h2 : (1 - t) * a * y ≤ (1 - t) * x * y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr ht.2)) hy_pos.le
    linarith
  · rw [div_le_iff₀ hden_pos]
    have h1 : t * x * y ≤ t * x * b :=
      mul_le_mul_of_nonneg_left hy.2 (mul_nonneg ht.1 hx_pos.le)
    have h2 : (1 - t) * x * y ≤ (1 - t) * b * y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht.2)) hy_pos.le
    linarith

private lemma harmonic_comb_mem_Icc_neg {a b x y t : ℝ} (hb : b < 0)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    t * x + (1 - t) * y ≠ 0 ∧ x * y / (t * x + (1 - t) * y) ∈ Icc a b := by
  have hpos_a : 0 < -b := neg_pos.mpr hb
  have hnx : -x ∈ Icc (-b) (-a) := ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
  have hny : -y ∈ Icc (-b) (-a) := ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩
  obtain ⟨hden, hmem⟩ := harmonic_comb_mem_Icc_pos hpos_a hnx hny ht
  have hden' : t * x + (1 - t) * y ≠ 0 := by
    intro h0
    apply hden
    linarith
  have heq : (-x) * (-y) / (t * (-x) + (1 - t) * (-y)) = -(x * y / (t * x + (1 - t) * y)) := by
    rw [show (-x) * (-y) = x * y by ring,
      show t * (-x) + (1 - t) * (-y) = -(t * x + (1 - t) * y) by ring, div_neg]
  rw [heq] at hmem
  exact ⟨hden', ⟨by linarith [hmem.2], by linarith [hmem.1]⟩⟩

/-- Inversion duality on positive intervals: for `0 < a ≤ b`, `f` is harmonically convex on `[a, b]`
iff `u ↦ f u⁻¹` is convex on `[b⁻¹, a⁻¹]`. -/
theorem harmonicallyConvexOn_iff_convexOn_inv_Icc_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℝ} :
    HarmonicallyConvexOn (Icc a b) f ↔ ConvexOn ℝ (Icc b⁻¹ a⁻¹) (fun u ↦ f u⁻¹) := by
  have hb : 0 < b := ha.trans_le hab
  have h0_not_mem : (0 : ℝ) ∉ Icc a b := fun h ↦ (ha.trans_le h.1).false
  constructor
  · intro hf
    refine ⟨convex_Icc _ _, fun u hu v hv s t hs ht hst ↦ ?_⟩
    have hu_pos : 0 < u := (inv_pos.mpr hb).trans_le hu.1
    have hv_pos : 0 < v := (inv_pos.mpr hb).trans_le hv.1
    have hxu : u⁻¹ ∈ Icc a b :=
      ⟨(le_inv_comm₀ ha hu_pos).mpr hu.2, (inv_le_comm₀ hb hu_pos).mp hu.1⟩
    have hyv : v⁻¹ ∈ Icc a b :=
      ⟨(le_inv_comm₀ ha hv_pos).mpr hv.2, (inv_le_comm₀ hb hv_pos).mp hv.1⟩
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs, by linarith⟩
    have ht_eq : 1 - s = t := by linarith
    have harg : (s * u + t * v)⁻¹ = v⁻¹ * u⁻¹ / (s * v⁻¹ + (1 - s) * u⁻¹) := by
      rw [ht_eq]
      field_simp [hu_pos.ne', hv_pos.ne']
    have hle := hf.2.2 hyv hxu hs_mem
    simp only [smul_eq_mul]
    rw [harg, ht_eq]
    rwa [ht_eq] at hle
  · intro hconv
    refine ⟨h0_not_mem, fun x hx y hy t ht ↦ harmonic_comb_mem_Icc_pos ha hx hy ht,
      fun x hx y hy t ht ↦ ?_⟩
    have hx_pos : 0 < x := ha.trans_le hx.1
    have hy_pos : 0 < y := ha.trans_le hy.1
    have hxi : x⁻¹ ∈ Icc b⁻¹ a⁻¹ :=
      ⟨inv_anti₀ hx_pos hx.2, inv_anti₀ ha hx.1⟩
    have hyi : y⁻¹ ∈ Icc b⁻¹ a⁻¹ :=
      ⟨inv_anti₀ hy_pos hy.2, inv_anti₀ ha hy.1⟩
    have hle := hconv.2 hyi hxi ht.1 (sub_nonneg.mpr ht.2) (by ring)
    simp only [smul_eq_mul, inv_inv] at hle
    have harg : (t * y⁻¹ + (1 - t) * x⁻¹)⁻¹ = x * y / (t * x + (1 - t) * y) := by
      field_simp [hx_pos.ne', hy_pos.ne']
    rwa [harg] at hle

/-- Inversion duality on negative intervals: for `a ≤ b < 0`, `f` is harmonically convex on `[a, b]`
iff `u ↦ f u⁻¹` is convex on `[b⁻¹, a⁻¹]`. -/
theorem harmonicallyConvexOn_iff_convexOn_inv_Icc_neg {a b : ℝ} (hab : a ≤ b) (hb : b < 0)
    {f : ℝ → ℝ} :
    HarmonicallyConvexOn (Icc a b) f ↔ ConvexOn ℝ (Icc b⁻¹ a⁻¹) (fun u ↦ f u⁻¹) := by
  have ha : a < 0 := hab.trans_lt hb
  have h0_not_mem : (0 : ℝ) ∉ Icc a b := fun h ↦ (h.2.trans_lt hb).false
  constructor
  · intro hf
    refine ⟨convex_Icc _ _, fun u hu v hv s t hs ht hst ↦ ?_⟩
    have hu_neg : u < 0 := hu.2.trans_lt (inv_lt_zero.mpr ha)
    have hv_neg : v < 0 := hv.2.trans_lt (inv_lt_zero.mpr ha)
    have hxu : u⁻¹ ∈ Icc a b :=
      ⟨by simpa using inv_le_inv_neg hu_neg (inv_lt_zero.mpr ha) hu.2,
        by simpa using inv_le_inv_neg (inv_lt_zero.mpr hb) hu_neg hu.1⟩
    have hyv : v⁻¹ ∈ Icc a b :=
      ⟨by simpa using inv_le_inv_neg hv_neg (inv_lt_zero.mpr ha) hv.2,
        by simpa using inv_le_inv_neg (inv_lt_zero.mpr hb) hv_neg hv.1⟩
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs, by linarith⟩
    have ht_eq : 1 - s = t := by linarith
    have harg : (s * u + t * v)⁻¹ = v⁻¹ * u⁻¹ / (s * v⁻¹ + (1 - s) * u⁻¹) := by
      rw [ht_eq]
      field_simp [hu_neg.ne, hv_neg.ne]
    have hle := hf.2.2 hyv hxu hs_mem
    simp only [smul_eq_mul]
    rw [harg, ht_eq]
    rwa [ht_eq] at hle
  · intro hconv
    refine ⟨h0_not_mem, fun x hx y hy t ht ↦ harmonic_comb_mem_Icc_neg hb hx hy ht,
      fun x hx y hy t ht ↦ ?_⟩
    have hx_neg : x < 0 := hx.2.trans_lt hb
    have hy_neg : y < 0 := hy.2.trans_lt hb
    have hxi : x⁻¹ ∈ Icc b⁻¹ a⁻¹ :=
      ⟨inv_le_inv_neg hx_neg hb hx.2, inv_le_inv_neg ha hx_neg hx.1⟩
    have hyi : y⁻¹ ∈ Icc b⁻¹ a⁻¹ :=
      ⟨inv_le_inv_neg hy_neg hb hy.2, inv_le_inv_neg ha hy_neg hy.1⟩
    have hle := hconv.2 hyi hxi ht.1 (sub_nonneg.mpr ht.2) (by ring)
    simp only [smul_eq_mul, inv_inv] at hle
    have harg : (t * y⁻¹ + (1 - t) * x⁻¹)⁻¹ = x * y / (t * x + (1 - t) * y) := by
      field_simp [hx_neg.ne, hy_neg.ne]
    rwa [harg] at hle

/-- Monotonicity of `HarmonicallyConvexOn` onto a positive subinterval `[a, b] ⊆ s`. -/
theorem HarmonicallyConvexOn.mono_Icc_pos {s : Set ℝ} {f : ℝ → ℝ}
    (hf : HarmonicallyConvexOn s f) {a b : ℝ} (ha : 0 < a) (hsub : Icc a b ⊆ s) :
    HarmonicallyConvexOn (Icc a b) f :=
  ⟨fun h0 ↦ (ha.trans_le h0.1).false,
    fun _ hx _ hy _ ht ↦ harmonic_comb_mem_Icc_pos ha hx hy ht,
    fun _ hx _ hy _ ht ↦ hf.2.2 (hsub hx) (hsub hy) ht⟩

/-- When `0 ∉ [a, b]` (`a ≤ b`), interval integrability of `f` on `a..b` implies interval
integrability of `x ↦ f x / x ^ 2` on `a..b`. -/
theorem intervalIntegrable_div_sq_of_zero_notMem {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (h0 : (0 : ℝ) ∉ Icc a b) (hfi : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x : ℝ ↦ f x / x ^ 2) volume a b := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (uIcc a b) := by
    rw [uIcc_of_le hab]
    refine ContinuousOn.inv₀ (continuousOn_id.pow 2) fun x hx ↦ pow_ne_zero 2 ?_
    rintro rfl
    exact h0 hx
  simpa only [div_eq_mul_inv, mul_comm (f _)] using hfi.continuousOn_mul hcont

/-- Reciprocal Jacobian formula on intervals avoiding `0`: for `a < b` with `0 ∉ [a, b]`,
`b⁻¹ < a⁻¹` and `∫ x in a..b, f x / x ^ 2 = ∫ u in b⁻¹..a⁻¹, f u⁻¹`, together with exact
equivalence of `IntervalIntegrable`. -/
theorem integral_div_sq_eq_integral_inv {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (h0 : (0 : ℝ) ∉ Icc a b) :
    b⁻¹ < a⁻¹ ∧
      (IntervalIntegrable (fun x : ℝ ↦ f x / x ^ 2) volume a b ↔
        IntervalIntegrable (fun u : ℝ ↦ f u⁻¹) volume b⁻¹ a⁻¹) ∧
      (∫ x in a..b, f x / x ^ 2) = ∫ u in b⁻¹..a⁻¹, f u⁻¹ := by
  have hsign : 0 < a ∨ b < 0 := by
    by_contra! h
    exact h0 ⟨h.1, h.2⟩
  have hba_inv : b⁻¹ < a⁻¹ := by
    rcases hsign with ha | hb
    · exact inv_strictAnti₀ ha hab
    · exact inv_lt_inv_neg (hab.trans hb) hb hab
  have hu_ne : ∀ u ∈ Ioo b⁻¹ a⁻¹, u ≠ 0 := by
    intro u hu rfl
    rcases hsign with ha | hb
    · exact ((inv_pos.mpr (ha.trans hab)).trans hu.1).false
    · exact (hu.2.trans (inv_lt_zero.mpr (hab.trans hb))).false
  have himg : Inv.inv '' Ioo b⁻¹ a⁻¹ = Ioo a b := by
    ext x
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      rcases hsign with ha | hb
      · have hu_pos : 0 < u := (inv_pos.mpr (ha.trans hab)).trans hu1
        exact ⟨(lt_inv_comm₀ ha hu_pos).mpr hu2, (inv_lt_comm₀ (ha.trans hab) hu_pos).mp hu1⟩
      · have hu_neg : u < 0 := hu2.trans (inv_lt_zero.mpr (hab.trans hb))
        exact ⟨by simpa using inv_lt_inv_neg hu_neg (inv_lt_zero.mpr (hab.trans hb)) hu2,
          by simpa using inv_lt_inv_neg (inv_lt_zero.mpr hb) hu_neg hu1⟩
    · rintro ⟨hx1, hx2⟩
      refine ⟨x⁻¹, ?_, inv_inv x⟩
      rcases hsign with ha | hb
      · exact ⟨inv_strictAnti₀ (ha.trans hx1) hx2, inv_strictAnti₀ ha hx1⟩
      · exact ⟨inv_lt_inv_neg (hx2.trans hb) hb hx2,
          inv_lt_inv_neg (hab.trans hb) (hx2.trans hb) hx1⟩
  have hder : ∀ u ∈ Ioo b⁻¹ a⁻¹,
      HasDerivWithinAt Inv.inv (-(u ^ 2)⁻¹) (Ioo b⁻¹ a⁻¹) u :=
    fun u hu ↦ (hasDerivAt_inv (hu_ne u hu)).hasDerivWithinAt
  have hinj : InjOn (Inv.inv : ℝ → ℝ) (Ioo b⁻¹ a⁻¹) := inv_injective.injOn
  have hcongr_int : EqOn (fun u : ℝ ↦ |-(u ^ 2)⁻¹| • (f u⁻¹ / u⁻¹ ^ 2))
      (fun u : ℝ ↦ f u⁻¹) (Ioo b⁻¹ a⁻¹) := fun u hu ↦ by
    have hune := hu_ne u hu
    simp only [abs_neg, abs_inv, abs_sq, smul_eq_mul, inv_pow]
    field_simp [hune]
  have hint_iff : IntegrableOn (fun x : ℝ ↦ f x / x ^ 2) (Ioo a b) ↔
      IntegrableOn (fun u : ℝ ↦ f u⁻¹) (Ioo b⁻¹ a⁻¹) := by
    rw [← himg,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hder hinj]
    exact integrableOn_congr_fun hcongr_int measurableSet_Ioo
  have hval : (∫ x in Ioo a b, f x / x ^ 2) = ∫ u in Ioo b⁻¹ a⁻¹, f u⁻¹ := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj]
    exact setIntegral_congr_fun measurableSet_Ioo hcongr_int
  refine ⟨hba_inv, ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le,
      intervalIntegrable_iff_integrableOn_Ioo_of_le hba_inv.le]
    exact hint_iff
  · rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hba_inv.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact hval

/-- İşcan's harmonic Hermite–Hadamard double inequality: for `a < b` with `0 ∉ [a, b]`, if `f` is
harmonically convex on `[a, b]` and interval integrable on `a..b`, then
`f (2 * a * b / (a + b)) ≤ a * b / (b - a) * ∫ x in a..b, f x / x ^ 2 ≤ (f a + f b) / 2`. -/
theorem HarmonicallyConvexOn.hermiteHadamard_bounds {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : HarmonicallyConvexOn (Icc a b) f) (hfi : IntervalIntegrable f volume a b) :
    f (2 * a * b / (a + b)) ≤ a * b / (b - a) * (∫ x in a..b, f x / x ^ 2) ∧
      a * b / (b - a) * (∫ x in a..b, f x / x ^ 2) ≤ (f a + f b) / 2 := by
  have h0 : (0 : ℝ) ∉ Icc a b := hf.1
  have hsign : 0 < a ∨ b < 0 := by
    by_contra! h
    exact h0 ⟨h.1, h.2⟩
  have hconv : ConvexOn ℝ (Icc b⁻¹ a⁻¹) (fun u ↦ f u⁻¹) := by
    rcases hsign with ha | hb
    · exact (harmonicallyConvexOn_iff_convexOn_inv_Icc_pos ha hab.le).mp hf
    · exact (harmonicallyConvexOn_iff_convexOn_inv_Icc_neg hab.le hb).mp hf
  obtain ⟨hba_inv, hint_iff, hval⟩ := integral_div_sq_eq_integral_inv (f := f) hab h0
  have hdiv_int := intervalIntegrable_div_sq_of_zero_notMem hab.le h0 hfi
  have hu_int : IntervalIntegrable (fun u : ℝ ↦ f u⁻¹) volume b⁻¹ a⁻¹ :=
    hint_iff.mp hdiv_int
  have hhh := hermiteHadamard_bounds_of_intervalIntegrable hba_inv hconv hu_int
  have ha_ne : a ≠ 0 := by rintro rfl; exact h0 ⟨le_rfl, hab.le⟩
  have hb_ne : b ≠ 0 := by rintro rfl; exact h0 ⟨hab.le, le_rfl⟩
  have hmid : ((b⁻¹ + a⁻¹) / 2)⁻¹ = 2 * a * b / (a + b) := by
    field_simp [ha_ne, hb_ne]
  have hlen : (a⁻¹ - b⁻¹)⁻¹ = a * b / (b - a) := by
    field_simp [ha_ne, hb_ne]
  rw [hmid, hlen, ← hval, inv_inv, inv_inv, add_comm (f b) (f a)] at hhh
  exact hhh

/-- Reversed harmonic Hermite–Hadamard double inequality for harmonically concave functions. -/
theorem HarmonicallyConcaveOn.hermiteHadamard_bounds {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : HarmonicallyConcaveOn (Icc a b) f) (hfi : IntervalIntegrable f volume a b) :
    (f a + f b) / 2 ≤ a * b / (b - a) * (∫ x in a..b, f x / x ^ 2) ∧
      a * b / (b - a) * (∫ x in a..b, f x / x ^ 2) ≤ f (2 * a * b / (a + b)) := by
  have hneg := (harmonicallyConcaveOn_iff_neg.mp hf).hermiteHadamard_bounds hab hfi.neg
  have hdiv : (∫ x in a..b, (-f) x / x ^ 2) = -∫ x in a..b, f x / x ^ 2 := by
    simp only [Pi.neg_apply, neg_div, intervalIntegral.integral_neg]
  rw [hdiv] at hneg
  simp only [Pi.neg_apply] at hneg
  exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩

end InversionAndHermiteHadamard

end Papers.arxiv_1711_08051
