module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shanhe Wu, Basharat Rehman Ali, Imran Abbas
   Baloch, Absar Ul Haq, "Inequalities related to Symmetrized Harmonic Convex Functions",
   arXiv:1711.08051 (v1), https://arxiv.org/abs/1711.08051. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1711_08051.HarmonicConvex
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Symmetrized Harmonic Convexity, Regularity, and Hermite–Hadamard Inequalities

This module formalizes the foundational definitions, automatic regularity properties, harmonic
mirror involution and Jacobian identities, symmetrical and anti-symmetrical transforms, and the
Hermite–Hadamard double inequality for symmetrized harmonically convex functions from Section 1 and
Section 2 (through Theorem 1) of Wu–Ali–Baloch–Haq (`arXiv:1711.08051v1`). All results are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Section 1 & regularity:
  `hermiteHadamard_bounds_ne`, `zero_notMem_Icc_dichotomy`, `harmonicallyConvexOn_bounds`,
  `harmonicallyConvexOn_continuousOn_Ioo`, `harmonicallyConvexOn_intervalIntegrable`,
  `harmonicallyConvexOn_intervalIntegrable_subinterval`,
  `harmonicallyConvexOn_div_sq_intervalIntegrable`,
  `harmonicallyConvexOn_div_sq_intervalIntegrable_subinterval`,
  `harmonicallyConcaveOn_bounds`, `harmonicallyConcaveOn_continuousOn_Ioo`,
  `harmonicallyConcaveOn_intervalIntegrable`, `harmonicallyConvexOn_hermiteHadamard_bounds_ne`.
- Harmonic mirror involution & Jacobian identities:
  `harmonicMirror`, `harmonicMirror_def`, `harmonicMirror_apply`, `harmonicMirror_denom_pos`,
  `harmonicMirror_inv`, `harmonicMirror_mem_Icc`, `harmonicMirror_mem_Ioo`,
  `harmonicMirror_involutive`, `harmonicMirror_left`, `harmonicMirror_right`,
  `harmonicMirror_harmonicMean`, `harmonicMirror_eq_self_iff`, `harmonicMirror_harmonicComb`,
  `hasDerivAt_harmonicMirror`, `intervalIntegrable_comp_harmonicMirror_mul_deriv_iff`,
  `integral_comp_harmonicMirror_mul_deriv`, `intervalIntegrable_comp_harmonicMirror_iff`,
  `intervalIntegrable_comp_harmonicMirror_div_sq`,
  `integral_comp_harmonicMirror_div_sq_subinterval`, `integral_comp_harmonicMirror_div_sq`.
- Symmetrical & anti-symmetrical transforms:
  `symmHarmonicTransform`, `symmHarmonicTransform_def`, `symmHarmonicTransform_apply`,
  `antiSymmHarmonicTransform`, `antiSymmHarmonicTransform_def`, `antiSymmHarmonicTransform_apply`,
  `symmHarmonicTransform_add_antiSymmHarmonicTransform`,
  `symmHarmonicTransform_harmonicMirror`, `antiSymmHarmonicTransform_harmonicMirror`,
  `symmHarmonicTransform_idem`, `integral_symmHarmonicTransform_div_sq`.
- Symmetrized harmonic convexity, logarithm erratum disproof, strict inclusion, and Theorem 1:
  `SymmHarmonicallyConvexOn`, `SymmHarmonicallyConcaveOn`, `symmHarmonicallyConcaveOn_iff_neg`,
  `HarmonicallyConvexOn.symmHarmonicallyConvexOn`,
  `HarmonicallyConcaveOn.symmHarmonicallyConcaveOn`, `not_harmonicallyConvexOn_neg_log_Ioi`,
  `not_harmonicallyConvexOn_neg_log_Icc`, `symmHarmonicallyConcaveOn_neg_log_Icc`,
  `not_symmHarmonicallyConvexOn_neg_log_Icc`,
  `harmonicallyConvexOn_ssubset_symmHarmonicallyConvexOn`,
  `HarmonicallyPConvexOn`, `HarmonicallyPConcaveOn`,
  `SymmHarmonicallyPConvexOn`, `SymmHarmonicallyPConcaveOn`,
  `SymmHarmonicallyConvexOn.hermiteHadamard_bounds`,
  `SymmHarmonicallyConcaveOn.hermiteHadamard_bounds`.

## Source correspondence

- `IABBRAAH.tex`, Section 1 (lines 66–77):
  - Eq. (1.1) (lines 68–70): `hermiteHadamard_bounds_ne`.
  - Eq. (1.2) (lines 73–75): `harmonicallyConvexOn_hermiteHadamard_bounds_ne`.
- `IABBRAAH.tex`, Section 2 (lines 78–142):
  - Eq. (2.1) and Eq. (2.2) (lines 79–87): `harmonicMirror`,
    `symmHarmonicTransform`, `antiSymmHarmonicTransform`,
    `symmHarmonicTransform_add_antiSymmHarmonicTransform`.
  - Preservation under symmetrization (lines 88–95): `harmonicMirror_harmonicComb`,
    `HarmonicallyConvexOn.symmHarmonicallyConvexOn`.
  - Counterexample `f(x) = -ln(x)` (lines 97–111): `not_harmonicallyConvexOn_neg_log_Ioi`,
    `not_harmonicallyConvexOn_neg_log_Icc`, `symmHarmonicallyConcaveOn_neg_log_Icc`,
    `not_symmHarmonicallyConvexOn_neg_log_Icc`.
  - Definition 1 (lines 113–115): `SymmHarmonicallyConvexOn`, `SymmHarmonicallyConcaveOn`.
  - Eq. (2.3) (lines 117–122): `harmonicallyConvexOn_ssubset_symmHarmonicallyConvexOn`.
  - Definition 2 (lines 123–125): `HarmonicallyPConvexOn`, `HarmonicallyPConcaveOn`,
    `SymmHarmonicallyPConvexOn`, `SymmHarmonicallyPConcaveOn`.
  - Theorem 1 (lines 126–142): `SymmHarmonicallyConvexOn.hermiteHadamard_bounds`.

## Formalization notes

- `IABBRAAH.tex`, lines 100–111 (`arXiv:1711.08051v1`): For `f(x) = -ln(x)` on `[a, b] ⊂ (0, ∞)`
  and `u ∈ [b⁻¹, a⁻¹]`, `f(1/u) = ln(u)` and `f(φ(1/u)) = ln((a + b - a*b*u)/(a*b))` give
  `F(u) = f^˘(1/u) = 1/2 * ln(u*(a + b - a*b*u)/(a*b))` with
  `F''(u) = -1/2 * (u⁻² + (a*b/(a + b - a*b*u))^2) < 0` (line 101 omits `x` in the denominator and
  line 109 omits the minus sign on `F''`). Thus `x ↦ -ln(x)` is symmetrized harmonically concave
  and not symmetrized harmonically convex on `[a, b]` whenever `0 < a < b`
  (`symmHarmonicallyConcaveOn_neg_log_Icc`, `not_symmHarmonicallyConvexOn_neg_log_Icc`). See
  `README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_1711_08051

/-! ### 1. Classical Hermite–Hadamard (`a ≠ b`) and Regularity of Harmonically Convex Functions -/

section SectionOneAndRegularity

/-- Classical Hermite–Hadamard double inequality for `a ≠ b`: if `f : ℝ → ℝ` is convex on `ℝ`
and `a ≠ b`, then `f ((a + b) / 2) ≤ (1 / (b - a)) * ∫ t in a..b, f t ≤ (f a + f b) / 2`. -/
theorem hermiteHadamard_bounds_ne {f : ℝ → ℝ} {a b : ℝ} (hf : ConvexOn ℝ univ f) (hab : a ≠ b) :
    f ((a + b) / 2) ≤ 1 / (b - a) * (∫ t in a..b, f t) ∧
      1 / (b - a) * (∫ t in a..b, f t) ≤ (f a + f b) / 2 := by
  have hcont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  rcases hab.lt_or_gt with hlt | hgt
  · simpa only [one_div] using hermiteHadamard_bounds_of_intervalIntegrable hlt
      (hf.subset (subset_univ _) (convex_Icc a b)) (hcont.intervalIntegrable a b)
  · have hhh := hermiteHadamard_bounds_of_intervalIntegrable hgt
      (hf.subset (subset_univ _) (convex_Icc b a)) (hcont.intervalIntegrable b a)
    have hcoeff : 1 / (b - a) * (∫ t in a..b, f t) = (a - b)⁻¹ * ∫ t in b..a, f t := by
      rw [intervalIntegral.integral_symm b a, one_div, show b - a = -(a - b) by ring,
        inv_neg, neg_mul_neg]
    rw [hcoeff, add_comm a b, add_comm (f a) (f b)]
    exact hhh

/-- Auxiliary sign dichotomy for a nonempty closed interval `[a, b]` avoiding `0`. -/
theorem zero_notMem_Icc_dichotomy {a b : ℝ} (hab : a ≤ b) (h0 : (0 : ℝ) ∉ Icc a b) :
    (0 < a ∨ b < 0) ∧ a ≠ 0 ∧ b ≠ 0 ∧ 0 < a * b ∧ a + b ≠ 0 := by
  have hsign : 0 < a ∨ b < 0 := by by_contra! h; exact h0 ⟨h.1, h.2⟩
  rcases hsign with ha | hb
  · have hb : 0 < b := ha.trans_le hab
    exact ⟨Or.inl ha, ha.ne', hb.ne', mul_pos ha hb, (add_pos ha hb).ne'⟩
  · have ha : a < 0 := hab.trans_lt hb
    exact ⟨Or.inr hb, ha.ne, hb.ne, mul_pos_of_neg_of_neg ha hb, (add_neg ha hb).ne⟩

private lemma convexOn_inv_of_harmonicallyConvexOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : HarmonicallyConvexOn (Icc a b) f) :
    ConvexOn ℝ (Icc b⁻¹ a⁻¹) (fun u : ℝ ↦ f u⁻¹) := by
  rcases (zero_notMem_Icc_dichotomy hab hf.1).1 with ha | hb
  · exact (harmonicallyConvexOn_iff_convexOn_inv_Icc_pos ha hab).mp hf
  · exact (harmonicallyConvexOn_iff_convexOn_inv_Icc_neg hab hb).mp hf

private lemma inv_le_inv_of_zero_notMem_Icc {a b : ℝ} (hab : a ≤ b) (h0 : (0 : ℝ) ∉ Icc a b) :
    b⁻¹ ≤ a⁻¹ := by
  rcases (zero_notMem_Icc_dichotomy hab h0).1 with ha | hb
  · exact inv_anti₀ ha hab
  · exact (inv_le_inv_of_neg hb (hab.trans_lt hb)).mpr hab

private lemma inv_lt_inv_of_zero_notMem_Icc {a b : ℝ} (hab : a < b) (h0 : (0 : ℝ) ∉ Icc a b) :
    b⁻¹ < a⁻¹ := by
  rcases (zero_notMem_Icc_dichotomy hab.le h0).1 with ha | hb
  · exact inv_strictAnti₀ ha hab
  · exact (inv_lt_inv_of_neg hb (hab.trans hb)).mpr hab

private lemma inv_mem_Icc_of_mem_Icc {a b x : ℝ} (hab : a ≤ b) (h0 : (0 : ℝ) ∉ Icc a b)
    (hx : x ∈ Icc a b) : x⁻¹ ∈ Icc b⁻¹ a⁻¹ := by
  rcases (zero_notMem_Icc_dichotomy hab h0).1 with ha | hb
  · exact ⟨inv_anti₀ (ha.trans_le hx.1) hx.2, inv_anti₀ ha hx.1⟩
  · have hx_neg : x < 0 := hx.2.trans_lt hb
    exact ⟨(inv_le_inv_of_neg hb hx_neg).mpr hx.2,
      (inv_le_inv_of_neg hx_neg (hab.trans_lt hb)).mpr hx.1⟩

private lemma inv_mem_Ioo_of_mem_Ioo {a b x : ℝ} (hab : a < b) (h0 : (0 : ℝ) ∉ Icc a b)
    (hx : x ∈ Ioo a b) : x⁻¹ ∈ Ioo b⁻¹ a⁻¹ := by
  rcases (zero_notMem_Icc_dichotomy hab.le h0).1 with ha | hb
  · exact ⟨inv_strictAnti₀ (ha.trans hx.1) hx.2, inv_strictAnti₀ ha hx.1⟩
  · have hx_neg : x < 0 := hx.2.trans hb
    exact ⟨(inv_lt_inv_of_neg hb hx_neg).mpr hx.2,
      (inv_lt_inv_of_neg hx_neg (hab.trans hb)).mpr hx.1⟩

private lemma convexOn_Icc_bounds {g : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hg : ConvexOn ℝ (Icc u v) g) {s : ℝ} (hs : s ∈ Icc u v) :
    2 * g ((u + v) / 2) - max (g u) (g v) ≤ g s ∧ g s ≤ max (g u) (g v) := by
  have hup : ∀ w ∈ Icc u v, g w ≤ max (g u) (g v) := fun w hw ↦ by
    rcases huv.eq_or_lt with rfl | hlt
    · obtain rfl : w = u := le_antisymm hw.2 hw.1
      exact le_max_left _ _
    · set t : ℝ := (w - u) / (v - u)
      have hvmu : 0 < v - u := sub_pos.mpr hlt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hw.1) hvmu.le
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hvmu).mpr (sub_le_sub_right hw.2 u))
      have hcomb : (1 - t) • u + t • v = w := by
        simp only [smul_eq_mul, t]; field_simp [hvmu.ne']; ring
      have hle := hg.2 ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ ht1 ht0 (by ring)
      rw [hcomb] at hle; simp only [smul_eq_mul] at hle
      have hu_le : g u ≤ max (g u) (g v) := le_max_left _ _
      have hv_le : g v ≤ max (g u) (g v) := le_max_right _ _
      have h1 : (1 - t) * g u ≤ (1 - t) * max (g u) (g v) := mul_le_mul_of_nonneg_left hu_le ht1
      have h2 : t * g v ≤ t * max (g u) (g v) := mul_le_mul_of_nonneg_left hv_le ht0
      linarith
  have hsym : u + v - s ∈ Icc u v := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hmid_pt : (2⁻¹ : ℝ) • s + (2⁻¹ : ℝ) • (u + v - s) = (u + v) / 2 := by
    simp only [smul_eq_mul]; ring
  have hmid := hg.2 hs hsym (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
    (by norm_num)
  rw [hmid_pt] at hmid; simp only [smul_eq_mul] at hmid
  exact ⟨by linarith [hup (u + v - s) hsym], hup s hs⟩

/-- **Automatic pointwise boundedness of harmonically convex functions**:
if `a ≤ b` and `f` is harmonically convex on `[a, b]`, then for all `x ∈ [a, b]`,
`2 * f (2 * a * b / (a + b)) - max (f a) (f b) ≤ f x ≤ max (f a) (f b)`. -/
theorem harmonicallyConvexOn_bounds {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : HarmonicallyConvexOn (Icc a b) f) {x : ℝ} (hx : x ∈ Icc a b) :
    2 * f (2 * a * b / (a + b)) - max (f a) (f b) ≤ f x ∧ f x ≤ max (f a) (f b) := by
  obtain ⟨_, ha_ne, hb_ne, _, _⟩ := zero_notMem_Icc_dichotomy hab hf.1
  have hbd := convexOn_Icc_bounds (inv_le_inv_of_zero_notMem_Icc hab hf.1)
    (convexOn_inv_of_harmonicallyConvexOn hab hf) (inv_mem_Icc_of_mem_Icc hab hf.1 hx)
  have hmid : ((b⁻¹ + a⁻¹) / 2)⁻¹ = 2 * a * b / (a + b) := by field_simp [ha_ne, hb_ne]
  simp only [inv_inv] at hbd
  rwa [hmid, max_comm] at hbd

/-- **Automatic interior continuity of harmonically convex functions**:
if `a ≤ b` and `f` is harmonically convex on `[a, b]`, then `f` is continuous on `(a, b)`. -/
theorem harmonicallyConvexOn_continuousOn_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : HarmonicallyConvexOn (Icc a b) f) : ContinuousOn f (Ioo a b) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have h0 : (0 : ℝ) ∉ Icc a b := hf.1
  have hG_cont : ContinuousOn (fun u : ℝ ↦ f u⁻¹) (Ioo b⁻¹ a⁻¹) := by
    simpa only [interior_Icc] using
      (convexOn_inv_of_harmonicallyConvexOn hlt.le hf).continuousOn_interior
  have hinv_cont : ContinuousOn (Inv.inv : ℝ → ℝ) (Ioo a b) :=
    continuousOn_inv₀.mono fun x hx hx0 ↦ by rw [hx0] at hx; exact h0 ⟨hx.1.le, hx.2.le⟩
  exact (hG_cont.comp hinv_cont fun _ hx ↦ inv_mem_Ioo_of_mem_Ioo hlt h0 hx).congr
    fun x _ ↦ by simp only [Function.comp_apply, inv_inv]

/-- **Automatic interval integrability of harmonically convex functions**:
if `a ≤ b` and `f` is harmonically convex on `[a, b]`, then `f` is interval integrable on `a..b`. -/
theorem harmonicallyConvexOn_intervalIntegrable {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : HarmonicallyConvexOn (Icc a b) f) : IntervalIntegrable f volume a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ioo a b)) :=
    (harmonicallyConvexOn_continuousOn_Ioo hab hf).aestronglyMeasurable measurableSet_Ioo
  set U := max (f a) (f b)
  set L := 2 * f (2 * a * b / (a + b)) - U
  set M := max |U| |L|
  have hint_Ioo : IntegrableOn f (Ioo a b) volume := by
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    obtain ⟨hlo, hhi⟩ := harmonicallyConvexOn_bounds hab hf ⟨hx.1.le, hx.2.le⟩
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le L, le_max_right |U| |L|],
      by linarith [le_abs_self U, le_max_left |U| |L|]⟩
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hint_Ioo

/-- If `a ≤ b` and `f` is harmonically convex on `[a, b]`, then `f` is interval integrable on every
subinterval `x..y` with `x, y ∈ [a, b]`. -/
theorem harmonicallyConvexOn_intervalIntegrable_subinterval {f : ℝ → ℝ} {a b x y : ℝ}
    (hab : a ≤ b) (hf : HarmonicallyConvexOn (Icc a b) f) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    IntervalIntegrable f volume x y :=
  (harmonicallyConvexOn_intervalIntegrable hab hf).mono_set
    ((uIcc_of_le hab).symm ▸ uIcc_subset_Icc hx hy)

/-- If `a ≤ b` and `f` is harmonically convex on `[a, b]`, then `x ↦ f x / x ^ 2` is interval
integrable on `a..b`. -/
theorem harmonicallyConvexOn_div_sq_intervalIntegrable {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : HarmonicallyConvexOn (Icc a b) f) :
    IntervalIntegrable (fun x : ℝ ↦ f x / x ^ 2) volume a b :=
  intervalIntegrable_div_sq_of_zero_notMem hab hf.1 (harmonicallyConvexOn_intervalIntegrable hab hf)

/-- If `a ≤ b` and `f` is harmonically convex on `[a, b]`, then `x ↦ f x / x ^ 2` is interval
integrable on every subinterval `x..y` with `x, y ∈ [a, b]`. -/
theorem harmonicallyConvexOn_div_sq_intervalIntegrable_subinterval {f : ℝ → ℝ} {a b x y : ℝ}
    (hab : a ≤ b) (hf : HarmonicallyConvexOn (Icc a b) f) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    IntervalIntegrable (fun t : ℝ ↦ f t / t ^ 2) volume x y :=
  (harmonicallyConvexOn_div_sq_intervalIntegrable hab hf).mono_set
    ((uIcc_of_le hab).symm ▸ uIcc_subset_Icc hx hy)

/-- **Automatic pointwise boundedness of harmonically concave functions**:
if `a ≤ b` and `f` is harmonically concave on `[a, b]`, then for all `x ∈ [a, b]`,
`min (f a) (f b) ≤ f x ≤ 2 * f (2 * a * b / (a + b)) - min (f a) (f b)`. -/
theorem harmonicallyConcaveOn_bounds {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : HarmonicallyConcaveOn (Icc a b) f) {x : ℝ} (hx : x ∈ Icc a b) :
    min (f a) (f b) ≤ f x ∧ f x ≤ 2 * f (2 * a * b / (a + b)) - min (f a) (f b) := by
  have hneg := harmonicallyConvexOn_bounds hab (harmonicallyConcaveOn_iff_neg.mp hf) hx
  simp only [Pi.neg_apply] at hneg
  have hmax : max (-f a) (-f b) = -min (f a) (f b) := by
    rw [max_def, min_def]; split_ifs <;> linarith
  rw [hmax] at hneg
  exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩

/-- **Automatic interior continuity of harmonically concave functions**:
if `a ≤ b` and `f` is harmonically concave on `[a, b]`, then `f` is continuous on `(a, b)`. -/
theorem harmonicallyConcaveOn_continuousOn_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : HarmonicallyConcaveOn (Icc a b) f) : ContinuousOn f (Ioo a b) := by
  simpa using (harmonicallyConvexOn_continuousOn_Ioo hab
    (harmonicallyConcaveOn_iff_neg.mp hf)).neg

/-- **Automatic interval integrability of harmonically concave functions**:
if `a ≤ b` and `f` is harmonically concave on `[a, b]`, then `f` is interval integrable on
`a..b`. -/
theorem harmonicallyConcaveOn_intervalIntegrable {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : HarmonicallyConcaveOn (Icc a b) f) : IntervalIntegrable f volume a b := by
  simpa using (harmonicallyConvexOn_intervalIntegrable hab
    (harmonicallyConcaveOn_iff_neg.mp hf)).neg

/-- If `a ≤ b` and `f` is harmonically concave on `[a, b]`, then `f` is interval integrable on every
subinterval `x..y` with `x, y ∈ [a, b]`. -/
theorem harmonicallyConcaveOn_intervalIntegrable_subinterval {f : ℝ → ℝ} {a b x y : ℝ}
    (hab : a ≤ b) (hf : HarmonicallyConcaveOn (Icc a b) f) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    IntervalIntegrable f volume x y :=
  (harmonicallyConcaveOn_intervalIntegrable hab hf).mono_set
    ((uIcc_of_le hab).symm ▸ uIcc_subset_Icc hx hy)

/-- If `a ≤ b` and `f` is harmonically concave on `[a, b]`, then `x ↦ f x / x ^ 2` is interval
integrable on `a..b`. -/
theorem harmonicallyConcaveOn_div_sq_intervalIntegrable {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : HarmonicallyConcaveOn (Icc a b) f) :
    IntervalIntegrable (fun x : ℝ ↦ f x / x ^ 2) volume a b :=
  intervalIntegrable_div_sq_of_zero_notMem hab hf.1
    (harmonicallyConcaveOn_intervalIntegrable hab hf)

/-- Harmonic Hermite–Hadamard double inequality for `a ≠ b`: if `f` is harmonically convex on
`Set.uIcc a b` and `a ≠ b`, then
`f (2 * a * b / (a + b)) ≤ a * b / (b - a) * ∫ t in a..b, f t / t ^ 2 ≤ (f a + f b) / 2`.
Interval integrability of `f` on `a..b` is deduced automatically from harmonic convexity. -/
theorem harmonicallyConvexOn_hermiteHadamard_bounds_ne {f : ℝ → ℝ} {a b : ℝ}
    (hf : HarmonicallyConvexOn (uIcc a b) f) (hab : a ≠ b) :
    f (2 * a * b / (a + b)) ≤ a * b / (b - a) * (∫ t in a..b, f t / t ^ 2) ∧
      a * b / (b - a) * (∫ t in a..b, f t / t ^ 2) ≤ (f a + f b) / 2 := by
  rcases hab.lt_or_gt with hlt | hgt
  · rw [uIcc_of_le hlt.le] at hf
    exact hf.hermiteHadamard_bounds hlt (harmonicallyConvexOn_intervalIntegrable hlt.le hf)
  · rw [uIcc_of_ge hgt.le] at hf
    have hhh := hf.hermiteHadamard_bounds hgt (harmonicallyConvexOn_intervalIntegrable hgt.le hf)
    have hcoeff : a * b / (b - a) * (∫ t in a..b, f t / t ^ 2) =
        b * a / (a - b) * (∫ t in b..a, f t / t ^ 2) := by
      rw [intervalIntegral.integral_symm b a]
      have hne : a - b ≠ 0 := sub_ne_zero.mpr hgt.ne'
      rw [show b - a = -(a - b) by ring]; field_simp [hne]
    rw [hcoeff, show 2 * a * b / (a + b) = 2 * b * a / (b + a) by ring, add_comm (f a) (f b)]
    exact hhh

end SectionOneAndRegularity

/-! ### 2. Harmonic Mirror Involution and Jacobian Identities -/

section HarmonicMirror

/-- The harmonic mirror involution on `[a, b]`, sending `t` to `a * b * t / ((a + b) * t - a * b)`.
On `(0, ∞)` or `(-∞, 0)`, it satisfies `(harmonicMirror a b t)⁻¹ = a⁻¹ + b⁻¹ - t⁻¹`. -/
@[expose] noncomputable def harmonicMirror (a b t : ℝ) : ℝ :=
  a * b * t / ((a + b) * t - a * b)

/-- Definitional unfolding of `harmonicMirror`. -/
theorem harmonicMirror_def (a b t : ℝ) :
    harmonicMirror a b t = a * b * t / ((a + b) * t - a * b) := rfl

/-- Evaluation formula for `harmonicMirror`. -/
@[simp, grind =]
theorem harmonicMirror_apply (a b t : ℝ) :
    harmonicMirror a b t = a * b * t / ((a + b) * t - a * b) := rfl

/-- When `0 ∉ [a, b]` and `t ∈ [a, b]`, we have `t ≠ 0` and `0 < (a + b) * t - a * b`. -/
theorem harmonicMirror_denom_pos {a b t : ℝ} (h0 : (0 : ℝ) ∉ Icc a b) (ht : t ∈ Icc a b) :
    t ≠ 0 ∧ 0 < (a + b) * t - a * b ∧ (a + b) * t - a * b ≠ 0 := by
  have ht_ne : t ≠ 0 := by rintro rfl; exact h0 ht
  obtain ⟨hsign, _⟩ := zero_notMem_Icc_dichotomy (ht.1.trans ht.2) h0
  have hden : 0 < (a + b) * t - a * b := by
    rcases hsign with ha | hb
    · nlinarith [ht.1, ht.2, ha]
    · nlinarith [ht.1, ht.2, hb]
  exact ⟨ht_ne, hden, hden.ne'⟩

/-- Reciprocal identity `(harmonicMirror a b t)⁻¹ = a⁻¹ + b⁻¹ - t⁻¹` for `t ∈ [a, b]` with
`0 ∉ [a, b]`. -/
theorem harmonicMirror_inv {a b t : ℝ} (h0 : (0 : ℝ) ∉ Icc a b) (ht : t ∈ Icc a b) :
    (harmonicMirror a b t)⁻¹ = a⁻¹ + b⁻¹ - t⁻¹ := by
  obtain ⟨_, ha_ne, hb_ne, _, _⟩ := zero_notMem_Icc_dichotomy (ht.1.trans ht.2) h0
  obtain ⟨ht_ne, _, hden_ne⟩ := harmonicMirror_denom_pos h0 ht
  rw [harmonicMirror_apply]
  field_simp [ha_ne, hb_ne, ht_ne, hden_ne]; ring

/-- The harmonic mirror maps `[a, b]` into `[a, b]` when `0 ∉ [a, b]`. -/
theorem harmonicMirror_mem_Icc {a b t : ℝ} (h0 : (0 : ℝ) ∉ Icc a b) (ht : t ∈ Icc a b) :
    harmonicMirror a b t ∈ Icc a b := by
  obtain ⟨hsign, _⟩ := zero_notMem_Icc_dichotomy (ht.1.trans ht.2) h0
  obtain ⟨_, hden_pos, _⟩ := harmonicMirror_denom_pos h0 ht
  rw [harmonicMirror_apply]
  rcases hsign with ha | hb
  · have h1 := mul_nonneg ha.le (mul_nonneg ha.le (sub_nonneg.mpr ht.2))
    have h2 := mul_nonneg (ha.trans_le (ht.1.trans ht.2)).le
      (mul_nonneg (ha.trans_le (ht.1.trans ht.2)).le (sub_nonneg.mpr ht.1))
    exact ⟨(le_div_iff₀ hden_pos).mpr (by linarith), (div_le_iff₀ hden_pos).mpr (by linarith)⟩
  · have ha_nn : 0 ≤ -a := neg_nonneg.mpr ((ht.1.trans ht.2).trans_lt hb).le
    have h1 := mul_nonneg ha_nn (mul_nonneg ha_nn (sub_nonneg.mpr ht.2))
    have h2 := mul_nonneg (neg_nonneg.mpr hb.le)
      (mul_nonneg (neg_nonneg.mpr hb.le) (sub_nonneg.mpr ht.1))
    exact ⟨(le_div_iff₀ hden_pos).mpr (by linarith), (div_le_iff₀ hden_pos).mpr (by linarith)⟩

/-- The harmonic mirror maps `(a, b)` into `(a, b)` when `0 ∉ [a, b]`. -/
theorem harmonicMirror_mem_Ioo {a b t : ℝ} (h0 : (0 : ℝ) ∉ Icc a b) (ht : t ∈ Ioo a b) :
    harmonicMirror a b t ∈ Ioo a b := by
  have hab : a < b := ht.1.trans ht.2
  obtain ⟨hsign, _⟩ := zero_notMem_Icc_dichotomy hab.le h0
  obtain ⟨_, hden_pos, _⟩ := harmonicMirror_denom_pos h0 ⟨ht.1.le, ht.2.le⟩
  rw [harmonicMirror_apply]
  rcases hsign with ha | hb
  · have h1 : 0 < a * (a * (b - t)) := mul_pos ha (mul_pos ha (sub_pos.mpr ht.2))
    have h2 : 0 < b * (b * (t - a)) :=
      mul_pos (ha.trans hab) (mul_pos (ha.trans hab) (sub_pos.mpr ht.1))
    exact ⟨(lt_div_iff₀ hden_pos).mpr (by linarith), (div_lt_iff₀ hden_pos).mpr (by linarith)⟩
  · have h1 : 0 < (-a) * ((-a) * (b - t)) :=
      mul_pos (neg_pos.mpr (hab.trans hb)) (mul_pos (neg_pos.mpr (hab.trans hb)) (sub_pos.mpr ht.2))
    have h2 : 0 < (-b) * ((-b) * (t - a)) :=
      mul_pos (neg_pos.mpr hb) (mul_pos (neg_pos.mpr hb) (sub_pos.mpr ht.1))
    exact ⟨(lt_div_iff₀ hden_pos).mpr (by linarith), (div_lt_iff₀ hden_pos).mpr (by linarith)⟩

/-- Involution property: `harmonicMirror a b (harmonicMirror a b t) = t` for `t ∈ [a, b]` with
`0 ∉ [a, b]`. -/
theorem harmonicMirror_involutive {a b t : ℝ} (h0 : (0 : ℝ) ∉ Icc a b) (ht : t ∈ Icc a b) :
    harmonicMirror a b (harmonicMirror a b t) = t := by
  have hinv1 := harmonicMirror_inv h0 ht
  have hinv2 := harmonicMirror_inv h0 (harmonicMirror_mem_Icc h0 ht)
  rw [hinv1] at hinv2; exact inv_injective (by linarith)

/-- Endpoint evaluation at `a`: `harmonicMirror a b a = b` whenever `a ≠ 0` and `b ≠ 0`. -/
theorem harmonicMirror_left {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    harmonicMirror a b a = b := by
  rw [harmonicMirror_apply, show (a + b) * a - a * b = a ^ 2 by ring]
  field_simp [ha, hb]

/-- Endpoint evaluation at `b`: `harmonicMirror a b b = a` whenever `a ≠ 0` and `b ≠ 0`. -/
theorem harmonicMirror_right {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    harmonicMirror a b b = a := by
  rw [harmonicMirror_apply, show (a + b) * b - a * b = b ^ 2 by ring]
  field_simp [ha, hb]

/-- Harmonic midpoint evaluation: `harmonicMirror a b (2 * a * b / (a + b)) = 2 * a * b / (a + b)`
whenever `a ≠ 0`, `b ≠ 0`, and `a + b ≠ 0`. -/
theorem harmonicMirror_harmonicMean {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    harmonicMirror a b (2 * a * b / (a + b)) = 2 * a * b / (a + b) := by
  rw [harmonicMirror_apply, show (a + b) * (2 * a * b / (a + b)) - a * b = a * b by
    field_simp [hab]; ring]
  field_simp [ha, hb, hab]

/-- For `a ≤ b` and `0 ∉ [a, b]`, the harmonic midpoint `2 * a * b / (a + b)` is in `[a, b]`. -/
theorem harmonicMean_mem_Icc {a b : ℝ} (hab : a ≤ b) (h0 : (0 : ℝ) ∉ Icc a b) :
    2 * a * b / (a + b) ∈ Icc a b := by
  obtain ⟨hsign, _⟩ := zero_notMem_Icc_dichotomy hab h0
  rcases hsign with ha | hb
  · have hsum : 0 < a + b := add_pos ha (ha.trans_le hab)
    have h1 : 0 ≤ a * (b - a) := mul_nonneg ha.le (sub_nonneg.mpr hab)
    have h2 : 0 ≤ b * (b - a) := mul_nonneg (ha.trans_le hab).le (sub_nonneg.mpr hab)
    exact ⟨(le_div_iff₀ hsum).mpr (by linarith), (div_le_iff₀ hsum).mpr (by linarith)⟩
  · have hsum : a + b < 0 := add_neg (hab.trans_lt hb) hb
    have h1 : 0 ≤ (-b) * (b - a) := mul_nonneg (neg_nonneg.mpr hb.le) (sub_nonneg.mpr hab)
    have h2 : 0 ≤ (-a) * (b - a) :=
      mul_nonneg (neg_nonneg.mpr (hab.trans_lt hb).le) (sub_nonneg.mpr hab)
    have hlo : 2 * a * b ≤ a * (a + b) := by
      have : a * (a + b) - 2 * a * b = (-a) * (b - a) := by ring
      linarith
    have hhi : b * (a + b) ≤ 2 * a * b := by
      have : 2 * a * b - b * (a + b) = (-b) * (b - a) := by ring
      linarith
    exact ⟨(le_div_iff_of_neg hsum).mpr hlo, (div_le_iff_of_neg hsum).mpr hhi⟩

/-- For `a < b` and `0 ∉ [a, b]`, the harmonic midpoint `2 * a * b / (a + b)` is in `(a, b)`. -/
theorem harmonicMean_mem_Ioo {a b : ℝ} (hab : a < b) (h0 : (0 : ℝ) ∉ Icc a b) :
    2 * a * b / (a + b) ∈ Ioo a b := by
  obtain ⟨hsign, _⟩ := zero_notMem_Icc_dichotomy hab.le h0
  rcases hsign with ha | hb
  · have hsum : 0 < a + b := add_pos ha (ha.trans hab)
    have h1 : 0 < a * (b - a) := mul_pos ha (sub_pos.mpr hab)
    have h2 : 0 < b * (b - a) := mul_pos (ha.trans hab) (sub_pos.mpr hab)
    exact ⟨(lt_div_iff₀ hsum).mpr (by linarith), (div_lt_iff₀ hsum).mpr (by linarith)⟩
  · have hsum : a + b < 0 := add_neg (hab.trans hb) hb
    have h1 : 0 < (-b) * (b - a) := mul_pos (neg_pos.mpr hb) (sub_pos.mpr hab)
    have h2 : 0 < (-a) * (b - a) := mul_pos (neg_pos.mpr (hab.trans hb)) (sub_pos.mpr hab)
    have hlo : 2 * a * b < a * (a + b) := by
      have : a * (a + b) - 2 * a * b = (-a) * (b - a) := by ring
      linarith
    have hhi : b * (a + b) < 2 * a * b := by
      have : 2 * a * b - b * (a + b) = (-b) * (b - a) := by ring
      linarith
    exact ⟨(lt_div_iff_of_neg hsum).mpr hlo, (div_lt_iff_of_neg hsum).mpr hhi⟩

/-- Fixed-point characterization of `(a + b) * t - 2 * a * b = 0`. -/
theorem harmonicMean_sub_eq_zero_iff {a b t : ℝ} (hab_ne : a + b ≠ 0) :
    (a + b) * t - 2 * a * b = 0 ↔ t = 2 * a * b / (a + b) := by
  constructor
  · intro h; field_simp [hab_ne]; linarith
  · rintro rfl; field_simp [hab_ne]; ring

/-- Fixed-point characterization of `harmonicMirror a b` on `[a, b]` when `0 ∉ [a, b]`. -/
theorem harmonicMirror_eq_self_iff {a b t : ℝ} (h0 : (0 : ℝ) ∉ Icc a b) (ht : t ∈ Icc a b) :
    harmonicMirror a b t = t ↔ t = 2 * a * b / (a + b) := by
  obtain ⟨_, ha_ne, hb_ne, _, hab_ne⟩ := zero_notMem_Icc_dichotomy (ht.1.trans ht.2) h0
  obtain ⟨ht_ne, _, hden_ne⟩ := harmonicMirror_denom_pos h0 ht
  constructor
  · intro hfix
    rw [harmonicMirror_apply, div_eq_iff hden_ne] at hfix
    rcases mul_eq_zero.mp (show t * ((a + b) * t - 2 * a * b) = 0 by linarith) with rfl | hlin
    · exact absurd rfl ht_ne
    · exact (harmonicMean_sub_eq_zero_iff hab_ne).mp hlin
  · rintro rfl; exact harmonicMirror_harmonicMean ha_ne hb_ne hab_ne

private lemma harmonicComb_mem_Icc_and_den_ne {a b x y α β : ℝ} (h0 : (0 : ℝ) ∉ Icc a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    α * x + β * y ≠ 0 ∧ x * y / (α * x + β * y) ∈ Icc a b := by
  obtain ⟨hsign, _⟩ := zero_notMem_Icc_dichotomy (hx.1.trans hx.2) h0
  have hsum_xy : α * x * y + β * x * y = x * y := by
    calc α * x * y + β * x * y = (α + β) * (x * y) := by ring
      _ = x * y := by rw [hαβ, one_mul]
  rcases hsign with ha | hb
  · have hx_pos : 0 < x := ha.trans_le hx.1
    have hy_pos : 0 < y := ha.trans_le hy.1
    have hden : 0 < α * x + β * y := by
      rcases hα.eq_or_lt with rfl | hαp
      · simpa [show β = 1 by linarith] using hy_pos
      · exact add_pos_of_pos_of_nonneg (mul_pos hαp hx_pos) (mul_nonneg hβ hy_pos.le)
    refine ⟨hden.ne', (le_div_iff₀ hden).mpr ?_, (div_le_iff₀ hden).mpr ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy.1 hα) hx_pos.le
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.1 hβ) hy_pos.le
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hy.2 (mul_nonneg hα hx_pos.le)
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 hβ) hy_pos.le
      linarith
  · have hx_neg : x < 0 := hx.2.trans_lt hb
    have hy_neg : y < 0 := hy.2.trans_lt hb
    have hden : α * x + β * y < 0 := by
      rcases hα.eq_or_lt with rfl | hαp
      · simpa [show β = 1 by linarith] using hy_neg
      · linarith [mul_neg_of_pos_of_neg hαp hx_neg, mul_nonpos_of_nonneg_of_nonpos hβ hy_neg.le]
    refine ⟨hden.ne, (le_div_iff_of_neg hden).mpr ?_, (div_le_iff_of_neg hden).mpr ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy.1 hα)
        (neg_pos.mpr hx_neg).le
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.1 hβ)
        (neg_pos.mpr hy_neg).le
      linarith [show a * (α * x + β * y) = α * a * x + β * a * y by ring]
    · have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 hα)
        (neg_pos.mpr hx_neg).le
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 hβ)
        (neg_pos.mpr hy_neg).le
      linarith [show b * (α * x + β * y) = α * b * x + β * b * y by ring]

/-- Harmonic combination equivariance: for `0 ∉ [a, b]`, `x, y ∈ [a, b]`, and `α, β ≥ 0` with
`α + β = 1`,
`harmonicMirror a b (x * y / (α * x + β * y)) =`
`harmonicMirror a b x * harmonicMirror a b y /`
`(α * harmonicMirror a b x + β * harmonicMirror a b y)`. -/
theorem harmonicMirror_harmonicComb {a b x y α β : ℝ} (h0 : (0 : ℝ) ∉ Icc a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    harmonicMirror a b (x * y / (α * x + β * y)) =
      harmonicMirror a b x * harmonicMirror a b y /
        (α * harmonicMirror a b x + β * harmonicMirror a b y) := by
  obtain ⟨hcomb_den, hcomb_mem⟩ := harmonicComb_mem_Icc_and_den_ne h0 hx hy hα hβ hαβ
  have hmx := harmonicMirror_mem_Icc h0 hx
  have hmy := harmonicMirror_mem_Icc h0 hy
  obtain ⟨hm_den, _⟩ := harmonicComb_mem_Icc_and_den_ne h0 hmx hmy hα hβ hαβ
  obtain ⟨hx_ne, _, _⟩ := harmonicMirror_denom_pos h0 hx
  obtain ⟨hy_ne, _, _⟩ := harmonicMirror_denom_pos h0 hy
  obtain ⟨hmx_ne, _, _⟩ := harmonicMirror_denom_pos h0 hmx
  obtain ⟨hmy_ne, _, _⟩ := harmonicMirror_denom_pos h0 hmy
  have hinv_lhs := harmonicMirror_inv h0 hcomb_mem
  have hinv_x := harmonicMirror_inv h0 hx
  have hinv_y := harmonicMirror_inv h0 hy
  have hinv_comb : (x * y / (α * x + β * y))⁻¹ = α * y⁻¹ + β * x⁻¹ := by
    field_simp [hx_ne, hy_ne, hcomb_den]
  have hinv_rhs :
      (harmonicMirror a b x * harmonicMirror a b y /
        (α * harmonicMirror a b x + β * harmonicMirror a b y))⁻¹ =
        α * (harmonicMirror a b y)⁻¹ + β * (harmonicMirror a b x)⁻¹ := by
    field_simp [hmx_ne, hmy_ne, hm_den]
  have hinv_eq :
      (harmonicMirror a b (x * y / (α * x + β * y)))⁻¹ =
        (harmonicMirror a b x * harmonicMirror a b y /
          (α * harmonicMirror a b x + β * harmonicMirror a b y))⁻¹ := by
    rw [hinv_lhs, hinv_comb, hinv_rhs, hinv_x, hinv_y]
    have h1 : (α + β) * (a⁻¹ + b⁻¹) = a⁻¹ + b⁻¹ := by rw [hαβ, one_mul]
    linarith
  exact inv_injective hinv_eq

/-- Unit-interval specialization of `harmonicMirror_harmonicComb`. -/
theorem harmonicMirror_harmonicComb_unit {a b x y t : ℝ} (h0 : (0 : ℝ) ∉ Icc a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    harmonicMirror a b (x * y / (t * x + (1 - t) * y)) =
      harmonicMirror a b x * harmonicMirror a b y /
        (t * harmonicMirror a b x + (1 - t) * harmonicMirror a b y) :=
  harmonicMirror_harmonicComb h0 hx hy ht.1 (sub_nonneg.mpr ht.2) (by ring)

/-- Derivative of `harmonicMirror a b` at any `t` where `(a + b) * t - a * b ≠ 0`:
`HasDerivAt (harmonicMirror a b) (-(a ^ 2 * b ^ 2) / ((a + b) * t - a * b) ^ 2) t`. -/
theorem hasDerivAt_harmonicMirror {a b t : ℝ} (hden : (a + b) * t - a * b ≠ 0) :
    HasDerivAt (harmonicMirror a b) (-(a ^ 2 * b ^ 2) / ((a + b) * t - a * b) ^ 2) t := by
  have hnum : HasDerivAt (fun s : ℝ ↦ a * b * s) (a * b) t := by
    simpa using (hasDerivAt_id t).const_mul (a * b)
  have hden' : HasDerivAt (fun s : ℝ ↦ (a + b) * s - a * b) (a + b) t := by
    simpa using ((hasDerivAt_id t).const_mul (a + b)).sub_const (a * b)
  have hquot := hnum.div hden' hden
  have hfun : (fun s : ℝ ↦ a * b * s) / (fun s : ℝ ↦ (a + b) * s - a * b) = harmonicMirror a b := by
    ext s; rfl
  have heq : (a * b * ((a + b) * t - a * b) - a * b * t * (a + b)) /
      ((a + b) * t - a * b) ^ 2 = -(a ^ 2 * b ^ 2) / ((a + b) * t - a * b) ^ 2 := by ring
  rwa [hfun, heq] at hquot

private lemma continuousOn_harmonicMirror {a b x y : ℝ} (h0 : (0 : ℝ) ∉ Icc a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ContinuousOn (harmonicMirror a b) (uIcc x y) := by
  refine ContinuousOn.div (continuousOn_const.mul continuousOn_id)
    ((continuousOn_const.mul continuousOn_id).sub continuousOn_const) fun t ht ↦ ?_
  exact (harmonicMirror_denom_pos h0 (uIcc_subset_Icc hx hy ht)).2.2

private lemma continuousOn_harmonicMirror_deriv {a b x y : ℝ} (h0 : (0 : ℝ) ∉ Icc a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ContinuousOn (fun t : ℝ ↦ a ^ 2 * b ^ 2 / ((a + b) * t - a * b) ^ 2) (uIcc x y) := by
  refine ContinuousOn.div continuousOn_const
    (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).pow 2) fun t ht ↦ ?_
  exact pow_ne_zero 2 (harmonicMirror_denom_pos h0 (uIcc_subset_Icc hx hy ht)).2.2

/-- Subinterval Jacobian integrability equivalence for `harmonicMirror` (`x, y ∈ [a, b]`). -/
theorem intervalIntegrable_comp_harmonicMirror_mul_deriv_subinterval_iff {g : ℝ → ℝ}
    {a b x y : ℝ} (h0 : (0 : ℝ) ∉ Icc a b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    IntervalIntegrable
        (fun t : ℝ ↦ g (harmonicMirror a b t) * (a ^ 2 * b ^ 2 / ((a + b) * t - a * b) ^ 2))
        volume x y ↔
      IntervalIntegrable g volume (harmonicMirror a b y) (harmonicMirror a b x) := by
  have hsub : uIcc x y ⊆ Icc a b := uIcc_subset_Icc hx hy
  have hder : ∀ t ∈ Ioo (min x y) (max x y),
      HasDerivAt (harmonicMirror a b) (-(a ^ 2 * b ^ 2) / ((a + b) * t - a * b) ^ 2) t :=
    fun t ht ↦ hasDerivAt_harmonicMirror (harmonicMirror_denom_pos h0 (hsub ⟨ht.1.le, ht.2.le⟩)).2.2
  have hnonpos : ∀ t ∈ Ioo (min x y) (max x y),
      -(a ^ 2 * b ^ 2) / ((a + b) * t - a * b) ^ 2 ≤ 0 := fun _ _ ↦
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos
    (g := g) (continuousOn_harmonicMirror h0 hx hy) hder hnonpos
  have hneg_eq :
      (fun t : ℝ ↦ (g ∘ harmonicMirror a b) t * (-(a ^ 2 * b ^ 2) / ((a + b) * t - a * b) ^ 2)) =
        -(fun t : ℝ ↦ g (harmonicMirror a b t) * (a ^ 2 * b ^ 2 / ((a + b) * t - a * b) ^ 2)) := by
    ext t; simp only [Function.comp_apply, Pi.neg_apply]; ring
  rw [hneg_eq, IntervalIntegrable.symm_iff (a := harmonicMirror a b x)] at hiff
  constructor
  · intro h; exact hiff.mp h.neg
  · intro h; simpa using (hiff.mpr h).neg

/-- Full-interval Jacobian integrability equivalence for `harmonicMirror` on `[a, b]`
(`a ≤ b`, `0 ∉ [a, b]`). -/
theorem intervalIntegrable_comp_harmonicMirror_mul_deriv_iff {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (h0 : (0 : ℝ) ∉ Icc a b) :
    IntervalIntegrable
        (fun t : ℝ ↦ g (harmonicMirror a b t) * (a ^ 2 * b ^ 2 / ((a + b) * t - a * b) ^ 2))
        volume a b ↔
      IntervalIntegrable g volume a b := by
  obtain ⟨_, ha_ne, hb_ne, _, _⟩ := zero_notMem_Icc_dichotomy hab h0
  have hsub := intervalIntegrable_comp_harmonicMirror_mul_deriv_subinterval_iff
    (g := g) h0 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  rwa [harmonicMirror_left ha_ne hb_ne, harmonicMirror_right ha_ne hb_ne] at hsub

/-- Subinterval Jacobian integral identity for `harmonicMirror` (`x, y ∈ [a, b]`). -/
theorem integral_comp_harmonicMirror_mul_deriv_subinterval {g : ℝ → ℝ} {a b x y : ℝ}
    (h0 : (0 : ℝ) ∉ Icc a b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (∫ t in x..y,
      g (harmonicMirror a b t) * (a ^ 2 * b ^ 2 / ((a + b) * t - a * b) ^ 2)) =
        ∫ s in harmonicMirror a b y..harmonicMirror a b x, g s := by
  have hsub : uIcc x y ⊆ Icc a b := uIcc_subset_Icc hx hy
  have hder : ∀ t ∈ Ioo (min x y) (max x y),
      HasDerivAt (harmonicMirror a b) (-(a ^ 2 * b ^ 2) / ((a + b) * t - a * b) ^ 2) t :=
    fun t ht ↦ hasDerivAt_harmonicMirror (harmonicMirror_denom_pos h0 (hsub ⟨ht.1.le, ht.2.le⟩)).2.2
  have hnonpos : ∀ t ∈ Ioo (min x y) (max x y),
      -(a ^ 2 * b ^ 2) / ((a + b) * t - a * b) ^ 2 ≤ 0 := fun _ _ ↦
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have hint := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (g := g) (continuousOn_harmonicMirror h0 hx hy) hder hnonpos
  have hneg_eq :
      (fun t : ℝ ↦ (g ∘ harmonicMirror a b) t * (-(a ^ 2 * b ^ 2) / ((a + b) * t - a * b) ^ 2)) =
        fun t : ℝ ↦ -(g (harmonicMirror a b t) * (a ^ 2 * b ^ 2 / ((a + b) * t - a * b) ^ 2)) := by
    ext t; simp only [Function.comp_apply]; ring
  rw [hneg_eq, intervalIntegral.integral_neg,
    intervalIntegral.integral_symm (harmonicMirror a b y) (harmonicMirror a b x)] at hint
  exact neg_inj.mp hint

/-- Full-interval Jacobian integral identity for `harmonicMirror` (`a ≤ b`, `0 ∉ [a, b]`). -/
theorem integral_comp_harmonicMirror_mul_deriv {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (h0 : (0 : ℝ) ∉ Icc a b) :
    (∫ t in a..b,
      g (harmonicMirror a b t) * (a ^ 2 * b ^ 2 / ((a + b) * t - a * b) ^ 2)) =
        ∫ s in a..b, g s := by
  obtain ⟨_, ha_ne, hb_ne, _, _⟩ := zero_notMem_Icc_dichotomy hab h0
  have hsub := integral_comp_harmonicMirror_mul_deriv_subinterval
    (g := g) h0 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  rwa [harmonicMirror_left ha_ne hb_ne, harmonicMirror_right ha_ne hb_ne] at hsub

/-- Subinterval invariance of interval integrability under `harmonicMirror`. -/
theorem intervalIntegrable_comp_harmonicMirror_subinterval_iff {f : ℝ → ℝ} {a b x y : ℝ}
    (h0 : (0 : ℝ) ∉ Icc a b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    IntervalIntegrable (fun t : ℝ ↦ f (harmonicMirror a b t)) volume x y ↔
      IntervalIntegrable f volume (harmonicMirror a b y) (harmonicMirror a b x) := by
  obtain ⟨_, ha_ne, hb_ne, _, _⟩ := zero_notMem_Icc_dichotomy (hx.1.trans hx.2) h0
  have hsub : uIcc x y ⊆ Icc a b := uIcc_subset_Icc hx hy
  have hjac_iff := intervalIntegrable_comp_harmonicMirror_mul_deriv_subinterval_iff
    (g := f) h0 hx hy
  have hw_cont := continuousOn_harmonicMirror_deriv h0 hx hy
  have hw_inv_cont :
      ContinuousOn (fun t : ℝ ↦ ((a + b) * t - a * b) ^ 2 / (a ^ 2 * b ^ 2)) (uIcc x y) :=
    ContinuousOn.div (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).pow 2)
      continuousOn_const fun _ _ ↦ mul_ne_zero (pow_ne_zero 2 ha_ne) (pow_ne_zero 2 hb_ne)
  constructor
  · intro hf
    rw [← hjac_iff]
    simpa only [mul_comm (f _)] using hf.continuousOn_mul hw_cont
  · intro hf
    refine ((hjac_iff.mpr hf).continuousOn_mul hw_inv_cont).congr fun t ht ↦ ?_
    have hden_ne := (harmonicMirror_denom_pos h0 (hsub (uIoc_subset_uIcc ht))).2.2
    have hnum_ne : a ^ 2 * b ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha_ne) (pow_ne_zero 2 hb_ne)
    field_simp [hden_ne, hnum_ne]

/-- Full-interval invariance of interval integrability under `harmonicMirror`. -/
theorem intervalIntegrable_comp_harmonicMirror_iff {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (h0 : (0 : ℝ) ∉ Icc a b) :
    IntervalIntegrable (fun t : ℝ ↦ f (harmonicMirror a b t)) volume a b ↔
      IntervalIntegrable f volume a b := by
  obtain ⟨_, ha_ne, hb_ne, _, _⟩ := zero_notMem_Icc_dichotomy hab h0
  have hsub := intervalIntegrable_comp_harmonicMirror_subinterval_iff
    (f := f) h0 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  rwa [harmonicMirror_left ha_ne hb_ne, harmonicMirror_right ha_ne hb_ne] at hsub

/-- Subinterval integrability of `t ↦ f (harmonicMirror a b t) / t ^ 2` for `x, y ∈ [a, b]`. -/
theorem intervalIntegrable_comp_harmonicMirror_div_sq {f : ℝ → ℝ} {a b x y : ℝ}
    (h0 : (0 : ℝ) ∉ Icc a b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hfi : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t : ℝ ↦ f (harmonicMirror a b t) / t ^ 2) volume x y := by
  have hab : a ≤ b := hx.1.trans hx.2
  have hmx := harmonicMirror_mem_Icc h0 hx
  have hmy := harmonicMirror_mem_Icc h0 hy
  have hf_comp : IntervalIntegrable (fun t : ℝ ↦ f (harmonicMirror a b t)) volume x y :=
    (intervalIntegrable_comp_harmonicMirror_subinterval_iff h0 hx hy).mpr
      (hfi.mono_set ((uIcc_of_le hab).symm ▸ uIcc_subset_Icc hmy hmx))
  have hinv_cont : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (uIcc x y) :=
    ContinuousOn.inv₀ (continuousOn_id.pow 2) fun t ht ↦ pow_ne_zero 2
      (harmonicMirror_denom_pos h0 (uIcc_subset_Icc hx hy ht)).1
  simpa only [div_eq_mul_inv, mul_comm (f _)] using hf_comp.continuousOn_mul hinv_cont

/-- Subinterval `1 / t ^ 2` Jacobian identity: for `0 ∉ [a, b]` and any `x, y ∈ [a, b]`
(regardless of `x ≤ y` or `y ≤ x`),
`∫ t in x..y, f (harmonicMirror a b t) / t ^ 2 =`
`∫ s in harmonicMirror a b y..harmonicMirror a b x, f s / s ^ 2`. -/
theorem integral_comp_harmonicMirror_div_sq_subinterval {f : ℝ → ℝ} {a b x y : ℝ}
    (h0 : (0 : ℝ) ∉ Icc a b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (∫ t in x..y, f (harmonicMirror a b t) / t ^ 2) =
      ∫ s in harmonicMirror a b y..harmonicMirror a b x, f s / s ^ 2 := by
  obtain ⟨_, ha_ne, hb_ne, _, _⟩ := zero_notMem_Icc_dichotomy (hx.1.trans hx.2) h0
  rw [← integral_comp_harmonicMirror_mul_deriv_subinterval (g := fun s : ℝ ↦ f s / s ^ 2) h0 hx hy]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  obtain ⟨ht_ne, _, hden_ne⟩ := harmonicMirror_denom_pos h0 (uIcc_subset_Icc hx hy ht)
  rw [harmonicMirror_apply]
  field_simp [ha_ne, hb_ne, ht_ne, hden_ne]
  have hden_eq : t * (a + b) - a * b = (a + b) * t - a * b := by ring
  rw [hden_eq]
  exact (mul_div_cancel_left₀ _ hden_ne).symm

/-- Full-interval `1 / t ^ 2` Jacobian identity: for `a ≤ b` and `0 ∉ [a, b]`,
`∫ t in a..b, f (harmonicMirror a b t) / t ^ 2 = ∫ t in a..b, f t / t ^ 2`. -/
theorem integral_comp_harmonicMirror_div_sq {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (h0 : (0 : ℝ) ∉ Icc a b) :
    (∫ t in a..b, f (harmonicMirror a b t) / t ^ 2) = ∫ t in a..b, f t / t ^ 2 := by
  obtain ⟨_, ha_ne, hb_ne, _, _⟩ := zero_notMem_Icc_dichotomy hab h0
  have hsub := integral_comp_harmonicMirror_div_sq_subinterval
    (f := f) h0 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  rwa [harmonicMirror_left ha_ne hb_ne, harmonicMirror_right ha_ne hb_ne] at hsub

end HarmonicMirror

/-! ### 3. Symmetrical and Anti-Symmetrical Harmonic Transforms -/

section Transforms

/-- Symmetrical harmonic transform of `f : ℝ → E` on `[a, b]`:
`t ↦ (2 : ℝ)⁻¹ • (f t + f (harmonicMirror a b t))`. -/
@[expose]
noncomputable def symmHarmonicTransform (a b : ℝ) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E) (t : ℝ) : E :=
  (2 : ℝ)⁻¹ • (f t + f (harmonicMirror a b t))

/-- Definitional unfolding of `symmHarmonicTransform`. -/
theorem symmHarmonicTransform_def (a b : ℝ) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E) (t : ℝ) :
    symmHarmonicTransform a b f t = (2 : ℝ)⁻¹ • (f t + f (harmonicMirror a b t)) := rfl

/-- Pointwise evaluation formula for `symmHarmonicTransform`. -/
@[simp, grind =]
theorem symmHarmonicTransform_apply (a b : ℝ) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E) (t : ℝ) :
    symmHarmonicTransform a b f t = (2 : ℝ)⁻¹ • (f t + f (harmonicMirror a b t)) := rfl

/-- Real-valued specialization of `symmHarmonicTransform_apply`. -/
theorem symmHarmonicTransform_real_apply (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    symmHarmonicTransform a b f t = (f t + f (harmonicMirror a b t)) / 2 := by
  rw [symmHarmonicTransform_apply, smul_eq_mul, inv_mul_eq_div]

/-- Anti-symmetrical harmonic transform of `f : ℝ → E` on `[a, b]`:
`t ↦ (2 : ℝ)⁻¹ • (f t - f (harmonicMirror a b t))`. -/
@[expose]
noncomputable def antiSymmHarmonicTransform (a b : ℝ) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E) (t : ℝ) : E :=
  (2 : ℝ)⁻¹ • (f t - f (harmonicMirror a b t))

/-- Definitional unfolding of `antiSymmHarmonicTransform`. -/
theorem antiSymmHarmonicTransform_def (a b : ℝ) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E) (t : ℝ) :
    antiSymmHarmonicTransform a b f t = (2 : ℝ)⁻¹ • (f t - f (harmonicMirror a b t)) := rfl

/-- Pointwise evaluation formula for `antiSymmHarmonicTransform`. -/
@[simp, grind =]
theorem antiSymmHarmonicTransform_apply (a b : ℝ) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E) (t : ℝ) :
    antiSymmHarmonicTransform a b f t = (2 : ℝ)⁻¹ • (f t - f (harmonicMirror a b t)) := rfl

/-- Real-valued specialization of `antiSymmHarmonicTransform_apply`. -/
theorem antiSymmHarmonicTransform_real_apply (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    antiSymmHarmonicTransform a b f t = (f t - f (harmonicMirror a b t)) / 2 := by
  rw [antiSymmHarmonicTransform_apply, smul_eq_mul, inv_mul_eq_div]

/-- Pointwise decomposition of `f` into symmetrical and anti-symmetrical harmonic parts. -/
theorem symmHarmonicTransform_add_antiSymmHarmonicTransform_apply (a b : ℝ) {E : Type*}
    [AddCommGroup E] [Module ℝ E] (f : ℝ → E) (t : ℝ) :
    symmHarmonicTransform a b f t + antiSymmHarmonicTransform a b f t = f t := by
  rw [symmHarmonicTransform_apply, antiSymmHarmonicTransform_apply, ← smul_add]
  have hsum : (f t + f (harmonicMirror a b t)) + (f t - f (harmonicMirror a b t)) =
      (2 : ℝ) • f t := by rw [two_smul]; abel
  rw [hsum, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- Function-level decomposition of `f` into symmetrical and anti-symmetrical harmonic parts. -/
@[simp]
theorem symmHarmonicTransform_add_antiSymmHarmonicTransform (a b : ℝ) {E : Type*}
    [AddCommGroup E] [Module ℝ E] (f : ℝ → E) :
    symmHarmonicTransform a b f + antiSymmHarmonicTransform a b f = f := by
  ext t; exact symmHarmonicTransform_add_antiSymmHarmonicTransform_apply a b f t

/-- Negation commutes with `symmHarmonicTransform`. -/
@[simp]
theorem symmHarmonicTransform_neg (a b : ℝ) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E) :
    symmHarmonicTransform a b (-f) = -symmHarmonicTransform a b f := by
  ext t; simp only [Pi.neg_apply, symmHarmonicTransform_apply]; rw [← neg_add, smul_neg]

/-- Addition commutes with `symmHarmonicTransform`. -/
theorem symmHarmonicTransform_add (a b : ℝ) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : ℝ → E) :
    symmHarmonicTransform a b (f + g) =
      symmHarmonicTransform a b f + symmHarmonicTransform a b g := by
  ext t; simp only [Pi.add_apply, symmHarmonicTransform_apply, ← smul_add]; congr 1; abel

/-- Scalar multiplication commutes with `symmHarmonicTransform`. -/
theorem symmHarmonicTransform_smul (a b c : ℝ) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E) :
    symmHarmonicTransform a b (c • f) = c • symmHarmonicTransform a b f := by
  ext t; simp only [Pi.smul_apply, symmHarmonicTransform_apply, ← smul_add, smul_comm (2 : ℝ)⁻¹ c]

/-- Symmetry under the harmonic mirror:
`symmHarmonicTransform a b f (harmonicMirror a b t) = symmHarmonicTransform a b f t` for
`t ∈ [a, b]` when `0 ∉ [a, b]`. -/
theorem symmHarmonicTransform_harmonicMirror {a b t : ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h0 : (0 : ℝ) ∉ Icc a b) (ht : t ∈ Icc a b) (f : ℝ → E) :
    symmHarmonicTransform a b f (harmonicMirror a b t) = symmHarmonicTransform a b f t := by
  rw [symmHarmonicTransform_apply, symmHarmonicTransform_apply,
    harmonicMirror_involutive h0 ht, add_comm]

/-- Anti-symmetry under the harmonic mirror:
`antiSymmHarmonicTransform a b f (harmonicMirror a b t) = -antiSymmHarmonicTransform a b f t` for
`t ∈ [a, b]` when `0 ∉ [a, b]`. -/
theorem antiSymmHarmonicTransform_harmonicMirror {a b t : ℝ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (h0 : (0 : ℝ) ∉ Icc a b) (ht : t ∈ Icc a b) (f : ℝ → E) :
    antiSymmHarmonicTransform a b f (harmonicMirror a b t) =
      -antiSymmHarmonicTransform a b f t := by
  rw [antiSymmHarmonicTransform_apply, antiSymmHarmonicTransform_apply,
    harmonicMirror_involutive h0 ht, ← neg_sub, smul_neg]

/-- Idempotence of `symmHarmonicTransform` on `[a, b]` when `0 ∉ [a, b]`. -/
theorem symmHarmonicTransform_idem {a b t : ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h0 : (0 : ℝ) ∉ Icc a b) (ht : t ∈ Icc a b) (f : ℝ → E) :
    symmHarmonicTransform a b (symmHarmonicTransform a b f) t = symmHarmonicTransform a b f t := by
  rw [symmHarmonicTransform_apply, symmHarmonicTransform_harmonicMirror h0 ht, ← two_smul ℝ,
    smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- Left endpoint evaluation `symmHarmonicTransform a b f a = (f a + f b) / 2` for `a ≠ 0` and
`b ≠ 0`. -/
theorem symmHarmonicTransform_left {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (f : ℝ → ℝ) :
    symmHarmonicTransform a b f a = (f a + f b) / 2 := by
  rw [symmHarmonicTransform_real_apply, harmonicMirror_left ha hb]

/-- Right endpoint evaluation `symmHarmonicTransform a b f b = (f a + f b) / 2` for `a ≠ 0` and
`b ≠ 0`. -/
theorem symmHarmonicTransform_right {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (f : ℝ → ℝ) :
    symmHarmonicTransform a b f b = (f a + f b) / 2 := by
  rw [symmHarmonicTransform_real_apply, harmonicMirror_right ha hb, add_comm]

/-- Harmonic midpoint evaluation
`symmHarmonicTransform a b f (2 * a * b / (a + b)) = f (2 * a * b / (a + b))`. -/
theorem symmHarmonicTransform_harmonicMean {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (f : ℝ → E) :
    symmHarmonicTransform a b f (2 * a * b / (a + b)) = f (2 * a * b / (a + b)) := by
  rw [symmHarmonicTransform_apply, harmonicMirror_harmonicMean ha hb hab, ← two_smul ℝ,
    smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- Interval integrability of `f` on `a..b` implies interval integrability of
`symmHarmonicTransform a b f` on `a..b`. -/
theorem IntervalIntegrable.symmHarmonicTransform {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (h0 : (0 : ℝ) ∉ Icc a b) (hfi : IntervalIntegrable f volume a b) :
    IntervalIntegrable (Papers.arxiv_1711_08051.symmHarmonicTransform a b f) volume a b := by
  have hm : IntervalIntegrable (fun t : ℝ ↦ f (harmonicMirror a b t)) volume a b :=
    (intervalIntegrable_comp_harmonicMirror_iff hab h0).mpr hfi
  exact ((hfi.add hm).const_mul (2 : ℝ)⁻¹).congr fun t _ ↦ by
    rw [symmHarmonicTransform_apply, smul_eq_mul]

/-- Integral conservation under harmonic symmetrization:
`∫ t in a..b, symmHarmonicTransform a b f t / t ^ 2 = ∫ t in a..b, f t / t ^ 2`. -/
theorem integral_symmHarmonicTransform_div_sq {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (h0 : (0 : ℝ) ∉ Icc a b) (hfi : IntervalIntegrable f volume a b) :
    (∫ t in a..b, symmHarmonicTransform a b f t / t ^ 2) = ∫ t in a..b, f t / t ^ 2 := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ f t / t ^ 2) volume a b :=
    intervalIntegrable_div_sq_of_zero_notMem hab h0 hfi
  have h2 : IntervalIntegrable (fun t : ℝ ↦ f (harmonicMirror a b t) / t ^ 2) volume a b :=
    intervalIntegrable_comp_harmonicMirror_div_sq h0 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hfi
  have heq : (fun t : ℝ ↦ symmHarmonicTransform a b f t / t ^ 2) =
      fun t : ℝ ↦ (2 : ℝ)⁻¹ * (f t / t ^ 2 + f (harmonicMirror a b t) / t ^ 2) := by
    ext t; rw [symmHarmonicTransform_real_apply]; ring
  rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2,
    integral_comp_harmonicMirror_div_sq hab h0]
  ring

end Transforms

/-! ### 4. Symmetrized Harmonic Convexity, Logarithm Counterexamples, Strict Inclusion,
$p$-Convexity, and Symmetrized Harmonic Hermite–Hadamard Inequality -/

section SymmHarmonicConvexity

/-- Symmetrized harmonic convexity: `f : ℝ → ℝ` is symmetrized harmonically convex on `[a, b]`
if its symmetrical harmonic transform `symmHarmonicTransform a b f` is harmonically convex on
`[a, b]`. -/
@[expose] def SymmHarmonicallyConvexOn (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  HarmonicallyConvexOn (Icc a b) (symmHarmonicTransform a b f)

/-- Definitional unfolding of `SymmHarmonicallyConvexOn`. -/
theorem symmHarmonicallyConvexOn_def (a b : ℝ) (f : ℝ → ℝ) :
    SymmHarmonicallyConvexOn a b f =
      HarmonicallyConvexOn (Icc a b) (symmHarmonicTransform a b f) := rfl

/-- Characterization of `SymmHarmonicallyConvexOn`. -/
@[simp, grind =]
theorem symmHarmonicallyConvexOn_iff {a b : ℝ} {f : ℝ → ℝ} :
    SymmHarmonicallyConvexOn a b f ↔
      HarmonicallyConvexOn (Icc a b) (symmHarmonicTransform a b f) := Iff.rfl

/-- Symmetrized harmonic concavity: `f : ℝ → ℝ` is symmetrized harmonically concave on `[a, b]`
if its symmetrical harmonic transform `symmHarmonicTransform a b f` is harmonically concave on
`[a, b]`. -/
@[expose] def SymmHarmonicallyConcaveOn (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  HarmonicallyConcaveOn (Icc a b) (symmHarmonicTransform a b f)

/-- Definitional unfolding of `SymmHarmonicallyConcaveOn`. -/
theorem symmHarmonicallyConcaveOn_def (a b : ℝ) (f : ℝ → ℝ) :
    SymmHarmonicallyConcaveOn a b f =
      HarmonicallyConcaveOn (Icc a b) (symmHarmonicTransform a b f) := rfl

/-- Characterization of `SymmHarmonicallyConcaveOn`. -/
@[simp, grind =]
theorem symmHarmonicallyConcaveOn_iff {a b : ℝ} {f : ℝ → ℝ} :
    SymmHarmonicallyConcaveOn a b f ↔
      HarmonicallyConcaveOn (Icc a b) (symmHarmonicTransform a b f) := Iff.rfl

/-- Negation duality: `f` is symmetrized harmonically concave on `[a, b]` iff `-f` is symmetrized
harmonically convex on `[a, b]`. -/
theorem symmHarmonicallyConcaveOn_iff_neg {a b : ℝ} {f : ℝ → ℝ} :
    SymmHarmonicallyConcaveOn a b f ↔ SymmHarmonicallyConvexOn a b (-f) := by
  rw [symmHarmonicallyConcaveOn_iff, symmHarmonicallyConvexOn_iff, symmHarmonicTransform_neg,
    harmonicallyConcaveOn_iff_neg]

/-- Extraction of `0 ∉ [a, b]` from `SymmHarmonicallyConvexOn a b f`. -/
theorem SymmHarmonicallyConvexOn.zero_notMem {a b : ℝ} {f : ℝ → ℝ}
    (hf : SymmHarmonicallyConvexOn a b f) : (0 : ℝ) ∉ Icc a b := hf.1

/-- Extraction of `0 ∉ [a, b]` from `SymmHarmonicallyConcaveOn a b f`. -/
theorem SymmHarmonicallyConcaveOn.zero_notMem {a b : ℝ} {f : ℝ → ℝ}
    (hf : SymmHarmonicallyConcaveOn a b f) : (0 : ℝ) ∉ Icc a b := hf.1

/-- Sum of two symmetrized harmonically convex functions on `[a, b]` is symmetrized harmonically
convex on `[a, b]`. -/
theorem SymmHarmonicallyConvexOn.add {a b : ℝ} {f g : ℝ → ℝ}
    (hf : SymmHarmonicallyConvexOn a b f) (hg : SymmHarmonicallyConvexOn a b g) :
    SymmHarmonicallyConvexOn a b (f + g) := by
  rw [symmHarmonicallyConvexOn_iff, symmHarmonicTransform_add]
  exact HarmonicallyConvexOn.add hf hg

/-- Scaling by a nonnegative constant preserves symmetrized harmonic convexity. -/
theorem SymmHarmonicallyConvexOn.smul {a b c : ℝ} {f : ℝ → ℝ} (hc : 0 ≤ c)
    (hf : SymmHarmonicallyConvexOn a b f) : SymmHarmonicallyConvexOn a b (c • f) := by
  rw [symmHarmonicallyConvexOn_iff, symmHarmonicTransform_smul]
  exact HarmonicallyConvexOn.smul hc hf

/-- Automatic interval integrability of `symmHarmonicTransform a b f` when `a ≤ b` and `f` is
symmetrized harmonically convex on `[a, b]`. -/
theorem SymmHarmonicallyConvexOn.intervalIntegrable_symmHarmonicTransform {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : SymmHarmonicallyConvexOn a b f) :
    IntervalIntegrable (symmHarmonicTransform a b f) volume a b :=
  harmonicallyConvexOn_intervalIntegrable hab hf

/-- Preservation under symmetrization: every harmonically convex function on `[a, b]` is
symmetrized harmonically convex on `[a, b]`. -/
theorem HarmonicallyConvexOn.symmHarmonicallyConvexOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : HarmonicallyConvexOn (Icc a b) f) : SymmHarmonicallyConvexOn a b f := by
  rw [symmHarmonicallyConvexOn_iff, harmonicallyConvexOn_iff]
  refine ⟨hf.1, hf.2.1, fun x hx y hy t ht ↦ ?_⟩
  have hcomb_eq := harmonicMirror_harmonicComb_unit hf.1 hx hy ht
  have h1 := hf.2.2 hx hy ht
  have h2 := hf.2.2 (harmonicMirror_mem_Icc hf.1 hx) (harmonicMirror_mem_Icc hf.1 hy) ht
  rw [← hcomb_eq] at h2
  simp only [symmHarmonicTransform_real_apply]; linarith

/-- Every harmonically concave function on `[a, b]` is symmetrized harmonically concave on `[a, b]`.
-/
theorem HarmonicallyConcaveOn.symmHarmonicallyConcaveOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : HarmonicallyConcaveOn (Icc a b) f) : SymmHarmonicallyConcaveOn a b f := by
  rw [symmHarmonicallyConcaveOn_iff_neg]
  exact HarmonicallyConvexOn.symmHarmonicallyConvexOn (harmonicallyConcaveOn_iff_neg.mp hf)

/-- `x ↦ -Real.log x` is not harmonically convex on `(0, ∞)`. -/
theorem not_harmonicallyConvexOn_neg_log_Ioi :
    ¬ HarmonicallyConvexOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ -Real.log x) := by
  intro hf
  have hmid := hf.harmonicMean_le (show Real.exp 1 ∈ Ioi (0 : ℝ) from Real.exp_pos 1)
    (show 2 * Real.exp 1 ∈ Ioi (0 : ℝ) from mul_pos (by norm_num) (Real.exp_pos 1))
  have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have harg : 2 * Real.exp 1 * (2 * Real.exp 1) / (Real.exp 1 + 2 * Real.exp 1) =
      (4 / 3 : ℝ) * Real.exp 1 := by field_simp [hexp_ne]; ring
  rw [harg, Real.log_mul (by norm_num) hexp_ne, Real.log_mul (by norm_num) hexp_ne,
    Real.log_exp, Real.log_div (by norm_num) (by norm_num)] at hmid
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith [Real.log_lt_log (by norm_num) (by norm_num : (8 : ℝ) < 9)]

/-- For every `0 < a < b`, `x ↦ -Real.log x` is not harmonically convex on `[a, b]`. -/
theorem not_harmonicallyConvexOn_neg_log_Icc {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ¬ HarmonicallyConvexOn (Icc a b) (fun x : ℝ ↦ -Real.log x) := by
  intro hf
  have hhm := hf.harmonicMean_le ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
  have hb : 0 < b := ha.trans hab
  have hsum : 0 < a + b := add_pos ha hb
  have hamgm : (2 * a * b / (a + b)) ^ 2 < a * b := by
    rw [div_pow, div_lt_iff₀ (pow_pos hsum 2)]
    have hsq : 0 < (b - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab.ne')
    nlinarith [mul_pos ha hb]
  have hlog := Real.log_lt_log
    (pow_pos (div_pos (mul_pos (mul_pos (by norm_num) ha) hb) hsum) 2) hamgm
  rw [Real.log_pow, Real.log_mul ha.ne' hb.ne'] at hlog
  push_cast at hlog; linarith

private lemma strictConvexOn_neg_log_Ioi :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun u : ℝ ↦ -Real.log u) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlt := strictConcaveOn_log_Ioi.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at hlt ⊢; linarith

/-- `x ↦ Real.log x` is harmonically convex on `[a, b]` for every `0 < a ≤ b`. -/
theorem harmonicallyConvexOn_log_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    HarmonicallyConvexOn (Icc a b) Real.log := by
  rw [harmonicallyConvexOn_iff_convexOn_inv_Icc_pos ha hab]
  have hconv_u : ConvexOn ℝ (Icc b⁻¹ a⁻¹) (fun u : ℝ ↦ -Real.log u) :=
    strictConvexOn_neg_log_Ioi.convexOn.subset
      (fun _ hu ↦ (inv_pos.mpr (ha.trans_le hab)).trans_le hu.1) (convex_Icc _ _)
  exact hconv_u.congr fun u _ ↦ by simp only [Real.log_inv]

/-- For every `0 < a ≤ b`, `x ↦ -Real.log x` is symmetrized harmonically concave on `[a, b]`. -/
theorem symmHarmonicallyConcaveOn_neg_log_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    SymmHarmonicallyConcaveOn a b (fun x : ℝ ↦ -Real.log x) :=
  HarmonicallyConcaveOn.symmHarmonicallyConcaveOn
    (harmonicallyConcaveOn_iff_neg.mpr
      (by simpa [Neg.neg] using harmonicallyConvexOn_log_Icc ha hab))

/-- For every `0 < a < b`, `x ↦ -Real.log x` is not symmetrized harmonically convex on `[a, b]`.
-/
theorem not_symmHarmonicallyConvexOn_neg_log_Icc {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ¬ SymmHarmonicallyConvexOn a b (fun x : ℝ ↦ -Real.log x) := by
  intro hconv
  have hb : 0 < b := ha.trans hab
  have hhm := hconv.harmonicMean_le ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
  rw [symmHarmonicTransform_harmonicMean ha.ne' hb.ne' (add_pos ha hb).ne',
    symmHarmonicTransform_left ha.ne' hb.ne', symmHarmonicTransform_right ha.ne' hb.ne'] at hhm
  have hsum : 0 < a + b := add_pos ha hb
  have hamgm : (2 * a * b / (a + b)) ^ 2 < a * b := by
    rw [div_pow, div_lt_iff₀ (pow_pos hsum 2)]
    have hsq : 0 < (b - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab.ne')
    nlinarith [mul_pos ha hb]
  have hlog := Real.log_lt_log
    (pow_pos (div_pos (mul_pos (mul_pos (by norm_num) ha) hb) hsum) 2) hamgm
  rw [Real.log_pow, Real.log_mul ha.ne' hb.ne'] at hlog
  push_cast at hlog; linarith

/-- Strict inclusion of harmonically convex functions in symmetrized harmonically convex functions
on `[a, b]` whenever `a < b` and `0 ∉ [a, b]`. -/
theorem harmonicallyConvexOn_ssubset_symmHarmonicallyConvexOn {a b : ℝ}
    (hab : a < b) (h0 : (0 : ℝ) ∉ Icc a b) :
    {f : ℝ → ℝ | HarmonicallyConvexOn (Icc a b) f} ⊂
      {f : ℝ → ℝ | SymmHarmonicallyConvexOn a b f} := by
  refine ⟨fun _ hf ↦ HarmonicallyConvexOn.symmHarmonicallyConvexOn hf, ?_⟩
  intro hsub
  let m : ℝ := (a⁻¹ + b⁻¹) / 2
  let f : ℝ → ℝ := fun x ↦ (x⁻¹ - m) ^ 3
  have hclosed : ∀ ⦃x⦄, x ∈ Icc a b → ∀ ⦃y⦄, y ∈ Icc a b → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      t * x + (1 - t) * y ≠ 0 ∧ x * y / (t * x + (1 - t) * y) ∈ Icc a b :=
    fun _ hx _ hy _ ht ↦
      harmonicComb_mem_Icc_and_den_ne h0 hx hy ht.1 (sub_nonneg.mpr ht.2) (by ring)
  have hf_symm : SymmHarmonicallyConvexOn a b f := by
    have hzero : EqOn (symmHarmonicTransform a b f) (fun _ ↦ 0) (Icc a b) := by
      intro x hx
      rw [symmHarmonicTransform_real_apply]
      have hinv := harmonicMirror_inv h0 hx
      change ((x⁻¹ - m) ^ 3 + ((harmonicMirror a b x)⁻¹ - m) ^ 3) / 2 = 0
      rw [show (harmonicMirror a b x)⁻¹ - m = -(x⁻¹ - m) by rw [hinv]; dsimp [m]; linarith]
      ring
    refine ⟨h0, hclosed, fun x hx y hy t ht ↦ ?_⟩
    rw [hzero (hclosed hx hy ht).2, hzero hy, hzero hx]; simp
  have hconv : ConvexOn ℝ (Icc b⁻¹ a⁻¹) (fun u : ℝ ↦ f u⁻¹) :=
    convexOn_inv_of_harmonicallyConvexOn hab.le (hsub hf_symm)
  have hba_inv : b⁻¹ < a⁻¹ := inv_lt_inv_of_zero_notMem_Icc hab h0
  have hm_mem : m ∈ Icc b⁻¹ a⁻¹ := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hmid := hconv.2 ⟨le_rfl, hba_inv.le⟩ hm_mem
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, f, inv_inv] at hmid
  rw [show (1 / 2 : ℝ) * b⁻¹ + (1 / 2 : ℝ) * m - m = -(a⁻¹ - b⁻¹) / 4 by dsimp [m]; ring,
    show b⁻¹ - m = -(a⁻¹ - b⁻¹) / 2 by dsimp [m]; ring, sub_self] at hmid
  have hdiff : (-(a⁻¹ - b⁻¹) / 4) ^ 3 -
      ((1 / 2 : ℝ) * (-(a⁻¹ - b⁻¹) / 2) ^ 3 + 1 / 2 * 0 ^ 3) =
      (3 / 64 : ℝ) * (a⁻¹ - b⁻¹) ^ 3 := by ring
  have hpos : 0 < (3 / 64 : ℝ) * (a⁻¹ - b⁻¹) ^ 3 :=
    mul_pos (by norm_num) (pow_pos (sub_pos.mpr hba_inv) 3)
  linarith

/-- Harmonic `p`-convexity on `s ⊆ (0, ∞)` for `p ≠ 0`:
`s` is closed under harmonic `p`-combinations and
`f ((x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹) ≤ t * f y + (1 - t) * f x`. -/
@[expose] def HarmonicallyPConvexOn (p : ℝ) (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  p ≠ 0 ∧ s ⊆ Ioi 0 ∧
    (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      (x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹ ∈ s) ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      f ((x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹) ≤ t * f y + (1 - t) * f x

/-- Definitional unfolding of `HarmonicallyPConvexOn`. -/
theorem harmonicallyPConvexOn_def (p : ℝ) (s : Set ℝ) (f : ℝ → ℝ) :
    HarmonicallyPConvexOn p s f = (p ≠ 0 ∧ s ⊆ Ioi 0 ∧
      (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        (x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹ ∈ s) ∧
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        f ((x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹) ≤
          t * f y + (1 - t) * f x) := rfl

/-- Characterization of `HarmonicallyPConvexOn`. -/
@[grind =]
theorem harmonicallyPConvexOn_iff {p : ℝ} {s : Set ℝ} {f : ℝ → ℝ} :
    HarmonicallyPConvexOn p s f ↔ p ≠ 0 ∧ s ⊆ Ioi 0 ∧
      (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        (x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹ ∈ s) ∧
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        f ((x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹) ≤
          t * f y + (1 - t) * f x := Iff.rfl

/-- Harmonic `p`-concavity on `s ⊆ (0, ∞)` for `p ≠ 0`. -/
@[expose] def HarmonicallyPConcaveOn (p : ℝ) (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  p ≠ 0 ∧ s ⊆ Ioi 0 ∧
    (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      (x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹ ∈ s) ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      t * f y + (1 - t) * f x ≤ f ((x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹)

/-- Definitional unfolding of `HarmonicallyPConcaveOn`. -/
theorem harmonicallyPConcaveOn_def (p : ℝ) (s : Set ℝ) (f : ℝ → ℝ) :
    HarmonicallyPConcaveOn p s f = (p ≠ 0 ∧ s ⊆ Ioi 0 ∧
      (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        (x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹ ∈ s) ∧
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        t * f y + (1 - t) * f x ≤
          f ((x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹)) := rfl

/-- Characterization of `HarmonicallyPConcaveOn`. -/
@[grind =]
theorem harmonicallyPConcaveOn_iff {p : ℝ} {s : Set ℝ} {f : ℝ → ℝ} :
    HarmonicallyPConcaveOn p s f ↔ p ≠ 0 ∧ s ⊆ Ioi 0 ∧
      (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        (x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹ ∈ s) ∧
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        t * f y + (1 - t) * f x ≤
          f ((x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹) := Iff.rfl

/-- Negation duality for `HarmonicallyPConcaveOn`. -/
theorem harmonicallyPConcaveOn_iff_neg {p : ℝ} {s : Set ℝ} {f : ℝ → ℝ} :
    HarmonicallyPConcaveOn p s f ↔ HarmonicallyPConvexOn p s (-f) := by
  rw [harmonicallyPConcaveOn_iff, harmonicallyPConvexOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ forall₂_congr fun t _ ↦ ?_
  simp only [Pi.neg_apply]; constructor <;> intro h <;> linarith

/-- Symmetrized harmonic `p`-convexity on `[a, b]`: `symmHarmonicTransform a b f` is harmonically
`p`-convex on `[a, b]`. -/
@[expose] def SymmHarmonicallyPConvexOn (p a b : ℝ) (f : ℝ → ℝ) : Prop :=
  HarmonicallyPConvexOn p (Icc a b) (symmHarmonicTransform a b f)

/-- Definitional unfolding of `SymmHarmonicallyPConvexOn`. -/
theorem symmHarmonicallyPConvexOn_def (p a b : ℝ) (f : ℝ → ℝ) :
    SymmHarmonicallyPConvexOn p a b f =
      HarmonicallyPConvexOn p (Icc a b) (symmHarmonicTransform a b f) := rfl

/-- Characterization of `SymmHarmonicallyPConvexOn`. -/
@[simp, grind =]
theorem symmHarmonicallyPConvexOn_iff {p a b : ℝ} {f : ℝ → ℝ} :
    SymmHarmonicallyPConvexOn p a b f ↔
      HarmonicallyPConvexOn p (Icc a b) (symmHarmonicTransform a b f) := Iff.rfl

/-- Symmetrized harmonic `p`-concavity on `[a, b]`: `symmHarmonicTransform a b f` is harmonically
`p`-concave on `[a, b]`. -/
@[expose] def SymmHarmonicallyPConcaveOn (p a b : ℝ) (f : ℝ → ℝ) : Prop :=
  HarmonicallyPConcaveOn p (Icc a b) (symmHarmonicTransform a b f)

/-- Definitional unfolding of `SymmHarmonicallyPConcaveOn`. -/
theorem symmHarmonicallyPConcaveOn_def (p a b : ℝ) (f : ℝ → ℝ) :
    SymmHarmonicallyPConcaveOn p a b f =
      HarmonicallyPConcaveOn p (Icc a b) (symmHarmonicTransform a b f) := rfl

/-- Characterization of `SymmHarmonicallyPConcaveOn`. -/
@[simp, grind =]
theorem symmHarmonicallyPConcaveOn_iff {p a b : ℝ} {f : ℝ → ℝ} :
    SymmHarmonicallyPConcaveOn p a b f ↔
      HarmonicallyPConcaveOn p (Icc a b) (symmHarmonicTransform a b f) := Iff.rfl

/-- Negation duality for `SymmHarmonicallyPConcaveOn`. -/
theorem symmHarmonicallyPConcaveOn_iff_neg {p a b : ℝ} {f : ℝ → ℝ} :
    SymmHarmonicallyPConcaveOn p a b f ↔ SymmHarmonicallyPConvexOn p a b (-f) := by
  rw [symmHarmonicallyPConcaveOn_iff, symmHarmonicallyPConvexOn_iff, symmHarmonicTransform_neg,
    harmonicallyPConcaveOn_iff_neg]

/-- Harmonic `p`-closure of `[a, b]` for `0 < a`, `a ≤ b`, `p ≠ 0`. -/
theorem harmonicPComb_mem_Icc {p a b x y t : ℝ} (hp : p ≠ 0) (ha : 0 < a)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    (x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p)) ^ p⁻¹ ∈ Icc a b := by
  have hx_pos : 0 < x := ha.trans_le hx.1
  have hy_pos : 0 < y := ha.trans_le hy.1
  have hxp_pos : 0 < x ^ p := Real.rpow_pos_of_pos hx_pos p
  have hyp_pos : 0 < y ^ p := Real.rpow_pos_of_pos hy_pos p
  have hden_pos : 0 < t * x ^ p + (1 - t) * y ^ p := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using hyp_pos
    · exact add_pos_of_pos_of_nonneg (mul_pos ht_pos hxp_pos)
        (mul_nonneg (sub_nonneg.mpr ht.2) hyp_pos.le)
  have hb : 0 < b := ha.trans_le (hx.1.trans hx.2)
  have hcomb_pos : 0 < x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p) :=
    div_pos (mul_pos hxp_pos hyp_pos) hden_pos
  have hinv_mem : (x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p))⁻¹ =
      t * (y ^ p)⁻¹ + (1 - t) * (x ^ p)⁻¹ := by field_simp [hxp_pos.ne', hyp_pos.ne', hden_pos.ne']
  have hbp_pos : 0 < b ^ p := Real.rpow_pos_of_pos hb p
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  rcases hp.lt_or_gt with hpn | hpp
  · have hinv_le1 := inv_anti₀ hxp_pos (Real.rpow_le_rpow_of_nonpos ha hx.1 hpn.le)
    have hinv_le2 := inv_anti₀ hyp_pos (Real.rpow_le_rpow_of_nonpos ha hy.1 hpn.le)
    have hinv_ge1 := inv_anti₀ hbp_pos (Real.rpow_le_rpow_of_nonpos hx_pos hx.2 hpn.le)
    have hinv_ge2 := inv_anti₀ hbp_pos (Real.rpow_le_rpow_of_nonpos hy_pos hy.2 hpn.le)
    have hcomb_ge : (a ^ p)⁻¹ ≤ (x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p))⁻¹ := by
      rw [hinv_mem]; nlinarith [ht.1, sub_nonneg.mpr ht.2, hinv_le1, hinv_le2]
    have hcomb_le : (x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p))⁻¹ ≤ (b ^ p)⁻¹ := by
      rw [hinv_mem]; nlinarith [ht.1, sub_nonneg.mpr ht.2, hinv_ge1, hinv_ge2]
    have hq_lo := (inv_le_inv₀ hap_pos hcomb_pos).mp hcomb_ge
    have hq_hi := (inv_le_inv₀ hcomb_pos hbp_pos).mp hcomb_le
    have hpi : p⁻¹ < 0 := inv_lt_zero.mpr hpn
    exact ⟨(Real.rpow_rpow_inv ha.le hp).symm.trans_le
        (Real.rpow_le_rpow_of_nonpos hcomb_pos hq_lo hpi.le),
      (Real.rpow_le_rpow_of_nonpos hbp_pos hq_hi hpi.le).trans_eq (Real.rpow_rpow_inv hb.le hp)⟩
  · have hinv_le1 := inv_anti₀ hap_pos (Real.rpow_le_rpow ha.le hx.1 hpp.le)
    have hinv_le2 := inv_anti₀ hap_pos (Real.rpow_le_rpow ha.le hy.1 hpp.le)
    have hinv_ge1 := inv_anti₀ hxp_pos (Real.rpow_le_rpow hx_pos.le hx.2 hpp.le)
    have hinv_ge2 := inv_anti₀ hyp_pos (Real.rpow_le_rpow hy_pos.le hy.2 hpp.le)
    have hcomb_le : (x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p))⁻¹ ≤ (a ^ p)⁻¹ := by
      rw [hinv_mem]; nlinarith [ht.1, sub_nonneg.mpr ht.2, hinv_le1, hinv_le2]
    have hcomb_ge : (b ^ p)⁻¹ ≤ (x ^ p * y ^ p / (t * x ^ p + (1 - t) * y ^ p))⁻¹ := by
      rw [hinv_mem]; nlinarith [ht.1, sub_nonneg.mpr ht.2, hinv_ge1, hinv_ge2]
    have hq_lo := (inv_le_inv₀ hcomb_pos hap_pos).mp hcomb_le
    have hq_hi := (inv_le_inv₀ hbp_pos hcomb_pos).mp hcomb_ge
    have hpi : 0 ≤ p⁻¹ := (inv_pos.mpr hpp).le
    exact ⟨(Real.rpow_rpow_inv ha.le hp).symm.trans_le (Real.rpow_le_rpow hap_pos.le hq_lo hpi),
      (Real.rpow_le_rpow hcomb_pos.le hq_hi hpi).trans_eq (Real.rpow_rpow_inv hb.le hp)⟩

/-- On any subset `s ⊆ (0, ∞)`, harmonic `1`-convexity is equivalent to harmonic convexity. -/
theorem harmonicallyPConvexOn_one_iff {s : Set ℝ} (hs : s ⊆ Ioi 0) {f : ℝ → ℝ} :
    HarmonicallyPConvexOn 1 s f ↔ HarmonicallyConvexOn s f := by
  rw [harmonicallyPConvexOn_iff, harmonicallyConvexOn_iff]
  simp only [ne_eq, one_ne_zero, not_false_eq_true, Real.rpow_one, inv_one, true_and]
  constructor
  · rintro ⟨_, hclosed, hineq⟩
    refine ⟨fun h0 ↦ lt_irrefl 0 (hs h0), fun x hx y hy t ht ↦ ?_, hineq⟩
    have hx_pos : 0 < x := hs hx
    have hy_pos : 0 < y := hs hy
    have hden_pos : 0 < t * x + (1 - t) * y := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simpa using hy_pos
      · exact add_pos_of_pos_of_nonneg (mul_pos ht_pos hx_pos)
          (mul_nonneg (sub_nonneg.mpr ht.2) hy_pos.le)
    exact ⟨hden_pos.ne', hclosed hx hy ht⟩
  · rintro ⟨_, hclosed, hineq⟩
    exact ⟨hs, fun x hx y hy t ht ↦ (hclosed hx hy ht).2, hineq⟩

/-- On `[a, b]` with `0 < a`, symmetrized harmonic `1`-convexity is equivalent to symmetrized
harmonic convexity. -/
theorem symmHarmonicallyPConvexOn_one_iff {a b : ℝ} (ha : 0 < a) {f : ℝ → ℝ} :
    SymmHarmonicallyPConvexOn 1 a b f ↔ SymmHarmonicallyConvexOn a b f := by
  rw [symmHarmonicallyPConvexOn_iff, symmHarmonicallyConvexOn_iff]
  exact harmonicallyPConvexOn_one_iff (fun (x : ℝ) (hx : x ∈ Icc a b) ↦ ha.trans_le hx.1)

private lemma harmonicTwoComb_inv_sq {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ((x ^ (2 : ℝ) * y ^ (2 : ℝ) /
      (t * x ^ (2 : ℝ) + (1 - t) * y ^ (2 : ℝ))) ^ (2 : ℝ)⁻¹)⁻¹ ^ 2 =
        t * y⁻¹ ^ 2 + (1 - t) * x⁻¹ ^ 2 := by
  have h1 : 0 < x ^ (2 : ℝ) := Real.rpow_pos_of_pos hx 2
  have h2 : 0 < y ^ (2 : ℝ) := Real.rpow_pos_of_pos hy 2
  have hden_pos : 0 < t * x ^ (2 : ℝ) + (1 - t) * y ^ (2 : ℝ) := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using h2
    · exact add_pos_of_pos_of_nonneg (mul_pos ht_pos h1)
        (mul_nonneg (sub_nonneg.mpr ht.2) h2.le)
  have hq_nn : 0 ≤ x ^ (2 : ℝ) * y ^ (2 : ℝ) / (t * x ^ (2 : ℝ) + (1 - t) * y ^ (2 : ℝ)) :=
    div_nonneg (mul_pos h1 h2).le hden_pos.le
  rw [inv_pow, show ((x ^ (2 : ℝ) * y ^ (2 : ℝ) /
      (t * x ^ (2 : ℝ) + (1 - t) * y ^ (2 : ℝ))) ^ (2 : ℝ)⁻¹) ^ (2 : ℕ) =
      x ^ (2 : ℝ) * y ^ (2 : ℝ) / (t * x ^ (2 : ℝ) + (1 - t) * y ^ (2 : ℝ)) by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq_nn]; simp]
  norm_cast; field_simp [hx.ne', hy.ne']

/-- Domain-authentic positive and negative witnesses for `HarmonicallyPConvexOn` on `[1, 2]`:
`x ↦ (x : ℝ)⁻¹ ^ 2` is harmonically `2`-convex on `[1, 2]`, whereas `x ↦ -((x : ℝ)⁻¹ ^ 4)` is
not. -/
theorem exists_harmonicallyPConvexOn_and_not :
    (∃ f : ℝ → ℝ, f ≠ 0 ∧ HarmonicallyPConvexOn 2 (Icc (1 : ℝ) 2) f) ∧
      (∃ g : ℝ → ℝ, ¬ HarmonicallyPConvexOn 2 (Icc (1 : ℝ) 2) g) := by
  have hmem : ∀ ⦃x : ℝ⦄, x ∈ Icc (1 : ℝ) 2 → ∀ ⦃y : ℝ⦄, y ∈ Icc (1 : ℝ) 2 →
      ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      (x ^ (2 : ℝ) * y ^ (2 : ℝ) / (t * x ^ (2 : ℝ) + (1 - t) * y ^ (2 : ℝ))) ^ (2 : ℝ)⁻¹ ∈
        Icc (1 : ℝ) 2 :=
    fun _ hx _ hy _ ht ↦ harmonicPComb_mem_Icc (by norm_num) (by norm_num) hx hy ht
  have hf : HarmonicallyPConvexOn 2 (Icc (1 : ℝ) 2) (fun x : ℝ ↦ x⁻¹ ^ 2) :=
    ⟨by norm_num, fun (x : ℝ) (hx : x ∈ Icc (1 : ℝ) 2) ↦ zero_lt_one.trans_le hx.1, hmem,
      fun x hx y hy t ht ↦ (harmonicTwoComb_inv_sq (zero_lt_one.trans_le hx.1)
        (zero_lt_one.trans_le hy.1) ht).le⟩
  refine ⟨⟨fun x : ℝ ↦ x⁻¹ ^ 2, ?_, hf⟩, ⟨fun x : ℝ ↦ -(x⁻¹ ^ 4), fun hg ↦ ?_⟩⟩
  · intro h0; have h1 := congrFun h0 1; norm_num at h1
  · have ht_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h := hg.2.2.2 (show (1 : ℝ) ∈ Icc 1 2 by norm_num) (show (2 : ℝ) ∈ Icc 1 2 by norm_num)
      ht_mem
    have hval := harmonicTwoComb_inv_sq (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
      ht_mem
    set z : ℝ :=
      ((1 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (2 : ℝ) /
        ((1 / 2 : ℝ) * (1 : ℝ) ^ (2 : ℝ) + (1 - 1 / 2) * (2 : ℝ) ^ (2 : ℝ))) ^ (2 : ℝ)⁻¹
    have hsq : z⁻¹ ^ 2 = 5 / 8 := by
      have hz : z⁻¹ ^ 2 = 1 / 2 * (2 : ℝ)⁻¹ ^ 2 + (1 - 1 / 2) * (1 : ℝ)⁻¹ ^ 2 := hval
      rw [hz]; norm_num
    have hpow4 : z⁻¹ ^ 4 = (5 / 8 : ℝ) ^ 2 := by rw [show z⁻¹ ^ 4 = (z⁻¹ ^ 2) ^ 2 by ring, hsq]
    dsimp only at h
    change -(z⁻¹ ^ 4) ≤ 1 / 2 * -(2⁻¹ ^ 4) + (1 - 1 / 2) * -(1⁻¹ ^ 4) at h
    rw [hpow4] at h; norm_num at h

/-- Domain-authentic positive and negative witnesses for `SymmHarmonicallyPConvexOn` on `[1, 2]`:
`x ↦ (x : ℝ)⁻¹ ^ 2` is symmetrized harmonically `2`-convex on `[1, 2]`, whereas
`x ↦ -((x : ℝ)⁻¹ ^ 2)` is not. -/
theorem exists_symmHarmonicallyPConvexOn_and_not :
    (∃ f : ℝ → ℝ, f ≠ 0 ∧ SymmHarmonicallyPConvexOn 2 1 2 f) ∧
      (∃ g : ℝ → ℝ, ¬ SymmHarmonicallyPConvexOn 2 1 2 g) := by
  have hmem : ∀ ⦃x : ℝ⦄, x ∈ Icc (1 : ℝ) 2 → ∀ ⦃y : ℝ⦄, y ∈ Icc (1 : ℝ) 2 →
      ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      (x ^ (2 : ℝ) * y ^ (2 : ℝ) / (t * x ^ (2 : ℝ) + (1 - t) * y ^ (2 : ℝ))) ^ (2 : ℝ)⁻¹ ∈
        Icc (1 : ℝ) 2 :=
    fun _ hx _ hy _ ht ↦ harmonicPComb_mem_Icc (by norm_num) (by norm_num) hx hy ht
  have h0 : (0 : ℝ) ∉ Icc (1 : ℝ) 2 := fun h ↦ by linarith [h.1]
  have hsym_eval : ∀ u ∈ Icc (1 : ℝ) 2,
      symmHarmonicTransform 1 2 (fun w : ℝ ↦ w⁻¹ ^ 2) u = u⁻¹ ^ 2 - (3 / 2 : ℝ) * u⁻¹ + 9 / 8 := by
    intro u hu; rw [symmHarmonicTransform_real_apply, harmonicMirror_inv h0 hu]; norm_num; ring
  have hf : SymmHarmonicallyPConvexOn 2 1 2 (fun w : ℝ ↦ w⁻¹ ^ 2) := by
    refine ⟨by norm_num, fun (x : ℝ) (hx : x ∈ Icc (1 : ℝ) 2) ↦ zero_lt_one.trans_le hx.1,
      hmem, fun x hx y hy t ht ↦ ?_⟩
    set z : ℝ :=
      (x ^ (2 : ℝ) * y ^ (2 : ℝ) / (t * x ^ (2 : ℝ) + (1 - t) * y ^ (2 : ℝ))) ^ (2 : ℝ)⁻¹
    have hz_mem : z ∈ Icc (1 : ℝ) 2 := hmem hx hy ht
    rw [hsym_eval z hz_mem, hsym_eval x hx, hsym_eval y hy]
    have hzx_sq := harmonicTwoComb_inv_sq
      (zero_lt_one.trans_le hx.1) (zero_lt_one.trans_le hy.1) ht
    have hsq : (t * y⁻¹ + (1 - t) * x⁻¹) ^ 2 ≤ z⁻¹ ^ 2 := by
      rw [hzx_sq]
      have hdiff : t * y⁻¹ ^ 2 + (1 - t) * x⁻¹ ^ 2 - (t * y⁻¹ + (1 - t) * x⁻¹) ^ 2 =
          t * (1 - t) * (y⁻¹ - x⁻¹) ^ 2 := by ring
      linarith [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (y⁻¹ - x⁻¹))]
    have havg_le_z : t * y⁻¹ + (1 - t) * x⁻¹ ≤ z⁻¹ :=
      (abs_le_of_sq_le_sq' hsq (inv_nonneg.mpr (zero_le_one.trans hz_mem.1))).2
    rw [show z⁻¹ ^ 2 - 3 / 2 * z⁻¹ + 9 / 8 =
          (t * y⁻¹ ^ 2 + (1 - t) * x⁻¹ ^ 2) - 3 / 2 * z⁻¹ + 9 / 8 by rw [hzx_sq],
      show t * (y⁻¹ ^ 2 - 3 / 2 * y⁻¹ + 9 / 8) + (1 - t) * (x⁻¹ ^ 2 - 3 / 2 * x⁻¹ + 9 / 8) =
          (t * y⁻¹ ^ 2 + (1 - t) * x⁻¹ ^ 2) - 3 / 2 * (t * y⁻¹ + (1 - t) * x⁻¹) + 9 / 8 by ring]
    linarith
  refine ⟨⟨fun w : ℝ ↦ w⁻¹ ^ 2, ?_, hf⟩, ⟨fun w : ℝ ↦ -(w⁻¹ ^ 2), fun hg ↦ ?_⟩⟩
  · intro h0_eq; have h1 := congrFun h0_eq 1; norm_num at h1
  · have ht_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h := hg.2.2.2 (show (1 : ℝ) ∈ Icc 1 2 by norm_num) (show (2 : ℝ) ∈ Icc 1 2 by norm_num)
      ht_mem
    have hneg_sym : (fun w : ℝ ↦ -(w⁻¹ ^ 2)) = -(fun w : ℝ ↦ w⁻¹ ^ 2) := rfl
    simp only [hneg_sym, symmHarmonicTransform_neg, Pi.neg_apply] at h
    set z : ℝ :=
      ((1 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (2 : ℝ) /
        ((1 / 2 : ℝ) * (1 : ℝ) ^ (2 : ℝ) + (1 - 1 / 2) * (2 : ℝ) ^ (2 : ℝ))) ^ (2 : ℝ)⁻¹
    have hz_mem : z ∈ Icc (1 : ℝ) 2 := hmem (by norm_num) (by norm_num) ht_mem
    change -(symmHarmonicTransform 1 2 (fun w : ℝ ↦ w⁻¹ ^ 2) z) ≤
        1 / 2 * -(symmHarmonicTransform 1 2 (fun w : ℝ ↦ w⁻¹ ^ 2) 2) +
          (1 - 1 / 2) * -(symmHarmonicTransform 1 2 (fun w : ℝ ↦ w⁻¹ ^ 2) 1) at h
    rw [hsym_eval z hz_mem, hsym_eval 1 (by norm_num), hsym_eval 2 (by norm_num)] at h
    have hsq_val : z⁻¹ ^ 2 = 5 / 8 := by
      have hz := harmonicTwoComb_inv_sq (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
        ht_mem
      change z⁻¹ ^ 2 = 1 / 2 * 2⁻¹ ^ 2 + (1 - 1 / 2) * 1⁻¹ ^ 2 at hz
      rw [hz]; norm_num
    have hz_gt : (3 / 4 : ℝ) < z⁻¹ := by
      nlinarith [hsq_val, inv_nonneg.mpr (zero_le_one.trans hz_mem.1)]
    linarith

/-- Symmetrized harmonic Hermite–Hadamard double inequality: if `a < b`, `f` is symmetrized
harmonically convex on `[a, b]`, and `f` is interval integrable on `a..b`, then
`f (2 * a * b / (a + b)) ≤ a * b / (b - a) * ∫ x in a..b, f x / x ^ 2 ≤ (f a + f b) / 2`. -/
theorem SymmHarmonicallyConvexOn.hermiteHadamard_bounds {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : SymmHarmonicallyConvexOn a b f) (hfi : IntervalIntegrable f volume a b) :
    f (2 * a * b / (a + b)) ≤ a * b / (b - a) * (∫ x in a..b, f x / x ^ 2) ∧
      a * b / (b - a) * (∫ x in a..b, f x / x ^ 2) ≤ (f a + f b) / 2 := by
  have h0 : (0 : ℝ) ∉ Icc a b := hf.zero_notMem
  obtain ⟨_, ha_ne, hb_ne, _, hab_ne⟩ := zero_notMem_Icc_dichotomy hab.le h0
  have hhh := HarmonicallyConvexOn.hermiteHadamard_bounds hab hf
    (hf.intervalIntegrable_symmHarmonicTransform hab.le)
  rw [symmHarmonicTransform_harmonicMean ha_ne hb_ne hab_ne,
    integral_symmHarmonicTransform_div_sq hab.le h0 hfi,
    symmHarmonicTransform_left ha_ne hb_ne, symmHarmonicTransform_right ha_ne hb_ne] at hhh
  simpa only [show ((f a + f b) / 2 + (f a + f b) / 2) / 2 = (f a + f b) / 2 by ring] using hhh

/-- Concave counterpart of the symmetrized harmonic Hermite–Hadamard double inequality: if
`a < b`, `f` is symmetrized harmonically concave on `[a, b]`, and `f` is interval integrable on
`a..b`, then
`(f a + f b) / 2 ≤ a * b / (b - a) * ∫ x in a..b, f x / x ^ 2 ≤ f (2 * a * b / (a + b))`. -/
theorem SymmHarmonicallyConcaveOn.hermiteHadamard_bounds {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : SymmHarmonicallyConcaveOn a b f) (hfi : IntervalIntegrable f volume a b) :
    (f a + f b) / 2 ≤ a * b / (b - a) * (∫ x in a..b, f x / x ^ 2) ∧
      a * b / (b - a) * (∫ x in a..b, f x / x ^ 2) ≤ f (2 * a * b / (a + b)) := by
  have hneg := (symmHarmonicallyConcaveOn_iff_neg.mp hf).hermiteHadamard_bounds hab hfi.neg
  have hdiv : (∫ x in a..b, (-f) x / x ^ 2) = -∫ x in a..b, f x / x ^ 2 := by
    simp only [Pi.neg_apply, neg_div, intervalIntegral.integral_neg]
  rw [hdiv] at hneg; simp only [Pi.neg_apply] at hneg
  exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩

end SymmHarmonicConvexity

end Papers.arxiv_1711_08051

