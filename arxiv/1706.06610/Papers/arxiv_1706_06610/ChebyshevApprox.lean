module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanzhe Xi, Ruipeng Li, Yousef Saad, "Fast
   computation of spectral densities for generalized eigenvalue problems", arXiv:1706.06610 (v1),
   https://arxiv.org/abs/1706.06610. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure

import PaperLib.NumericalAnalysis.Approximation.ChebyshevL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Parseval

/-!
# Chebyshev Expansions, Quadrature, and General Bernstein-Ellipse Bounds

This module formalizes under standard Lean axioms the affine interval rescaling, Chebyshev
weighted inner product and norm, orthonormal first-kind Chebyshev polynomials, integral Chebyshev
expansions, Gauss--Chebyshev quadrature exactness, and general Bernstein-ellipse error bounds from
Section 2.1 and Theorem 2.1 of `arXiv:1706.06610v1`.

## Main declarations

* `Papers.arxiv_1706_06610.intervalCenter`, `Papers.arxiv_1706_06610.intervalHalfWidth`,
  `Papers.arxiv_1706_06610.toUnitInterval`, `Papers.arxiv_1706_06610.fromUnitInterval`: affine
  rescaling between $[a, b]$ and $[-1, 1]$.
* `Papers.arxiv_1706_06610.chebyshevFactor`, `Papers.arxiv_1706_06610.chebyshevInner`,
  `Papers.arxiv_1706_06610.chebyshevNorm`, `Papers.arxiv_1706_06610.orthonormalChebyshev`,
  `Papers.arxiv_1706_06610.chebyshevCoeff`, `Papers.arxiv_1706_06610.chebyshevTruncated`:
  Chebyshev $L^2(\mu_T)$ inner product, norm, orthonormal basis, and truncated expansion.
* `Papers.arxiv_1706_06610.chebyshevCoeff_eq_bernsteinChebyshevCoeff`,
  `Papers.arxiv_1706_06610.chebyshevTruncated_eq_bernsteinChebyshevPartialSum`: identification
  with complex Bernstein-ellipse Laurent series.
* `Papers.arxiv_1706_06610.gaussChebyshevQuad`,
  `Papers.arxiv_1706_06610.gaussChebyshevQuad_eval_eq_integral`,
  `Papers.arxiv_1706_06610.gaussChebyshevQuad_chebyshevTruncated_orthonormalChebyshev`:
  Gauss--Chebyshev quadrature exactness for degree $\le 2\nu - 1$ and truncated Chebyshev inner
  products.
* `Papers.arxiv_1706_06610.abs_sub_chebyshevTruncated_le`,
  `Papers.arxiv_1706_06610.sSup_abs_sub_chebyshevTruncated_le`,
  `Papers.arxiv_1706_06610.abs_chebyshevCoeff_le`,
  `Papers.arxiv_1706_06610.chebyshevNorm_sub_chebyshevTruncated_le`: uniform truncation error,
  geometric coefficient decay, and weighted-$L^2$ error bounds on `Complex.bernsteinEllipse`.

## Source correspondence

`gdos.tex` (`arXiv:1706.06610v1`, Section 2.1--Section 2.2, lines 379--616):
* Affine change of variables (line 412): `intervalCenter`, `intervalHalfWidth`, `toUnitInterval`,
  `fromUnitInterval`.
* Equations (2.4)--(2.7) and Gauss--Chebyshev quadrature analysis (lines 420--478):
  `chebyshevFactor`, `chebyshevInner`, `chebyshevNorm`, `orthonormalChebyshev`, `chebyshevCoeff`,
  `chebyshevTruncated`, `gaussChebyshevQuad`,
  `gaussChebyshevQuad_chebyshevTruncated_orthonormalChebyshev`.
* Theorem 2.1, equations (2.10) and (2.16): `sSup_abs_sub_chebyshevTruncated_le`,
  `abs_sub_chebyshevTruncated_le`, `abs_chebyshevCoeff_le`.
-/

public section

open scoped Polynomial ENNReal Topology

namespace Papers.arxiv_1706_06610

/-! ### Section 2.1: Affine interval rescaling -/

/-- Midpoint $c = (a + b) / 2$ of a real spectral interval $[a, b]$. -/
noncomputable def intervalCenter (a b : ℝ) : ℝ := (a + b) / 2

/-- Explicit formula for `intervalCenter`. -/
theorem intervalCenter_def (a b : ℝ) : intervalCenter a b = (a + b) / 2 := by rfl

/-- Half-width $h = (b - a) / 2$ of a real spectral interval $[a, b]$. -/
noncomputable def intervalHalfWidth (a b : ℝ) : ℝ := (b - a) / 2

/-- Explicit formula for `intervalHalfWidth`. -/
theorem intervalHalfWidth_def (a b : ℝ) : intervalHalfWidth a b = (b - a) / 2 := by rfl

/-- Affine map $\lambda \mapsto (\lambda - c) / h$ rescaling $[a, b]$ onto $[-1, 1]$. -/
noncomputable def toUnitInterval (a b lam : ℝ) : ℝ :=
  (lam - intervalCenter a b) / intervalHalfWidth a b

/-- Explicit formula for `toUnitInterval`. -/
theorem toUnitInterval_def (a b lam : ℝ) :
    toUnitInterval a b lam = (lam - intervalCenter a b) / intervalHalfWidth a b := by rfl

/-- Inverse affine map $t \mapsto c + h t$ rescaling $[-1, 1]$ onto $[a, b]$. -/
noncomputable def fromUnitInterval (a b t : ℝ) : ℝ :=
  intervalCenter a b + intervalHalfWidth a b * t

/-- Explicit formula for `fromUnitInterval`. -/
theorem fromUnitInterval_def (a b t : ℝ) :
    fromUnitInterval a b t = intervalCenter a b + intervalHalfWidth a b * t := by rfl

/-- Positivity of `intervalCenter a b` when $0 < a \le b$. -/
theorem intervalCenter_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : 0 < intervalCenter a b := by
  rw [intervalCenter_def]; linarith

/-- Positivity of `intervalHalfWidth a b` when $a < b$. -/
theorem intervalHalfWidth_pos {a b : ℝ} (hab : a < b) : 0 < intervalHalfWidth a b := by
  rw [intervalHalfWidth_def]; linarith

/-- Nonnegativity of `intervalHalfWidth a b` when $a \le b$. -/
theorem intervalHalfWidth_nonneg {a b : ℝ} (hab : a ≤ b) : 0 ≤ intervalHalfWidth a b := by
  rw [intervalHalfWidth_def]; linarith

/-- Difference $c - h = a$ between midpoint and half-width. -/
@[simp, grind =]
theorem intervalCenter_sub_intervalHalfWidth (a b : ℝ) :
    intervalCenter a b - intervalHalfWidth a b = a := by
  rw [intervalCenter_def, intervalHalfWidth_def]; ring

/-- Sum $c + h = b$ of midpoint and half-width. -/
@[simp, grind =]
theorem intervalCenter_add_intervalHalfWidth (a b : ℝ) :
    intervalCenter a b + intervalHalfWidth a b = b := by
  rw [intervalCenter_def, intervalHalfWidth_def]; ring

/-- Product identity $c^2 - h^2 = a b$ for midpoint and half-width. -/
theorem intervalCenter_sq_sub_intervalHalfWidth_sq (a b : ℝ) :
    intervalCenter a b ^ 2 - intervalHalfWidth a b ^ 2 = a * b := by
  rw [intervalCenter_def, intervalHalfWidth_def]; ring

/-- Value of `fromUnitInterval a b` at $0$. -/
@[simp, grind =]
theorem fromUnitInterval_zero (a b : ℝ) : fromUnitInterval a b 0 = intervalCenter a b := by
  simp [fromUnitInterval_def]

/-- Value of `fromUnitInterval a b` at $1$. -/
@[simp, grind =]
theorem fromUnitInterval_one (a b : ℝ) : fromUnitInterval a b 1 = b := by
  rw [fromUnitInterval_def, mul_one, intervalCenter_add_intervalHalfWidth]

/-- Value of `fromUnitInterval a b` at $-1$. -/
@[simp, grind =]
theorem fromUnitInterval_neg_one (a b : ℝ) : fromUnitInterval a b (-1) = a := by
  rw [fromUnitInterval_def, mul_neg_one, ← sub_eq_add_neg, intervalCenter_sub_intervalHalfWidth]

/-- Value of `toUnitInterval a b` at `intervalCenter a b`. -/
@[simp, grind =]
theorem toUnitInterval_center (a b : ℝ) : toUnitInterval a b (intervalCenter a b) = 0 := by
  simp [toUnitInterval_def]

/-- Value of `toUnitInterval a b` at $a$ when $a < b$. -/
@[simp, grind =]
theorem toUnitInterval_left {a b : ℝ} (hab : a < b) : toUnitInterval a b a = -1 := by
  have hh : intervalHalfWidth a b ≠ 0 := (intervalHalfWidth_pos hab).ne'
  have hnum : a - intervalCenter a b = -intervalHalfWidth a b := by
    rw [intervalCenter_def, intervalHalfWidth_def]; ring
  rw [toUnitInterval_def, hnum, neg_div, div_self hh]

/-- Value of `toUnitInterval a b` at $b$ when $a < b$. -/
@[simp, grind =]
theorem toUnitInterval_right {a b : ℝ} (hab : a < b) : toUnitInterval a b b = 1 := by
  have hh : intervalHalfWidth a b ≠ 0 := (intervalHalfWidth_pos hab).ne'
  have hnum : b - intervalCenter a b = intervalHalfWidth a b := by
    rw [intervalCenter_def, intervalHalfWidth_def]; ring
  rw [toUnitInterval_def, hnum, div_self hh]

/-- Round-trip identity `toUnitInterval a b (fromUnitInterval a b t) = t` for $a < b$. -/
@[simp, grind =]
theorem toUnitInterval_fromUnitInterval {a b : ℝ} (hab : a < b) (t : ℝ) :
    toUnitInterval a b (fromUnitInterval a b t) = t := by
  have hh : intervalHalfWidth a b ≠ 0 := (intervalHalfWidth_pos hab).ne'
  rw [toUnitInterval_def, fromUnitInterval_def, add_sub_cancel_left, mul_div_cancel_left₀ _ hh]

/-- Round-trip identity `fromUnitInterval a b (toUnitInterval a b lam) = lam` for $a < b$. -/
@[simp, grind =]
theorem fromUnitInterval_toUnitInterval {a b : ℝ} (hab : a < b) (lam : ℝ) :
    fromUnitInterval a b (toUnitInterval a b lam) = lam := by
  have hh : intervalHalfWidth a b ≠ 0 := (intervalHalfWidth_pos hab).ne'
  rw [fromUnitInterval_def, toUnitInterval_def, mul_div_cancel₀ _ hh, add_sub_cancel]

/-- Membership characterization `toUnitInterval a b lam ∈ [-1, 1] ↔ lam ∈ [a, b]` for $a < b$. -/
@[grind =]
theorem toUnitInterval_mem_Icc_iff {a b lam : ℝ} (hab : a < b) :
    toUnitInterval a b lam ∈ Set.Icc (-1 : ℝ) 1 ↔ lam ∈ Set.Icc a b := by
  have hh : 0 < intervalHalfWidth a b := intervalHalfWidth_pos hab
  rw [toUnitInterval_def, Set.mem_Icc, Set.mem_Icc, le_div_iff₀ hh, div_le_iff₀ hh,
    intervalCenter_def, intervalHalfWidth_def]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Membership characterization `fromUnitInterval a b t ∈ [a, b] ↔ t ∈ [-1, 1]` for $a < b$. -/
@[grind =]
theorem fromUnitInterval_mem_Icc_iff {a b t : ℝ} (hab : a < b) :
    fromUnitInterval a b t ∈ Set.Icc a b ↔ t ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [fromUnitInterval_def, Set.mem_Icc, Set.mem_Icc, intervalCenter_def, intervalHalfWidth_def]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> nlinarith [hab]

/-- Whenever $a \le b$ and $t \in [-1, 1]$, `fromUnitInterval a b t ∈ [a, b]`. -/
theorem fromUnitInterval_mem_Icc {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    fromUnitInterval a b t ∈ Set.Icc a b := by
  rw [fromUnitInterval_def, intervalCenter_def, intervalHalfWidth_def]
  constructor <;> nlinarith [ht.1, ht.2]

/-- Image of $[a, b]$ under `toUnitInterval a b` equals $[-1, 1]$ when $a < b$. -/
theorem image_toUnitInterval_Icc {a b : ℝ} (hab : a < b) :
    toUnitInterval a b '' Set.Icc a b = Set.Icc (-1 : ℝ) 1 := by
  ext t; constructor
  · rintro ⟨lam, hlam, rfl⟩; exact (toUnitInterval_mem_Icc_iff hab).mpr hlam
  · intro ht
    exact ⟨fromUnitInterval a b t, (fromUnitInterval_mem_Icc_iff hab).mpr ht,
      toUnitInterval_fromUnitInterval hab t⟩

/-- Image of $[-1, 1]$ under `fromUnitInterval a b` equals $[a, b]$ when $a < b$. -/
theorem image_fromUnitInterval_Icc {a b : ℝ} (hab : a < b) :
    fromUnitInterval a b '' Set.Icc (-1 : ℝ) 1 = Set.Icc a b := by
  ext lam; constructor
  · rintro ⟨t, ht, rfl⟩; exact (fromUnitInterval_mem_Icc_iff hab).mpr ht
  · intro hlam
    exact ⟨toUnitInterval a b lam, (toUnitInterval_mem_Icc_iff hab).mpr hlam,
      fromUnitInterval_toUnitInterval hab lam⟩

/-- Positivity $0 < c + h t$ of `fromUnitInterval a b t` for $0 < a \le b$ and $t \in [-1, 1]$. -/
theorem fromUnitInterval_pos {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) : 0 < fromUnitInterval a b t :=
  lt_of_lt_of_le ha (fromUnitInterval_mem_Icc hab ht).1

/-- For $0 < a < b$, the ratio $c / h$ strictly exceeds $1$. -/
theorem one_lt_intervalCenter_div_intervalHalfWidth {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    1 < intervalCenter a b / intervalHalfWidth a b := by
  rw [one_lt_div (intervalHalfWidth_pos hab)]
  linarith [intervalCenter_sub_intervalHalfWidth a b]

/-! ### Section 2.1: Chebyshev inner product, orthonormal polynomials, and Gauss--Chebyshev rule -/

/-- Normalization factor $2 - \delta_{i0}$, equal to $1$ for $i = 0$ and $2$ for $i \ge 1$. -/
noncomputable def chebyshevFactor (i : ℕ) : ℝ := if i = 0 then 1 else 2

/-- Explicit formula for `chebyshevFactor`. -/
theorem chebyshevFactor_def (i : ℕ) : chebyshevFactor i = if i = 0 then 1 else 2 := by rfl

/-- At $i = 0$, `chebyshevFactor 0 = 1`. -/
@[simp, grind =]
theorem chebyshevFactor_zero : chebyshevFactor 0 = 1 := by rfl

/-- At $i + 1$, `chebyshevFactor (i + 1) = 2`. -/
@[simp, grind =]
theorem chebyshevFactor_succ (i : ℕ) : chebyshevFactor (i + 1) = 2 := by rfl

/-- For nonzero $i$, `chebyshevFactor i = 2`. -/
theorem chebyshevFactor_of_ne_zero {i : ℕ} (hi : i ≠ 0) : chebyshevFactor i = 2 :=
  ite_eq_right hi

/-- Strict positivity of `chebyshevFactor i`. -/
theorem chebyshevFactor_pos (i : ℕ) : 0 < chebyshevFactor i := by
  rcases eq_or_ne i 0 with rfl | hi
  · norm_num
  · rw [chebyshevFactor_of_ne_zero hi]; norm_num

/-- Nonnegativity of `chebyshevFactor i`. -/
theorem chebyshevFactor_nonneg (i : ℕ) : 0 ≤ chebyshevFactor i := (chebyshevFactor_pos i).le

/-- Product `(chebyshevFactor i / Real.pi) * TauCeti.chebyshevTNormSq i = 1`. -/
theorem chebyshevFactor_div_pi_mul_normSq (i : ℕ) :
    (chebyshevFactor i / Real.pi) * TauCeti.chebyshevTNormSq i = 1 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rcases eq_or_ne i 0 with rfl | hi
  · rw [chebyshevFactor_zero, TauCeti.chebyshevTNormSq_zero, one_div_mul_cancel hpi]
  · rw [chebyshevFactor_of_ne_zero hi, TauCeti.chebyshevTNormSq_of_ne_zero hi]; field_simp

private lemma inv_sqrt_chebyshevTNormSq_eq (i : ℕ) :
    (Real.sqrt (TauCeti.chebyshevTNormSq i))⁻¹ = Real.sqrt (chebyshevFactor i / Real.pi) := by
  rw [← Real.sqrt_inv]
  congr 1
  exact inv_eq_of_mul_eq_one_left (chebyshevFactor_div_pi_mul_normSq i)

/-- Chebyshev weighted inner product $\langle f, g \rangle_C = \int f(s) g(s)\,\mathrm{d}\mu_T(s)$
with respect to `Polynomial.Chebyshev.measureT`. -/
noncomputable def chebyshevInner (f g : ℝ → ℝ) : ℝ :=
  ∫ s, f s * g s ∂Polynomial.Chebyshev.measureT

/-- Explicit integral formula for `chebyshevInner`. -/
theorem chebyshevInner_def (f g : ℝ → ℝ) :
    chebyshevInner f g = ∫ s, f s * g s ∂Polynomial.Chebyshev.measureT := by rfl

/-- Interval-integral formula $\langle f, g \rangle_C = \int_{-1}^1 f(s) g(s) / \sqrt{1 - s^2}$. -/
theorem chebyshevInner_eq_intervalIntegral (f g : ℝ → ℝ) :
    chebyshevInner f g = ∫ s in (-1 : ℝ)..1, f s * g s / Real.sqrt (1 - s ^ 2) := by
  rw [chebyshevInner_def, Polynomial.Chebyshev.integral_measureT]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [Real.sqrt_inv, div_eq_mul_inv]

/-- Trigonometric integral formula
$\langle f, g \rangle_C = \int_0^\pi f(\cos\theta)g(\cos\theta)\,\mathrm{d}\theta$. -/
theorem chebyshevInner_eq_integral_cos (f g : ℝ → ℝ) :
    chebyshevInner f g = ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * g (Real.cos θ) :=
  Polynomial.Chebyshev.integral_measureT_eq_integral_cos

/-- Symmetry of `chebyshevInner`. -/
theorem chebyshevInner_comm (f g : ℝ → ℝ) : chebyshevInner f g = chebyshevInner g f := by
  simp_rw [chebyshevInner_def, mul_comm]

/-- Left zero law for `chebyshevInner`. -/
@[simp, grind =]
theorem chebyshevInner_zero_left (g : ℝ → ℝ) : chebyshevInner (fun _ ↦ 0) g = 0 := by
  simp [chebyshevInner_def]

/-- Right zero law for `chebyshevInner`. -/
@[simp, grind =]
theorem chebyshevInner_zero_right (f : ℝ → ℝ) : chebyshevInner f (fun _ ↦ 0) = 0 := by
  simp [chebyshevInner_def]

/-- Left scalar linearity of `chebyshevInner`. -/
@[simp]
theorem chebyshevInner_smul_left (c : ℝ) (f g : ℝ → ℝ) :
    chebyshevInner (fun s ↦ c * f s) g = c * chebyshevInner f g := by
  simp_rw [chebyshevInner_def, mul_assoc]
  exact MeasureTheory.integral_const_mul c _

/-- Right scalar linearity of `chebyshevInner`. -/
@[simp]
theorem chebyshevInner_smul_right (c : ℝ) (f g : ℝ → ℝ) :
    chebyshevInner f (fun s ↦ c * g s) = c * chebyshevInner f g := by
  rw [chebyshevInner_comm, chebyshevInner_smul_left, chebyshevInner_comm]

/-- Congruence of `chebyshevInner` for functions agreeing on $[-1, 1]$. -/
theorem chebyshevInner_congr_Icc {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf : Set.EqOn f₁ f₂ (Set.Icc (-1 : ℝ) 1)) (hg : Set.EqOn g₁ g₂ (Set.Icc (-1 : ℝ) 1)) :
    chebyshevInner f₁ g₁ = chebyshevInner f₂ g₂ := by
  rw [chebyshevInner_def, chebyshevInner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [TauCeti.ae_mem_Icc_measureT] with s hs
  rw [hf hs, hg hs]

/-- Orthogonality of $T_i$ and $T_j$ ($i \neq j$) with respect to `chebyshevInner`. -/
theorem chebyshevInner_T_of_ne {i j : ℕ} (hij : i ≠ j) :
    chebyshevInner (fun s ↦ (Polynomial.Chebyshev.T ℝ i).eval s)
      (fun s ↦ (Polynomial.Chebyshev.T ℝ j).eval s) = 0 :=
  Polynomial.Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne hij

/-- Chebyshev weighted $L^2$ seminorm $\|f\|_C = (\int f(s)^2\,\mathrm{d}\mu_T(s))^{1/2}$. -/
noncomputable def chebyshevNorm (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ s, (f s) ^ 2 ∂Polynomial.Chebyshev.measureT)

/-- Explicit integral formula for `chebyshevNorm`. -/
theorem chebyshevNorm_def (f : ℝ → ℝ) :
    chebyshevNorm f = Real.sqrt (∫ s, (f s) ^ 2 ∂Polynomial.Chebyshev.measureT) := by rfl

/-- Relation $\|f\|_C = \sqrt{\langle f, f \rangle_C}$. -/
theorem chebyshevNorm_eq_sqrt_chebyshevInner (f : ℝ → ℝ) :
    chebyshevNorm f = Real.sqrt (chebyshevInner f f) := by
  simp_rw [chebyshevNorm_def, chebyshevInner_def, sq]

/-- Interval-integral formula
$\|f\|_C = (\int_{-1}^1 f(s)^2 / \sqrt{1 - s^2}\,\mathrm{d}s)^{1/2}$. -/
theorem chebyshevNorm_eq_intervalIntegral (f : ℝ → ℝ) :
    chebyshevNorm f = Real.sqrt (∫ s in (-1 : ℝ)..1, (f s) ^ 2 / Real.sqrt (1 - s ^ 2)) := by
  rw [chebyshevNorm_eq_sqrt_chebyshevInner, chebyshevInner_eq_intervalIntegral]
  simp_rw [sq]

/-- Nonnegativity of `chebyshevNorm f`. -/
theorem chebyshevNorm_nonneg (f : ℝ → ℝ) : 0 ≤ chebyshevNorm f := Real.sqrt_nonneg _

/-- Zero function has `chebyshevNorm` equal to $0$. -/
@[simp, grind =]
theorem chebyshevNorm_zero : chebyshevNorm (fun _ ↦ 0) = 0 := by simp [chebyshevNorm_def]

/-- Squared Chebyshev $L^2$ norm identity $\|f\|_C^2 = \int f(s)^2\,\mathrm{d}\mu_T(s)$. -/
theorem chebyshevNorm_sq (f : ℝ → ℝ) :
    chebyshevNorm f ^ 2 = ∫ s, (f s) ^ 2 ∂Polynomial.Chebyshev.measureT := by
  rw [chebyshevNorm_def]
  exact Real.sq_sqrt (MeasureTheory.integral_nonneg fun s ↦ sq_nonneg (f s))

/-- Congruence of `chebyshevNorm` for functions agreeing on $[-1, 1]$. -/
theorem chebyshevNorm_congr_Icc {f₁ f₂ : ℝ → ℝ} (hf : Set.EqOn f₁ f₂ (Set.Icc (-1 : ℝ) 1)) :
    chebyshevNorm f₁ = chebyshevNorm f₂ := by
  rw [chebyshevNorm_eq_sqrt_chebyshevInner, chebyshevNorm_eq_sqrt_chebyshevInner,
    chebyshevInner_congr_Icc hf hf]

/-- Squared Chebyshev $L^2$ norm of $T_0$: $\|T_0\|_C^2 = \pi$. -/
theorem chebyshevNorm_sq_T_zero :
    chebyshevNorm (fun s ↦ (Polynomial.Chebyshev.T ℝ 0).eval s) ^ 2 = Real.pi := by
  rw [chebyshevNorm_sq]
  simpa [sq] using Polynomial.Chebyshev.integral_eval_T_real_mul_self_measureT_zero

/-- Squared Chebyshev $L^2$ norm of $T_i$ for $i \neq 0$: $\|T_i\|_C^2 = \pi / 2$. -/
theorem chebyshevNorm_sq_T_of_ne_zero {i : ℕ} (hi : i ≠ 0) :
    chebyshevNorm (fun s ↦ (Polynomial.Chebyshev.T ℝ i).eval s) ^ 2 = Real.pi / 2 := by
  rw [chebyshevNorm_sq]
  simpa [sq] using Polynomial.Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero hi

/-- Unified squared Chebyshev $L^2$ norm formula $\|T_i\|_C^2 = \pi / (2 - \delta_{i0})$. -/
theorem chebyshevNorm_sq_T (i : ℕ) :
    chebyshevNorm (fun s ↦ (Polynomial.Chebyshev.T ℝ i).eval s) ^ 2 =
      Real.pi / chebyshevFactor i := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [Nat.cast_zero, chebyshevNorm_sq_T_zero, chebyshevFactor_zero, div_one]
  · rw [chebyshevNorm_sq_T_of_ne_zero hi, chebyshevFactor_of_ne_zero hi]

/-- Orthonormal first-kind Chebyshev polynomial
$\hat{T}_i = \sqrt{(2 - \delta_{i0}) / \pi}\,T_i \in \mathbb{R}[X]$. -/
noncomputable def orthonormalChebyshev (i : ℕ) : ℝ[X] :=
  Real.sqrt (chebyshevFactor i / Real.pi) • Polynomial.Chebyshev.T ℝ i

/-- Explicit formula for `orthonormalChebyshev`. -/
theorem orthonormalChebyshev_def (i : ℕ) :
    orthonormalChebyshev i =
      Real.sqrt (chebyshevFactor i / Real.pi) • Polynomial.Chebyshev.T ℝ i := by rfl

/-- Evaluation of `orthonormalChebyshev i` at $s \in \mathbb{R}$. -/
@[simp, grind =]
theorem eval_orthonormalChebyshev (i : ℕ) (s : ℝ) :
    (orthonormalChebyshev i).eval s =
      Real.sqrt (chebyshevFactor i / Real.pi) * (Polynomial.Chebyshev.T ℝ i).eval s := by
  simp [orthonormalChebyshev_def]

/-- Equality `(orthonormalChebyshev i).eval s = TauCeti.normalizedChebyshevT i s`. -/
theorem eval_orthonormalChebyshev_eq_normalizedChebyshevT (i : ℕ) (s : ℝ) :
    (orthonormalChebyshev i).eval s = TauCeti.normalizedChebyshevT i s := by
  rw [eval_orthonormalChebyshev, TauCeti.normalizedChebyshevT_def, div_eq_mul_inv,
    ← div_eq_mul_inv (chebyshevFactor i) Real.pi, ← inv_sqrt_chebyshevTNormSq_eq i]
  rw [div_eq_mul_inv, mul_comm]

/-- Exact degree $\deg(\hat{T}_i) = i$ of `orthonormalChebyshev i`. -/
@[simp, grind =]
theorem natDegree_orthonormalChebyshev (i : ℕ) :
    (orthonormalChebyshev i).natDegree = i := by
  have hc : Real.sqrt (chebyshevFactor i / Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos (chebyshevFactor_pos i) Real.pi_pos)).ne'
  rw [orthonormalChebyshev_def, Polynomial.natDegree_smul _ hc, Polynomial.Chebyshev.natDegree_T,
    Int.natAbs_natCast]

/-- Orthonormality $\langle \hat{T}_i, \hat{T}_j \rangle_C = \delta_{ij}$ of
`orthonormalChebyshev`. -/
theorem chebyshevInner_orthonormalChebyshev (i j : ℕ) :
    chebyshevInner (fun s ↦ (orthonormalChebyshev i).eval s)
      (fun s ↦ (orthonormalChebyshev j).eval s) = if i = j then 1 else 0 := by
  simp_rw [chebyshevInner_def, eval_orthonormalChebyshev_eq_normalizedChebyshevT]
  exact TauCeti.integral_normalizedChebyshevT_mul_normalizedChebyshevT_measureT_eq_ite i j

/-- Unit Chebyshev $L^2$ norm $\|\hat{T}_i\|_C = 1$ of every `orthonormalChebyshev i`. -/
theorem chebyshevNorm_orthonormalChebyshev (i : ℕ) :
    chebyshevNorm (fun s ↦ (orthonormalChebyshev i).eval s) = 1 := by
  rw [chebyshevNorm_eq_sqrt_chebyshevInner, chebyshevInner_orthonormalChebyshev]; simp

/-! ### Section 2.1: Integral Chebyshev expansion and Bernstein-ellipse bridge -/

/-- Integral Chebyshev expansion coefficient
$\gamma_i(f) = \frac{2 - \delta_{i0}}{\pi} \int_{-1}^1 \frac{f(s) T_i(s)}{\sqrt{1 - s^2}}\,
\mathrm{d}s$. -/
noncomputable def chebyshevCoeff (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  (chebyshevFactor i / Real.pi) *
    ∫ s, f s * (Polynomial.Chebyshev.T ℝ i).eval s ∂Polynomial.Chebyshev.measureT

/-- Explicit integral formula for `chebyshevCoeff`. -/
theorem chebyshevCoeff_def (f : ℝ → ℝ) (i : ℕ) :
    chebyshevCoeff f i =
      (chebyshevFactor i / Real.pi) *
        ∫ s, f s * (Polynomial.Chebyshev.T ℝ i).eval s ∂Polynomial.Chebyshev.measureT := by rfl

/-- Expression of `chebyshevCoeff f i` via `chebyshevInner`. -/
theorem chebyshevCoeff_eq_chebyshevInner (f : ℝ → ℝ) (i : ℕ) :
    chebyshevCoeff f i =
      (chebyshevFactor i / Real.pi) *
        chebyshevInner f (fun s ↦ (Polynomial.Chebyshev.T ℝ i).eval s) := by rfl

/-- Interval-integral formula for `chebyshevCoeff f i`. -/
theorem chebyshevCoeff_eq_intervalIntegral (f : ℝ → ℝ) (i : ℕ) :
    chebyshevCoeff f i =
      (chebyshevFactor i / Real.pi) *
        ∫ s in (-1 : ℝ)..1, f s * (Polynomial.Chebyshev.T ℝ i).eval s / Real.sqrt (1 - s ^ 2) := by
  rw [chebyshevCoeff_eq_chebyshevInner, chebyshevInner_eq_intervalIntegral]

/-- Trigonometric integral formula
$\gamma_i(f) = \frac{2 - \delta_{i0}}{\pi} \int_0^\pi f(\cos\theta)\cos(i\theta)\,\mathrm{d}\theta$.
-/
theorem chebyshevCoeff_eq_integral_cos (f : ℝ → ℝ) (i : ℕ) :
    chebyshevCoeff f i =
      (chebyshevFactor i / Real.pi) *
        ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * Real.cos ((i : ℝ) * θ) := by
  rw [chebyshevCoeff_eq_chebyshevInner, chebyshevInner_eq_integral_cos]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]

/-- Congruence of `chebyshevCoeff` for functions agreeing on $[-1, 1]$. -/
theorem chebyshevCoeff_congr_Icc {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Icc (-1 : ℝ) 1))
    (i : ℕ) : chebyshevCoeff f i = chebyshevCoeff g i := by
  rw [chebyshevCoeff_eq_chebyshevInner, chebyshevCoeff_eq_chebyshevInner,
    chebyshevInner_congr_Icc hfg (Set.eqOn_refl _ _)]

/-- Chebyshev coefficients of the zero function vanish. -/
@[simp, grind =]
theorem chebyshevCoeff_zero_fun (i : ℕ) : chebyshevCoeff (fun _ ↦ 0) i = 0 := by
  simp [chebyshevCoeff_def]

/-- Relation $\langle f, \hat{T}_i \rangle_C = \sqrt{\pi / (2 - \delta_{i0})}\,\gamma_i(f)$. -/
theorem chebyshevInner_orthonormalChebyshev_right (f : ℝ → ℝ) (i : ℕ) :
    chebyshevInner f (fun s ↦ (orthonormalChebyshev i).eval s) =
      Real.sqrt (Real.pi / chebyshevFactor i) * chebyshevCoeff f i := by
  have hf_pos : 0 < chebyshevFactor i := chebyshevFactor_pos i
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  simp_rw [eval_orthonormalChebyshev, chebyshevInner_smul_right, chebyshevCoeff_eq_chebyshevInner]
  rw [← mul_assoc]
  congr 1
  rw [Real.sqrt_div hf_pos.le, Real.sqrt_div hpi_pos.le]
  have hsf_ne : Real.sqrt (chebyshevFactor i) ≠ 0 := (Real.sqrt_pos.mpr hf_pos).ne'
  have hsp_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
  field_simp
  rw [Real.sq_sqrt hpi_pos.le, Real.sq_sqrt hf_pos.le, mul_comm]

/-- Termwise identity $\gamma_i(f) T_i = \langle f, \hat{T}_i \rangle_C \hat{T}_i$. -/
theorem chebyshevCoeff_smul_T_eq_orthonormalChebyshev (f : ℝ → ℝ) (i : ℕ) :
    chebyshevCoeff f i • Polynomial.Chebyshev.T ℝ i =
      chebyshevInner f (fun s ↦ (orthonormalChebyshev i).eval s) • orthonormalChebyshev i := by
  have hnn : 0 ≤ chebyshevFactor i / Real.pi := div_nonneg (chebyshevFactor_nonneg i) Real.pi_pos.le
  simp_rw [eval_orthonormalChebyshev, chebyshevInner_smul_right, orthonormalChebyshev_def,
    smul_smul, chebyshevCoeff_eq_chebyshevInner]
  congr 1
  let I : ℝ := chebyshevInner f (fun s ↦ (Polynomial.Chebyshev.T ℝ i).eval s)
  calc (chebyshevFactor i / Real.pi) * I
      = (Real.sqrt (chebyshevFactor i / Real.pi) * Real.sqrt (chebyshevFactor i / Real.pi)) *
          I := by rw [Real.mul_self_sqrt hnn]
    _ = (Real.sqrt (chebyshevFactor i / Real.pi) * I) *
          Real.sqrt (chebyshevFactor i / Real.pi) := by ring

/-- Truncated degree-$k$ Chebyshev polynomial expansion
$f_k = \sum_{i=0}^k \gamma_i(f) T_i \in \mathbb{R}[X]$. -/
noncomputable def chebyshevTruncated (f : ℝ → ℝ) (k : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (k + 1), chebyshevCoeff f i • Polynomial.Chebyshev.T ℝ i

/-- Explicit finite-sum formula for `chebyshevTruncated`. -/
theorem chebyshevTruncated_def (f : ℝ → ℝ) (k : ℕ) :
    chebyshevTruncated f k =
      ∑ i ∈ Finset.range (k + 1), chebyshevCoeff f i • Polynomial.Chebyshev.T ℝ i := by rfl

/-- Evaluation of `chebyshevTruncated f k` at $t \in \mathbb{R}$. -/
@[simp, grind =]
theorem eval_chebyshevTruncated (f : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    (chebyshevTruncated f k).eval t =
      ∑ i ∈ Finset.range (k + 1), chebyshevCoeff f i * (Polynomial.Chebyshev.T ℝ i).eval t := by
  simp [chebyshevTruncated_def, Polynomial.eval_finsetSum]

/-- Orthonormal basis expansion
$f_k = \sum_{i=0}^k \langle f, \hat{T}_i \rangle_C \hat{T}_i$ of `chebyshevTruncated f k`. -/
theorem chebyshevTruncated_eq_sum_orthonormalChebyshev (f : ℝ → ℝ) (k : ℕ) :
    chebyshevTruncated f k =
      ∑ i ∈ Finset.range (k + 1),
        chebyshevInner f (fun s ↦ (orthonormalChebyshev i).eval s) • orthonormalChebyshev i := by
  rw [chebyshevTruncated_def]
  exact Finset.sum_congr rfl fun i _ ↦ chebyshevCoeff_smul_T_eq_orthonormalChebyshev f i

/-- Degree bound $\deg(f_k) \le k$ for `chebyshevTruncated f k`. -/
theorem natDegree_chebyshevTruncated_le (f : ℝ → ℝ) (k : ℕ) :
    (chebyshevTruncated f k).natDegree ≤ k := by
  have hmem : chebyshevTruncated f k ∈ Polynomial.degreeLE ℝ k := by
    rw [chebyshevTruncated_def]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
    rw [Polynomial.mem_degreeLE, Polynomial.Chebyshev.degree_T, Int.natAbs_natCast]
    exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  exact Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hmem)

/-- Congruence of `chebyshevTruncated` for functions agreeing on $[-1, 1]$. -/
theorem chebyshevTruncated_congr_Icc {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Icc (-1 : ℝ) 1))
    (k : ℕ) : chebyshevTruncated f k = chebyshevTruncated g k := by
  rw [chebyshevTruncated_def, chebyshevTruncated_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [chebyshevCoeff_congr_Icc hfg i]

/-- Truncated Chebyshev expansion of the zero function vanishes. -/
@[simp, grind =]
theorem chebyshevTruncated_zero_fun (k : ℕ) : chebyshevTruncated (fun _ ↦ 0) k = 0 := by
  simp [chebyshevTruncated_def]

private noncomputable def chebyshevMomentCLM (i : ℕ) : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        ∫ s, g (Set.projIcc (-1) 1 (by norm_num) s) * (Polynomial.Chebyshev.T ℝ i).eval s
          ∂Polynomial.Chebyshev.measureT
      map_add' := fun g₁ g₂ ↦ by
        simp_rw [ContinuousMap.add_apply, add_mul]
        exact MeasureTheory.integral_add
          (Polynomial.Chebyshev.integrable_measureT (by fun_prop))
          (Polynomial.Chebyshev.integrable_measureT (by fun_prop))
      map_smul' := fun c g ↦ by
        simp_rw [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact MeasureTheory.integral_const_mul c _ }
    Real.pi
    fun g ↦ by
      change ‖∫ s, g (Set.projIcc (-1) 1 (by norm_num) s) * (Polynomial.Chebyshev.T ℝ i).eval s
          ∂Polynomial.Chebyshev.measureT‖ ≤ Real.pi * ‖g‖
      have hInt :
          ‖∫ s, g (Set.projIcc (-1) 1 (by norm_num) s) * (Polynomial.Chebyshev.T ℝ i).eval s
              ∂Polynomial.Chebyshev.measureT‖ ≤
            ‖g‖ * Polynomial.Chebyshev.measureT.real Set.univ := by
        refine MeasureTheory.norm_integral_le_of_norm_le_const ?_
        filter_upwards [TauCeti.ae_mem_Icc_measureT] with s hs
        rw [Real.norm_eq_abs, abs_mul]
        calc |g (Set.projIcc (-1) 1 (by norm_num) s)| * |(Polynomial.Chebyshev.T ℝ i).eval s|
            ≤ ‖g‖ * 1 := mul_le_mul (ContinuousMap.norm_coe_le_norm g _)
                (Polynomial.Chebyshev.abs_eval_T_real_le_one i (abs_le.mpr hs))
                (abs_nonneg _) (norm_nonneg _)
          _ = ‖g‖ := mul_one _
      have hmeas : Polynomial.Chebyshev.measureT.real Set.univ = Real.pi := by
        rw [MeasureTheory.measureReal_def, TauCeti.chebyshevMeasureT_univ,
          ENNReal.toReal_ofReal Real.pi_pos.le]
      rwa [hmeas, mul_comm] at hInt

/-- Whenever $\sum_{m=0}^\infty a_m T_m|_{[-1, 1]}$ converges uniformly on $[-1, 1]$ to
$f|_{[-1, 1]}$, each integral Chebyshev coefficient `chebyshevCoeff f i` equals $a_i$. -/
theorem chebyshevCoeff_eq_of_hasSum {f : ℝ → ℝ} {a : ℕ → ℝ} {g : C(Set.Icc (-1 : ℝ) 1, ℝ)}
    (hfg : ∀ t (ht : t ∈ Set.Icc (-1 : ℝ) 1), f t = g ⟨t, ht⟩)
    (hsum : HasSum (fun m : ℕ ↦
      a m • (Polynomial.Chebyshev.T ℝ m).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) g)
    (i : ℕ) : chebyshevCoeff f i = a i := by
  have hmap := hsum.map (chebyshevMomentCLM i) (chebyshevMomentCLM i).continuous
  have hRHS : chebyshevMomentCLM i g =
      ∫ s, f s * (Polynomial.Chebyshev.T ℝ i).eval s ∂Polynomial.Chebyshev.measureT := by
    change ∫ s, g (Set.projIcc (-1) 1 (by norm_num) s) * (Polynomial.Chebyshev.T ℝ i).eval s
        ∂Polynomial.Chebyshev.measureT = _
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [TauCeti.ae_mem_Icc_measureT] with s hs
    rw [Set.projIcc_of_mem (by norm_num) hs, ← hfg s hs]
  have hterm : ∀ m : ℕ,
      chebyshevMomentCLM i
          (a m • (Polynomial.Chebyshev.T ℝ m).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
        if m = i then a i * TauCeti.chebyshevTNormSq i else 0 := fun m ↦ by
    rw [map_smul, smul_eq_mul]
    have hint : chebyshevMomentCLM i
          ((Polynomial.Chebyshev.T ℝ m).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
        ∫ s, (Polynomial.Chebyshev.T ℝ m).eval s * (Polynomial.Chebyshev.T ℝ i).eval s
          ∂Polynomial.Chebyshev.measureT := by
      change ∫ s, ((Polynomial.Chebyshev.T ℝ m).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
            (Set.projIcc (-1) 1 (by norm_num) s) * (Polynomial.Chebyshev.T ℝ i).eval s
          ∂Polynomial.Chebyshev.measureT = _
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [TauCeti.ae_mem_Icc_measureT] with s hs
      rw [Set.projIcc_of_mem (by norm_num) hs, Polynomial.toContinuousMapOn_apply,
        Polynomial.toContinuousMap_apply]
    rw [hint, TauCeti.integral_eval_T_real_mul_eval_T_real_measureT_eq_ite]
    split_ifs with hmi
    · subst hmi; rfl
    · ring
  have hsingle : HasSum (fun m : ℕ ↦
      chebyshevMomentCLM i
        (a m • (Polynomial.Chebyshev.T ℝ m).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)))
      (a i * TauCeti.chebyshevTNormSq i) := by
    refine (hasSum_ite_eq i (a i * TauCeti.chebyshevTNormSq i)).congr_fun fun m ↦ ?_
    exact hterm m
  have heq : ∫ s, f s * (Polynomial.Chebyshev.T ℝ i).eval s ∂Polynomial.Chebyshev.measureT =
      a i * TauCeti.chebyshevTNormSq i := hRHS ▸ hmap.unique hsingle
  rw [chebyshevCoeff_def, heq]
  calc (chebyshevFactor i / Real.pi) * (a i * TauCeti.chebyshevTNormSq i)
      = a i * ((chebyshevFactor i / Real.pi) * TauCeti.chebyshevTNormSq i) := by ring
    _ = a i := by rw [chebyshevFactor_div_pi_mul_normSq, mul_one]

/-- Continuity extraction on $[-1, 1]$ for functions admitting a holomorphic extension to
`Complex.bernsteinEllipse ρ` ($\rho > 1$). -/
theorem continuousMap_of_differentiableOn_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ)
    {f : ℝ → ℝ} {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ t ∈ Set.Icc (-1 : ℝ) 1, F (t : ℂ) = (f t : ℂ)) :
    ∃ g : C(Set.Icc (-1 : ℝ) 1, ℝ),
      (∀ t (ht : t ∈ Set.Icc (-1 : ℝ) 1), f t = g ⟨t, ht⟩) ∧
        (∀ x : Set.Icc (-1 : ℝ) 1, F (x.1 : ℂ) = (g x : ℂ)) := by
  have hmaps : Set.MapsTo Complex.ofReal (Set.Icc (-1 : ℝ) 1) (Complex.bernsteinEllipse ρ) :=
    fun t ht ↦ Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨t, ht, rfl⟩
  have hcont_F : ContinuousOn (fun t : ℝ ↦ (F (t : ℂ)).re) (Set.Icc (-1 : ℝ) 1) :=
    Complex.continuous_re.continuousOn.comp
      (hF_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn hmaps) (Set.mapsTo_univ _ _)
  have hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1) :=
    hcont_F.congr fun t ht ↦ by dsimp only; rw [hF_ext t ht, Complex.ofReal_re]
  exact ⟨⟨_, continuousOn_iff_continuous_domRestrict.mp hf_cont⟩,
    fun _ _ ↦ rfl, fun x ↦ hF_ext x.1 x.2⟩

private lemma exists_inner_bernstein_bound {ρ : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ)) :
    ∃ r M : ℝ, 1 < r ∧ r < ρ ∧ DifferentiableOn ℂ F (Complex.bernsteinEllipse r) ∧
      ∀ w ∈ Complex.bernsteinEllipse r, ‖F w‖ ≤ M := by
  let r : ℝ := (1 + ρ) / 2
  have hr1 : 1 < r := by change 1 < (1 + ρ) / 2; linarith
  have hrρ : r < ρ := by change (1 + ρ) / 2 < ρ; linarith
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hsub : Complex.bernsteinEllipse r ⊆ Complex.bernsteinEllipse ρ := by
    rw [Complex.bernsteinEllipse_def, Complex.bernsteinEllipse_def]
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    exact ⟨z, ⟨(inv_strictAnti₀ hr0 hrρ).trans hz1, hz2.trans hrρ⟩, rfl⟩
  let K : Set ℂ := Complex.joukowsky '' (Metric.closedBall (0 : ℂ) r \ Metric.ball (0 : ℂ) r⁻¹)
  have hK_sub : K ⊆ Complex.bernsteinEllipse ρ := by
    rw [Complex.bernsteinEllipse_def]
    rintro _ ⟨z, ⟨hcb, hnb⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hcb
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hnb
    exact ⟨z, ⟨(inv_strictAnti₀ hr0 hrρ).trans_le hnb, hcb.trans_lt hrρ⟩, rfl⟩
  have h0_notMem : (0 : ℂ) ∉ Metric.closedBall (0 : ℂ) r \ Metric.ball (0 : ℂ) r⁻¹ := fun h0 ↦
    h0.2 (Metric.mem_ball_self (inv_pos.mpr hr0))
  have hK_comp : IsCompact K :=
    (IsCompact.diff (isCompact_closedBall (0 : ℂ) r) Metric.isOpen_ball).image_of_continuousOn
      (Complex.differentiableOn_joukowsky h0_notMem).continuousOn
  obtain ⟨M, hM⟩ := (hK_comp.image_of_continuousOn
    (continuous_norm.continuousOn.comp (hF_diff.continuousOn.mono hK_sub)
      (Set.mapsTo_univ _ _))).bddAbove
  refine ⟨r, M, hr1, hrρ, hF_diff.mono hsub, fun w hw ↦ ?_⟩
  rw [Complex.bernsteinEllipse_def] at hw
  rcases hw with ⟨z, ⟨hz1, hz2⟩, rfl⟩
  refine hM ⟨Complex.joukowsky z, ⟨z, ⟨?_, ?_⟩, rfl⟩, rfl⟩
  · rw [Metric.mem_closedBall, dist_zero_right]; exact hz2.le
  · rw [Metric.mem_ball, dist_zero_right, not_lt]; exact hz1.le

/-- **Bridge between integral Chebyshev coefficients and Bernstein-ellipse Laurent coefficients**:
if $f : \mathbb{R} \to \mathbb{R}$ extends holomorphically to $F$ on `Complex.bernsteinEllipse ρ`
($\rho > 1$), then `chebyshevCoeff f i = Polynomial.Chebyshev.bernsteinChebyshevCoeff F i`. -/
theorem chebyshevCoeff_eq_bernsteinChebyshevCoeff {ρ : ℝ} (hρ : 1 < ρ) {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ t ∈ Set.Icc (-1 : ℝ) 1, F (t : ℂ) = (f t : ℂ)) (i : ℕ) :
    chebyshevCoeff f i = Polynomial.Chebyshev.bernsteinChebyshevCoeff F i := by
  obtain ⟨g, hfg, hFg⟩ := continuousMap_of_differentiableOn_bernsteinEllipse hρ hF_diff hF_ext
  obtain ⟨r, M, hr1, -, hF_diff_r, hF_bound_r⟩ := exists_inner_bernstein_bound hρ hF_diff
  exact chebyshevCoeff_eq_of_hasSum hfg
    (Polynomial.Chebyshev.hasSum_bernsteinChebyshevCoeff hr1 g hF_diff_r hFg hF_bound_r) i

/-- Continuous-map variant of `chebyshevCoeff_eq_bernsteinChebyshevCoeff` via `Set.projIcc`. -/
theorem chebyshevCoeff_projIcc_eq_bernsteinChebyshevCoeff {ρ : ℝ} (hρ : 1 < ρ)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.1 : ℂ) = (f x : ℂ)) (i : ℕ) :
    chebyshevCoeff (fun s ↦ f (Set.projIcc (-1) 1 (by norm_num) s)) i =
      Polynomial.Chebyshev.bernsteinChebyshevCoeff F i :=
  chebyshevCoeff_eq_bernsteinChebyshevCoeff hρ hF_diff
    (fun t ht ↦ by rw [Set.projIcc_of_mem (by norm_num) ht]; exact hF_ext ⟨t, ht⟩) i

/-- **Bridge between truncated Chebyshev expansions and Bernstein-ellipse partial sums**: if
$f : \mathbb{R} \to \mathbb{R}$ extends holomorphically to $F$ on `Complex.bernsteinEllipse ρ`
($\rho > 1$), then
`chebyshevTruncated f k = Polynomial.Chebyshev.bernsteinChebyshevPartialSum F k`. -/
theorem chebyshevTruncated_eq_bernsteinChebyshevPartialSum {ρ : ℝ} (hρ : 1 < ρ) {f : ℝ → ℝ}
    {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ t ∈ Set.Icc (-1 : ℝ) 1, F (t : ℂ) = (f t : ℂ)) (k : ℕ) :
    chebyshevTruncated f k = Polynomial.Chebyshev.bernsteinChebyshevPartialSum F k := by
  rw [chebyshevTruncated_def, Polynomial.Chebyshev.bernsteinChebyshevPartialSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [chebyshevCoeff_eq_bernsteinChebyshevCoeff hρ hF_diff hF_ext i]

/-- Uniform convergence on $[-1, 1]$ of $\sum_{i=0}^\infty \gamma_i(f) T_i|_{[-1, 1]}$ when $f$
admits a holomorphic extension to `Complex.bernsteinEllipse ρ` ($\rho > 1$). -/
theorem hasSum_chebyshevCoeff {ρ : ℝ} (hρ : 1 < ρ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.1 : ℂ) = (f x : ℂ)) :
    HasSum (fun i : ℕ ↦
      chebyshevCoeff (fun s ↦ f (Set.projIcc (-1) 1 (by norm_num) s)) i •
        (Polynomial.Chebyshev.T ℝ i).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) f := by
  obtain ⟨r, M, hr1, -, hF_diff_r, hF_bound_r⟩ := exists_inner_bernstein_bound hρ hF_diff
  refine (Polynomial.Chebyshev.hasSum_bernsteinChebyshevCoeff hr1 f hF_diff_r hF_ext
    hF_bound_r).congr_fun fun i ↦ ?_
  rw [chebyshevCoeff_projIcc_eq_bernsteinChebyshevCoeff hρ f hF_diff hF_ext i]

/-! ### Section 2.1: Gauss--Chebyshev quadrature exactness and node-count selection -/

/-- Equal-weight $\nu$-point first-kind Gauss--Chebyshev quadrature rule
$Q_\nu^{\mathrm{GC}}(h) = \frac{\pi}{\nu} \sum_{j=0}^{\nu-1} h(\cos((2j + 1)\pi / (2\nu)))$. -/
noncomputable def gaussChebyshevQuad (ν : ℕ) (h : ℝ → ℝ) : ℝ :=
  (Real.pi / (ν : ℝ)) *
    ∑ j : Fin ν, h (Real.cos (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * (ν : ℝ))))

/-- Explicit finite-sum formula for `gaussChebyshevQuad`. -/
theorem gaussChebyshevQuad_def (ν : ℕ) (h : ℝ → ℝ) :
    gaussChebyshevQuad ν h =
      (Real.pi / (ν : ℝ)) *
        ∑ j : Fin ν, h (Real.cos (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * (ν : ℝ)))) := by rfl

/-- At $\nu = 0$ points, `gaussChebyshevQuad 0 h = 0`. -/
@[simp, grind =]
theorem gaussChebyshevQuad_zero_pts (h : ℝ → ℝ) : gaussChebyshevQuad 0 h = 0 := by
  simp [gaussChebyshevQuad_def]

/-- `gaussChebyshevQuad ν` vanishes on the zero function. -/
@[simp, grind =]
theorem gaussChebyshevQuad_zero_fun (ν : ℕ) : gaussChebyshevQuad ν (fun _ ↦ 0) = 0 := by
  simp [gaussChebyshevQuad_def]

/-- Identification of `gaussChebyshevQuad (n + 1)` with
`Polynomial.Chebyshev.chebyshevZeroNode n`. -/
theorem gaussChebyshevQuad_succ_eq_sum_chebyshevZeroNode (n : ℕ) (h : ℝ → ℝ) :
    gaussChebyshevQuad (n + 1) h =
      (Real.pi / (n + 1 : ℝ)) *
        ∑ j : Fin (n + 1), h (Polynomial.Chebyshev.chebyshevZeroNode n j) := by
  rw [gaussChebyshevQuad_def]; simp_rw [Polynomial.Chebyshev.chebyshevZeroNode_def]; push_cast; rfl

/-- **Gauss--Chebyshev quadrature exactness**: for $\nu \ge 1$ and $\deg(p) \le 2\nu - 1$,
`gaussChebyshevQuad ν` evaluates $\int p(s)\,\mathrm{d}\mu_T(s)$ exactly. -/
theorem gaussChebyshevQuad_eval_eq_integral {ν : ℕ} (hν : 1 ≤ ν) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * ν - 1) :
    gaussChebyshevQuad ν (fun s ↦ p.eval s) =
      ∫ s, p.eval s ∂Polynomial.Chebyshev.measureT := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hν
  rw [gaussChebyshevQuad_succ_eq_sum_chebyshevZeroNode,
    Polynomial.Chebyshev.integral_eval_eq_sum_chebyshevZeroNode n (by omega)]

/-- Projection identity $\langle f_K, \hat{T}_i \rangle_C = \langle f, \hat{T}_i \rangle_C$ for
all $i \le K$. -/
theorem chebyshevInner_chebyshevTruncated_orthonormalChebyshev (f : ℝ → ℝ) {i K : ℕ}
    (hiK : i ≤ K) :
    chebyshevInner (fun s ↦ (chebyshevTruncated f K).eval s)
      (fun s ↦ (orthonormalChebyshev i).eval s) =
      chebyshevInner f (fun s ↦ (orthonormalChebyshev i).eval s) := by
  have hi_mem : i ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hiK)
  have heval : ∀ s : ℝ,
      (chebyshevTruncated f K).eval s * (orthonormalChebyshev i).eval s =
        ∑ j ∈ Finset.range (K + 1),
          chebyshevInner f (fun t ↦ (orthonormalChebyshev j).eval t) *
            ((orthonormalChebyshev j).eval s * (orthonormalChebyshev i).eval s) := fun s ↦ by
    rw [chebyshevTruncated_eq_sum_orthonormalChebyshev, Polynomial.eval_finsetSum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc]
  rw [chebyshevInner_def]
  simp_rw [heval]
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦
    (Polynomial.Chebyshev.integrable_measureT (by fun_prop)).const_mul _]
  have hterm : ∀ j ∈ Finset.range (K + 1),
      ∫ s, chebyshevInner f (fun t ↦ (orthonormalChebyshev j).eval t) *
          ((orthonormalChebyshev j).eval s * (orthonormalChebyshev i).eval s)
        ∂Polynomial.Chebyshev.measureT =
        if j = i then chebyshevInner f (fun t ↦ (orthonormalChebyshev i).eval t) else 0 := by
    intro j _
    rw [MeasureTheory.integral_const_mul, ← chebyshevInner_def, chebyshevInner_orthonormalChebyshev]
    split_ifs with hji <;> [subst hji; skip] <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ _ (fun _ ↦ _)]
  simp [hi_mem]

/-- Orthogonality $\langle f - f_K, \hat{T}_i \rangle_C = 0$ for $i \le K$ and continuous $f$. -/
theorem chebyshevInner_sub_chebyshevTruncated_orthonormalChebyshev {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) {i K : ℕ} (hiK : i ≤ K) :
    chebyshevInner (fun s ↦ f s - (chebyshevTruncated f K).eval s)
      (fun s ↦ (orthonormalChebyshev i).eval s) = 0 := by
  have hint₁ : MeasureTheory.Integrable
      (fun s ↦ f s * (orthonormalChebyshev i).eval s) Polynomial.Chebyshev.measureT :=
    Polynomial.Chebyshev.integrable_measureT
      (hf.mul (by fun_prop : ContinuousOn (fun s ↦ (orthonormalChebyshev i).eval s) _))
  have hint₂ : MeasureTheory.Integrable
      (fun s ↦ (chebyshevTruncated f K).eval s * (orthonormalChebyshev i).eval s)
      Polynomial.Chebyshev.measureT :=
    Polynomial.Chebyshev.integrable_measureT (by fun_prop)
  rw [chebyshevInner_def]
  simp_rw [sub_mul]
  rw [MeasureTheory.integral_sub hint₁ hint₂, ← chebyshevInner_def, ← chebyshevInner_def,
    chebyshevInner_chebyshevTruncated_orthonormalChebyshev f hiK, sub_self]

/-- **Gauss--Chebyshev exactness on truncated Chebyshev expansions**: whenever $i \le k$,
$\nu \ge 1$, and $K + k \le 2\nu - 1$, $\nu$-point Gauss--Chebyshev quadrature evaluates
$\langle f_K, \hat{T}_i \rangle_C$ exactly. -/
theorem gaussChebyshevQuad_chebyshevTruncated_orthonormalChebyshev (f : ℝ → ℝ) {i k K ν : ℕ}
    (hik : i ≤ k) (hν : 1 ≤ ν) (hdeg : K + k ≤ 2 * ν - 1) :
    gaussChebyshevQuad ν (fun s ↦ (chebyshevTruncated f K).eval s * (orthonormalChebyshev i).eval s)
      = chebyshevInner (fun s ↦ (chebyshevTruncated f K).eval s)
          (fun s ↦ (orthonormalChebyshev i).eval s) := by
  let p : ℝ[X] := chebyshevTruncated f K * orthonormalChebyshev i
  have hp_deg : p.natDegree ≤ 2 * ν - 1 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have := natDegree_chebyshevTruncated_le f K
    have := natDegree_orthonormalChebyshev i
    omega
  simpa [p, chebyshevInner_def] using gaussChebyshevQuad_eval_eq_integral hν hp_deg

/-- Whenever $i \le k \le K$, $\nu \ge 1$, and $K + k \le 2\nu - 1$, $\nu$-point Gauss--Chebyshev
quadrature on $f_K$ equals $\langle f, \hat{T}_i \rangle_C$. -/
theorem gaussChebyshevQuad_chebyshevTruncated_eq_chebyshevInner (f : ℝ → ℝ) {i k K ν : ℕ}
    (hik : i ≤ k) (hkK : k ≤ K) (hν : 1 ≤ ν) (hdeg : K + k ≤ 2 * ν - 1) :
    gaussChebyshevQuad ν (fun s ↦ (chebyshevTruncated f K).eval s * (orthonormalChebyshev i).eval s)
      = chebyshevInner f (fun s ↦ (orthonormalChebyshev i).eval s) := by
  rw [gaussChebyshevQuad_chebyshevTruncated_orthonormalChebyshev f hik hν hdeg,
    chebyshevInner_chebyshevTruncated_orthonormalChebyshev f (hik.trans hkK)]

/-- Specialization to $K = 2k$: for $3k + 1 \le 2\nu$ and $i \le k$, $\nu$-point Gauss--Chebyshev
quadrature on $f_{2k}$ recovers $\langle f, \hat{T}_i \rangle_C$ exactly. -/
theorem gaussChebyshevQuad_chebyshevTruncated_two_mul (f : ℝ → ℝ) {i k ν : ℕ}
    (hik : i ≤ k) (hν_bound : 3 * k + 1 ≤ 2 * ν) :
    gaussChebyshevQuad ν
        (fun s ↦ (chebyshevTruncated f (2 * k)).eval s * (orthonormalChebyshev i).eval s) =
      chebyshevInner f (fun s ↦ (orthonormalChebyshev i).eval s) :=
  gaussChebyshevQuad_chebyshevTruncated_eq_chebyshevInner f hik (by omega) (by omega) (by omega)

/-- Practical quadrature-node choice $\nu = 4k$ ($k \ge 1$): $4k$-point Gauss--Chebyshev
quadrature on $f_{2k}$ computes $\langle f, \hat{T}_i \rangle_C$ exactly for all $i \le k$. -/
theorem gaussChebyshevQuad_four_mul_chebyshevTruncated_two_mul (f : ℝ → ℝ) {i k : ℕ}
    (hk : 1 ≤ k) (hik : i ≤ k) :
    gaussChebyshevQuad (4 * k)
        (fun s ↦ (chebyshevTruncated f (2 * k)).eval s * (orthonormalChebyshev i).eval s) =
      chebyshevInner f (fun s ↦ (orthonormalChebyshev i).eval s) :=
  gaussChebyshevQuad_chebyshevTruncated_two_mul f hik (by omega)

/-! ### Section 2.2: Theorem 2.1 uniform, coefficient, and weighted-$L^2$ truncation bounds -/

/-- **Pointwise Bernstein-ellipse Chebyshev truncation error**: if $f : \mathbb{R} \to \mathbb{R}$
extends holomorphically to $F$ bounded by $M$ on `Complex.bernsteinEllipse ρ` ($\rho > 1$), then
$|f(t) - f_k(t)| \le 2 M \rho^{-k} / (\rho - 1)$ for all $t \in [-1, 1]$. -/
theorem abs_sub_chebyshevTruncated_le {ρ M : ℝ} (hρ : 1 < ρ) {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ t ∈ Set.Icc (-1 : ℝ) 1, F (t : ℂ) = (f t : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |f t - (chebyshevTruncated f k).eval t| ≤ 2 * M * ρ ^ (-(k : ℤ)) / (ρ - 1) := by
  obtain ⟨g, hfg, hFg⟩ := continuousMap_of_differentiableOn_bernsteinEllipse hρ hF_diff hF_ext
  have hnorm :=
    Polynomial.Chebyshev.norm_sub_bernsteinChebyshevPartialSum_le hρ g hF_diff hFg hF_bound k
  let xt : Set.Icc (-1 : ℝ) 1 := ⟨t, ht⟩
  rw [hfg t ht, chebyshevTruncated_eq_bernsteinChebyshevPartialSum hρ hF_diff hF_ext k]
  calc |g xt - (Polynomial.Chebyshev.bernsteinChebyshevPartialSum F k).eval t|
      = ‖(g - (Polynomial.Chebyshev.bernsteinChebyshevPartialSum F k).toContinuousMapOn
          (Set.Icc (-1 : ℝ) 1)) xt‖ := by
        rw [Real.norm_eq_abs, ContinuousMap.sub_apply, Polynomial.toContinuousMapOn_apply,
          Polynomial.toContinuousMap_apply]
    _ ≤ ‖g - (Polynomial.Chebyshev.bernsteinChebyshevPartialSum F k).toContinuousMapOn
          (Set.Icc (-1 : ℝ) 1)‖ := ContinuousMap.norm_coe_le_norm _ xt
    _ ≤ 2 * M * ρ ^ (-(k : ℤ)) / (ρ - 1) := hnorm

/-- **Uniform Bernstein-ellipse Chebyshev truncation error**:
$\sup_{t \in [-1, 1]} |f(t) - f_k(t)| \le 2 M \rho^{-k} / (\rho - 1)$. -/
theorem sSup_abs_sub_chebyshevTruncated_le {ρ M : ℝ} (hρ : 1 < ρ) {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ t ∈ Set.Icc (-1 : ℝ) 1, F (t : ℂ) = (f t : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) (k : ℕ) :
    sSup ((fun t ↦ |f t - (chebyshevTruncated f k).eval t|) '' Set.Icc (-1 : ℝ) 1) ≤
      2 * M * ρ ^ (-(k : ℤ)) / (ρ - 1) := by
  refine csSup_le (Set.Nonempty.image _ ⟨0, by norm_num⟩) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact abs_sub_chebyshevTruncated_le hρ hF_diff hF_ext hF_bound k ht

/-- Zeroth Chebyshev coefficient bound $|\gamma_0(f)| \le M$ on `Complex.bernsteinEllipse ρ`. -/
theorem abs_chebyshevCoeff_zero_le {ρ M : ℝ} (hρ : 1 < ρ) {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ t ∈ Set.Icc (-1 : ℝ) 1, F (t : ℂ) = (f t : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) :
    |chebyshevCoeff f 0| ≤ M := by
  obtain ⟨g, -, hFg⟩ := continuousMap_of_differentiableOn_bernsteinEllipse hρ hF_diff hF_ext
  rw [chebyshevCoeff_eq_bernsteinChebyshevCoeff hρ hF_diff hF_ext 0]
  exact Polynomial.Chebyshev.abs_bernsteinChebyshevCoeff_zero_le hρ g hF_diff hFg hF_bound

/-- **Geometric Chebyshev coefficient decay**: $|\gamma_k(f)| \le 2 M \rho^{-k}$ for all
$k \in \mathbb{N}$ when $F$ is bounded by $M$ on `Complex.bernsteinEllipse ρ` ($\rho > 1$). -/
theorem abs_chebyshevCoeff_le {ρ M : ℝ} (hρ : 1 < ρ) {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ t ∈ Set.Icc (-1 : ℝ) 1, F (t : ℂ) = (f t : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) (k : ℕ) :
    |chebyshevCoeff f k| ≤ 2 * M * ρ ^ (-(k : ℤ)) := by
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hF_bound 0 (Complex.zero_mem_bernsteinEllipse hρ))
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    linarith [abs_chebyshevCoeff_zero_le hρ hF_diff hF_ext hF_bound]
  · obtain ⟨g, -, hFg⟩ := continuousMap_of_differentiableOn_bernsteinEllipse hρ hF_diff hF_ext
    rw [chebyshevCoeff_eq_bernsteinChebyshevCoeff hρ hF_diff hF_ext k]
    exact Polynomial.Chebyshev.abs_bernsteinChebyshevCoeff_le hρ g hF_diff hFg hF_bound
      (Nat.one_le_iff_ne_zero.mpr hk0)

/-- Parseval tail identity $\|f - f_k\|_C^2 = \frac{\pi}{2} \sum_{m=0}^\infty \gamma_{m+k+1}(f)^2$
for any function $f$ continuous on $[-1, 1]$. -/
private lemma chebyshevNorm_sq_sub_chebyshevTruncated_eq_tsum {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) (k : ℕ) :
    chebyshevNorm (fun t ↦ f t - (chebyshevTruncated f k).eval t) ^ 2 =
      ∑' m : ℕ, (Real.pi / 2) * (chebyshevCoeff f (m + (k + 1))) ^ 2 := by
  let r : ℝ → ℝ := fun t ↦ f t - (chebyshevTruncated f k).eval t
  have hr_cont : ContinuousOn r (Set.Icc (-1 : ℝ) 1) := hf.sub (by fun_prop)
  let r_ext : ℝ → ℝ := fun s ↦ r (Set.projIcc (-1) 1 (by norm_num) s)
  have hr_mem : MeasureTheory.MemLp r_ext 2 Polynomial.Chebyshev.measureT := by
    have hc : Continuous r_ext :=
      (continuousOn_iff_continuous_domRestrict.mp hr_cont).comp continuous_projIcc
    rw [MeasureTheory.memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
    exact Polynomial.Chebyshev.integrable_measureT (hc.pow 2).continuousOn
  let rLp : MeasureTheory.Lp ℝ 2 Polynomial.Chebyshev.measureT := hr_mem.toLp r_ext
  have hpars := TauCeti.tsum_norm_sq_integral_normalizedChebyshevT_mul_measureT rLp
  have hnorm_rLp : ‖rLp‖ ^ 2 = chebyshevNorm r ^ 2 := by
    rw [← real_inner_self_eq_norm_sq rLp, MeasureTheory.L2.inner_def, chebyshevNorm_sq]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hr_mem.coeFn_toLp, TauCeti.ae_mem_Icc_measureT] with s hs hIcc
    rw [hs]
    change r_ext s * r_ext s = r s ^ 2
    rw [← sq]
    dsimp [r_ext]
    rw [Set.projIcc_of_mem (by norm_num) hIcc]
  have hcoord : ∀ n : ℕ,
      ‖∫ s : ℝ, (algebraMap ℝ ℝ) (TauCeti.normalizedChebyshevT n s) * rLp s
          ∂Polynomial.Chebyshev.measureT‖ ^ 2 =
        if n ≤ k then 0 else (Real.pi / 2) * (chebyshevCoeff f n) ^ 2 := fun n ↦ by
    have hint_eq :
        ∫ s : ℝ, (algebraMap ℝ ℝ) (TauCeti.normalizedChebyshevT n s) * rLp s
            ∂Polynomial.Chebyshev.measureT =
          chebyshevInner r (fun s ↦ (orthonormalChebyshev n).eval s) := by
      rw [chebyshevInner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hr_mem.coeFn_toLp, TauCeti.ae_mem_Icc_measureT] with s hs hIcc
      rw [hs, Algebra.algebraMap_self, RingHom.id_apply,
        ← eval_orthonormalChebyshev_eq_normalizedChebyshevT]
      dsimp [r_ext]
      rw [Set.projIcc_of_mem (by norm_num) hIcc, mul_comm]
    rw [hint_eq, Real.norm_eq_abs, sq_abs]
    by_cases hnk : n ≤ k
    · rw [ite_eq_left hnk, chebyshevInner_sub_chebyshevTruncated_orthonormalChebyshev hf hnk,
        sq, zero_mul]
    · rw [ite_eq_right hnk]
      have hn_ne : n ≠ 0 := by omega
      have htrunc_orth :
          chebyshevInner (fun t ↦ (chebyshevTruncated f k).eval t)
            (fun s ↦ (orthonormalChebyshev n).eval s) = 0 := by
        have heval : ∀ s : ℝ,
            (chebyshevTruncated f k).eval s * (orthonormalChebyshev n).eval s =
              ∑ j ∈ Finset.range (k + 1),
                chebyshevInner f (fun t ↦ (orthonormalChebyshev j).eval t) *
                  ((orthonormalChebyshev j).eval s * (orthonormalChebyshev n).eval s) := fun s ↦ by
          rw [chebyshevTruncated_eq_sum_orthonormalChebyshev, Polynomial.eval_finsetSum,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc]
        rw [chebyshevInner_def]
        simp_rw [heval]
        rw [MeasureTheory.integral_finsetSum _ fun j _ ↦
          (Polynomial.Chebyshev.integrable_measureT (by fun_prop)).const_mul _]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjn : j ≠ n := by have := Finset.mem_range.mp hj; omega
        rw [MeasureTheory.integral_const_mul, ← chebyshevInner_def,
          chebyshevInner_orthonormalChebyshev, ite_eq_right hjn, mul_zero]
      have hr_inner :
          chebyshevInner r (fun s ↦ (orthonormalChebyshev n).eval s) =
            chebyshevInner f (fun s ↦ (orthonormalChebyshev n).eval s) := by
        have hint₁ : MeasureTheory.Integrable
            (fun s ↦ f s * (orthonormalChebyshev n).eval s) Polynomial.Chebyshev.measureT :=
          Polynomial.Chebyshev.integrable_measureT
            (hf.mul (by fun_prop : ContinuousOn (fun s ↦ (orthonormalChebyshev n).eval s) _))
        have hint₂ : MeasureTheory.Integrable
            (fun s ↦ (chebyshevTruncated f k).eval s * (orthonormalChebyshev n).eval s)
            Polynomial.Chebyshev.measureT :=
          Polynomial.Chebyshev.integrable_measureT (by fun_prop)
        dsimp [r]
        rw [chebyshevInner_def]
        simp_rw [sub_mul]
        rw [MeasureTheory.integral_sub hint₁ hint₂, ← chebyshevInner_def, ← chebyshevInner_def,
          htrunc_orth, sub_zero]
      rw [hr_inner, chebyshevInner_orthonormalChebyshev_right, mul_pow,
        Real.sq_sqrt (div_nonneg Real.pi_pos.le (chebyshevFactor_nonneg n)),
        chebyshevFactor_of_ne_zero hn_ne]
  have hsumm := (TauCeti.summable_norm_sq_integral_normalizedChebyshevT_mul_measureT rLp).congr
    hcoord
  have hshift := (hasSum_nat_add_iff' (k + 1)).mpr hsumm.hasSum
  have hfin_zero : ∑ i ∈ Finset.range (k + 1),
      (if i ≤ k then (0 : ℝ) else (Real.pi / 2) * (chebyshevCoeff f i) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    exact ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [hfin_zero, sub_zero] at hshift
  have hshift' : HasSum (fun m : ℕ ↦ (Real.pi / 2) * (chebyshevCoeff f (m + (k + 1))) ^ 2)
      (‖rLp‖ ^ 2) := by
    have htsum_eq :
        (∑' b : ℕ, if b ≤ k then (0 : ℝ) else (Real.pi / 2) * (chebyshevCoeff f b) ^ 2) =
          ‖rLp‖ ^ 2 := by
      rw [← hpars]
      exact (tsum_congr hcoord).symm
    rw [htsum_eq] at hshift
    exact hshift.congr_fun fun m ↦ (ite_eq_right (by omega : ¬ (m + (k + 1) ≤ k))).symm
  rw [← hnorm_rLp, hshift'.tsum_eq]

/-- Weighted Chebyshev $L^2$ truncation bound
$\|f - f_k\|_C \le \sqrt{2\pi / (\rho^2 - 1)}\, M \rho^{-k}$ for any function $f$ admitting a
holomorphic extension $F$ bounded by $M$ on `Complex.bernsteinEllipse ρ` ($\rho > 1$). -/
theorem chebyshevNorm_sub_chebyshevTruncated_le {ρ M : ℝ} (hρ : 1 < ρ) {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ t ∈ Set.Icc (-1 : ℝ) 1, F (t : ℂ) = (f t : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) (k : ℕ) :
    chebyshevNorm (fun t ↦ f t - (chebyshevTruncated f k).eval t) ≤
      Real.sqrt (2 * Real.pi / (ρ ^ 2 - 1)) * (M * ρ ^ (-(k : ℤ))) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρ2 : 0 < ρ ^ 2 - 1 := by nlinarith
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hF_bound 0 (Complex.zero_mem_bernsteinEllipse hρ))
  obtain ⟨g, hfg, -⟩ := continuousMap_of_differentiableOn_bernsteinEllipse hρ hF_diff hF_ext
  have hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_iff_continuous_domRestrict.mpr (g.continuous.congr fun x ↦ (hfg x.1 x.2).symm)
  let r2 : ℝ := (ρ ^ 2)⁻¹
  have hr2_nn : 0 ≤ r2 := by positivity
  have hr2_lt : r2 < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have hgeom := (hasSum_geometric_of_lt_one hr2_nn hr2_lt).mul_left
    (2 * Real.pi * M ^ 2 * r2 ^ (k + 1))
  have hterm_le : ∀ m : ℕ,
      (Real.pi / 2) * (chebyshevCoeff f (m + (k + 1))) ^ 2 ≤
        (2 * Real.pi * M ^ 2 * r2 ^ (k + 1)) * r2 ^ m := fun m ↦ by
    have habs := abs_chebyshevCoeff_le hρ hF_diff hF_ext hF_bound (m + (k + 1))
    have hsq : (chebyshevCoeff f (m + (k + 1))) ^ 2 ≤
        (2 * M * ρ ^ (-((m + (k + 1) : ℕ) : ℤ))) ^ 2 := by
      rw [← sq_abs (chebyshevCoeff f (m + (k + 1)))]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hpow : (Real.pi / 2) * (2 * M * ρ ^ (-((m + (k + 1) : ℕ) : ℤ))) ^ 2 =
        (2 * Real.pi * M ^ 2 * r2 ^ (k + 1)) * r2 ^ m := by
      dsimp [r2]
      have h1 : (ρ ^ (-(↑m + (↑k + (1 : ℤ))))) ^ 2 = ((ρ ^ 2) ^ (k + 1))⁻¹ * ((ρ ^ 2) ^ m)⁻¹ := by
        rw [zpow_neg, zpow_add₀ hρ0.ne', zpow_add₀ hρ0.ne', zpow_one, zpow_natCast, zpow_natCast,
          mul_inv, mul_inv, mul_pow, mul_pow, inv_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul,
          mul_comm m 2, mul_comm k 2, pow_mul, pow_mul, pow_succ (ρ ^ 2) k, mul_inv]
        ring
      calc (Real.pi / 2) * (2 * M * ρ ^ (-(↑m + (↑k + (1 : ℤ))))) ^ 2
          = (Real.pi / 2) * (4 * M ^ 2 * (ρ ^ (-(↑m + (↑k + (1 : ℤ))))) ^ 2) := by ring
        _ = (Real.pi / 2) * (4 * M ^ 2 * (((ρ ^ 2) ^ (k + 1))⁻¹ * ((ρ ^ 2) ^ m)⁻¹)) := by rw [h1]
        _ = 2 * Real.pi * M ^ 2 * (ρ ^ 2)⁻¹ ^ (k + 1) * (ρ ^ 2)⁻¹ ^ m := by
            simp_rw [inv_pow]; ring
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq hpow
  have hsq_le : chebyshevNorm (fun t ↦ f t - (chebyshevTruncated f k).eval t) ^ 2 ≤
      (2 * Real.pi / (ρ ^ 2 - 1)) * (M * ρ ^ (-(k : ℤ))) ^ 2 := by
    rw [chebyshevNorm_sq_sub_chebyshevTruncated_eq_tsum hf_cont k]
    have hsumm_lhs : Summable (fun m : ℕ ↦
        (Real.pi / 2) * (chebyshevCoeff f (m + (k + 1))) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hgeom.summable
    refine (hsumm_lhs.tsum_le_tsum hterm_le hgeom.summable).trans_eq ?_
    rw [hgeom.tsum_eq]
    dsimp [r2]
    have hk2 : (ρ ^ (-(k : ℤ))) ^ 2 = ((ρ ^ 2) ^ k)⁻¹ := by
      rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm k 2, pow_mul]
    rw [mul_pow, hk2, inv_pow, pow_succ (ρ ^ 2) k]
    have hρ_ne : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ0.ne'
    have hρ2_ne : ρ ^ 2 - 1 ≠ 0 := hρ2.ne'
    have hpk_ne : (ρ ^ 2) ^ k ≠ 0 := pow_ne_zero k hρ_ne
    field_simp
  have hrhs_nn : 0 ≤ M * ρ ^ (-(k : ℤ)) := mul_nonneg hM_nn (zpow_nonneg hρ0.le _)
  rw [← Real.sqrt_sq (chebyshevNorm_nonneg _)]
  calc Real.sqrt (chebyshevNorm (fun t ↦ f t - (chebyshevTruncated f k).eval t) ^ 2)
      ≤ Real.sqrt ((2 * Real.pi / (ρ ^ 2 - 1)) * (M * ρ ^ (-(k : ℤ))) ^ 2) :=
        Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (2 * Real.pi / (ρ ^ 2 - 1)) * (M * ρ ^ (-(k : ℤ))) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hrhs_nn]

end Papers.arxiv_1706_06610
