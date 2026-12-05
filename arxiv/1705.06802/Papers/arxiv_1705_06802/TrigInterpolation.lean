module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Berriochoa, A. Cachafeiro, J. M. García
   Amor, "About Nodal systems for Lagrange interpolation on the circle", arXiv:1705.06802 (v1),
   https://arxiv.org/abs/1705.06802. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1705_06802.SzegoInterval

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Trigonometric Lagrange Interpolation on `[0, 2π]` (Section 4)

Formalization of Section 4 (Theorems 6 and 7) of `arXiv:1705.06802v1`:
- `IsRealTrigPolyOfDegree`: real trigonometric polynomials of degree `≤ m` on `ℝ`.
- `symmetricTrigNodes`: the symmetric nodal system `{θ_j}_{j=1}^{2n}` on `[0, 2π]` given by
  `θ_j = arccos x_j ∈ (0, π)` and `θ_{n+j} = 2π - θ_{n-j+1}` for `j = 1, ..., n`.
- `theorem_6_symmetric_trig_interpolation`: Theorem 6, uniform convergence on
  `[0, 2π]` of trigonometric Lagrange interpolation of degree `≤ n` at `symmetricTrigNodes`.
- `theorem_7_para_orthogonal_trig_interpolation`: Theorem 7, uniform convergence
  on `[0, 2π]` of trigonometric Lagrange interpolation of degree `≤ ⌊n/2⌋` at the angular
  arguments `θ_j ∈ [0, 2π]` (`e^{i θ_j} = z_j`) of the zeros of `ω_n(z, τ)`.
-/

public section
noncomputable section

open Complex MeasureTheory Filter Polynomial
open scoped Real NNReal ENNReal Topology

namespace Papers.arxiv_1705_06802

/-! ### Real Trigonometric Polynomials and Real-Part Projection of Laurent Polynomials -/

/-- A function `τ : ℝ → ℝ` is a real trigonometric polynomial of degree `≤ m` if
`τ(θ) = a_0 + ∑_{k=1}^m (a_k cos(k θ) + b_k sin(k θ))` for real coefficients `a_k, b_k`. -/
def IsRealTrigPolyOfDegree (m : ℕ) (τ : ℝ → ℝ) : Prop :=
  ∃ a b : ℕ → ℝ, ∀ θ : ℝ,
    τ θ = a 0 + ∑ k ∈ Finset.Icc 1 m,
      (a k * Real.cos ((k : ℝ) * θ) + b k * Real.sin ((k : ℝ) * θ))

/-- Definitional unfolding of `IsRealTrigPolyOfDegree`. -/
theorem isRealTrigPolyOfDegree_def (m : ℕ) (τ : ℝ → ℝ) :
    IsRealTrigPolyOfDegree m τ ↔
      ∃ a b : ℕ → ℝ, ∀ θ : ℝ,
        τ θ = a 0 + ∑ k ∈ Finset.Icc 1 m,
          (a k * Real.cos ((k : ℝ) * θ) + b k * Real.sin ((k : ℝ) * θ)) :=
  Iff.rfl

private lemma isRealTrigPolyOfDegree_re_evalCircle {p q m : ℕ} (hp : p ≤ m) (hq : q ≤ m)
    {L : LaurentPolynomial ℂ} (hL : L ∈ laurentSpan p q) :
    IsRealTrigPolyOfDegree m (fun θ : ℝ ↦ (evalCircle L (Circle.exp θ)).re) := by
  have hLm : L ∈ laurentSpan m m := laurentSpan_mono hp hq hL
  refine ⟨fun k ↦ if k = 0 then (L.coeff 0).re else (L.coeff (k : ℤ) + L.coeff (-(k : ℤ))).re,
    fun k ↦ -((L.coeff (k : ℤ) - L.coeff (-(k : ℤ))).im), fun θ ↦ ?_⟩
  simp only [↓reduceIte]
  have hcoeff_T : ∀ (k j : ℤ),
      (LaurentPolynomial.T k : LaurentPolynomial ℂ).coeff j = if k = j then 1 else 0 :=
    fun k j ↦ by
      change (Finsupp.single k (1 : ℂ)) j = if k = j then 1 else 0
      exact Finsupp.single_apply
  have hL_sum : evalCircle L (Circle.exp θ) =
      ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), L.coeff j * (Circle.exp θ : ℂ) ^ j := by
    rw [laurentSpan_def] at hLm
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp [evalCircle_def])
      (fun y₁ y₂ _ _ ih1 ih2 ↦ by
        rw [evalCircle_add, ih1, ih2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change y₁.coeff j * (Circle.exp θ : ℂ) ^ j + y₂.coeff j * (Circle.exp θ : ℂ) ^ j =
          (y₁.coeff j + y₂.coeff j) * (Circle.exp θ : ℂ) ^ j
        ring)
      (fun c y _ ih ↦ by
        rw [LaurentPolynomial.smul_eq_C_mul, evalCircle_mul, evalCircle_C, ih, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← LaurentPolynomial.smul_eq_C_mul]
        change c * (y.coeff j * (Circle.exp θ : ℂ) ^ j) = (c * y.coeff j) * (Circle.exp θ : ℂ) ^ j
        ring) hLm
    rcases hy with ⟨k, hk, rfl⟩
    simp only [Finset.coe_Icc, Set.mem_Icc] at hk
    rw [evalCircle_T, Finset.sum_eq_single k]
    · simp [hcoeff_T]
    · intro j _ hjk
      simp [hcoeff_T, hjk.symm]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_Icc.mpr hk)
  have hsplit_int : ∀ (N : ℕ) (f : ℤ → ℂ),
      (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f j) =
        f 0 + ∑ k ∈ Finset.Icc 1 N, (f (k : ℤ) + f (-(k : ℤ))) := by
    intro N f
    induction N with
    | zero => simp
    | succ r ih =>
      have h1 : Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ) =
          insert (-((r + 1 : ℕ) : ℤ))
            (insert ((r + 1 : ℕ) : ℤ) (Finset.Icc (-(r : ℤ)) (r : ℤ))) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h2 : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
        ih, h2, Finset.sum_insert (by simp)]
      ring
  rw [hL_sum, hsplit_int m, Complex.add_re, Complex.re_sum]
  simp only [zpow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  simp only [show k ≠ 0 by omega, ↓reduceIte]
  have hp1 : ((Circle.exp θ : ℂ)) ^ (k : ℤ) = (Circle.exp θ : ℂ) ^ k := zpow_natCast _ _
  have hp2 : ((Circle.exp θ : ℂ)) ^ (-(k : ℤ)) = ((Circle.exp θ : ℂ) ^ k)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hp1, hp2]
  have hexp_k : (Circle.exp θ : ℂ) ^ k =
      (Real.cos ((k : ℝ) * θ) : ℂ) + (Real.sin ((k : ℝ) * θ) : ℂ) * Complex.I := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    have hmul : (k : ℂ) * (θ * Complex.I) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hinv_k : ((Circle.exp θ : ℂ) ^ k)⁻¹ =
      (Real.cos ((k : ℝ) * θ) : ℂ) - (Real.sin ((k : ℝ) * θ) : ℂ) * Complex.I := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    have hmul : -((k : ℂ) * ((θ : ℂ) * Complex.I)) =
        (((-((k : ℝ) * θ) : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [hinv_k, hexp_k]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im]
  ring

/-! ### Continuous Periodic Lifting from `[0, 2π]` to `Circle` -/

private def angleOfCircle (z : Circle) : ℝ :=
  let a := Complex.arg (z : ℂ)
  if 0 ≤ a then a else a + 2 * Real.pi

private lemma angleOfCircle_mem_Icc (z : Circle) :
    angleOfCircle z ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
  dsimp only [angleOfCircle]
  have hgt := Complex.neg_pi_lt_arg (z : ℂ)
  have hle := Complex.arg_le_pi (z : ℂ)
  split_ifs with h0
  · exact ⟨h0, hle.trans (by linarith [Real.pi_pos])⟩
  · push Not at h0
    exact ⟨by linarith, by linarith⟩

private lemma circle_exp_angleOfCircle (z : Circle) :
    Circle.exp (angleOfCircle z) = z := by
  refine Subtype.ext ?_
  dsimp only [angleOfCircle]
  have hexp_arg : Complex.exp ((Complex.arg (z : ℂ) : ℂ) * Complex.I) = (z : ℂ) := by
    have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  split_ifs with h0
  · rw [Circle.coe_exp]; exact hexp_arg
  · rw [Circle.coe_exp, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact hexp_arg

private lemma angleOfCircle_circle_exp {φ : ℝ} (h0 : 0 ≤ φ) (hlt : φ < 2 * Real.pi) :
    angleOfCircle (Circle.exp φ) = φ := by
  dsimp only [angleOfCircle]
  by_cases hpi : φ ≤ Real.pi
  · have harg : Complex.arg (Circle.exp φ : ℂ) = φ := by
      rw [Circle.coe_exp, Complex.arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨by linarith [Real.pi_pos], by linarith⟩
    rw [harg, ite_eq_left h0]
  · push Not at hpi
    have harg : Complex.arg (Circle.exp φ : ℂ) = φ - 2 * Real.pi := by
      have hexp : (Circle.exp φ : ℂ) = Complex.exp (((φ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
        simp only [Circle.coe_exp, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
        rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      rw [hexp, Complex.arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨by linarith, by linarith⟩
    rw [harg, ite_eq_right (by linarith)]
    ring

private lemma liftPeriodicToCircle_exists {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) (2 * Real.pi)))
    (hf_per : f 0 = f (2 * Real.pi))
    (hf_mod : IsLittleOHalf (periodModulus f)) :
    ∃ F : C(Circle, ℂ),
      (∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), F (Circle.exp φ) = (f φ : ℂ)) ∧
      IsLittleOHalf (circleModulus F) := by
  let F_fn : Circle → ℂ := fun z ↦ (f (angleOfCircle z) : ℂ)
  have hF_eval : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), F_fn (Circle.exp φ) = (f φ : ℂ) := by
    intro φ hφ
    dsimp [F_fn]
    rcases eq_or_lt_of_le hφ.2 with rfl | hlt
    · have hexp2pi : Circle.exp (2 * Real.pi) = Circle.exp 0 := by
        refine Subtype.ext ?_
        rw [Circle.coe_exp, Circle.coe_exp, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.exp_two_pi_mul_I, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      rw [hexp2pi, angleOfCircle_circle_exp le_rfl Real.two_pi_pos, hf_per]
    · rw [angleOfCircle_circle_exp hφ.1 hlt]
  have : CompactSpace (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have hquot : Topology.IsQuotientMap
      (fun p : Set.Icc (0 : ℝ) (2 * Real.pi) ↦ Circle.exp p.1) :=
    IsClosedMap.isQuotientMap
      (Circle.exp.continuous.comp continuous_subtype_val).isClosedMap
      (Circle.exp.continuous.comp continuous_subtype_val)
      (fun z ↦ ⟨⟨angleOfCircle z, angleOfCircle_mem_Icc z⟩, circle_exp_angleOfCircle z⟩)
  have hF_cont : Continuous F_fn := by
    rw [hquot.continuous_iff]
    have hcomp : (F_fn ∘ fun p : Set.Icc (0 : ℝ) (2 * Real.pi) ↦ Circle.exp p.1) =
        fun p : Set.Icc (0 : ℝ) (2 * Real.pi) ↦ (f p.1 : ℂ) := by
      ext p
      exact hF_eval p.1 p.2
    rw [hcomp]
    exact Complex.continuous_ofReal.comp hf_cont.domRestrict
  let F : C(Circle, ℂ) := ⟨F_fn, hF_cont⟩
  have hperiod_nonneg : ∀ u : ℝ, 0 ≤ periodModulus f u := by
    intro u
    by_cases hu : 0 < u
    · obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont.abs
      refine le_csSup ?_ ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, 0, ⟨le_rfl, Real.two_pi_pos.le⟩,
        by simpa using hu, by simp⟩
      refine ⟨2 * B₀, ?_⟩
      rintro _ ⟨θ₁, hθ₁, θ₂, hθ₂, _, rfl⟩
      have h1 := hB₀ θ₁ hθ₁
      have h2 := hB₀ θ₂ hθ₂
      rw [Real.norm_of_nonneg (abs_nonneg _)] at h1 h2
      calc |f θ₁ - f θ₂| ≤ |f θ₁| + |f θ₂| := abs_sub _ _
        _ ≤ B₀ + B₀ := add_le_add h1 h2
        _ = 2 * B₀ := by ring
    · rw [periodModulus_def]
      have hemp : {r : ℝ | ∃ θ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          ∃ θ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |θ₁ - θ₂| < u ∧ r = |f θ₁ - f θ₂|} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro θ₁ _ θ₂ _ hlt _
        linarith [abs_nonneg (θ₁ - θ₂)]
      rw [hemp, Real.sSup_empty]
  have hperiod_le : ∀ {u : ℝ}, 0 < u → ∀ {θ₁ θ₂ : ℝ},
      θ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) → θ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) →
      |θ₁ - θ₂| < u → |f θ₁ - f θ₂| ≤ periodModulus f u := by
    intro u hu θ₁ θ₂ hθ₁ hθ₂ hlt
    obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont.abs
    refine le_csSup ?_ ⟨θ₁, hθ₁, θ₂, hθ₂, hlt, rfl⟩
    refine ⟨2 * B₀, ?_⟩
    rintro _ ⟨a, ha, b, hb, _, rfl⟩
    have h1 := hB₀ a ha
    have h2 := hB₀ b hb
    rw [Real.norm_of_nonneg (abs_nonneg _)] at h1 h2
    calc |f a - f b| ≤ |f a| + |f b| := abs_sub _ _
      _ ≤ B₀ + B₀ := add_le_add h1 h2
      _ = 2 * B₀ := by ring
  have hF_mod_le : ∀ {δ : ℝ}, 0 < δ → δ < 2 →
      circleModulus F δ ≤ 2 * periodModulus f ((Real.pi / 2) * δ) := by
    intro δ hδ hδ2
    rw [circleModulus_def]
    refine csSup_le ?_ ?_
    · refine ⟨‖F 1 - F 1‖, 1, 1, ?_, rfl⟩
      simpa using hδ
    · rintro _ ⟨z₁, z₂, hdist, rfl⟩
      let w : Circle := z₂ * z₁⁻¹
      let α : ℝ := Complex.arg (w : ℂ)
      have hα_gt : -Real.pi < α := Complex.neg_pi_lt_arg (w : ℂ)
      have hα_le : α ≤ Real.pi := Complex.arg_le_pi (w : ℂ)
      have hw_exp : Circle.exp α = w := by
        refine Subtype.ext ?_
        have h := Complex.norm_mul_exp_arg_mul_I (w : ℂ)
        rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
        rw [Circle.coe_exp]
        exact h
      have hz₁w : z₁ * w = z₂ := by
        dsimp only [w]
        rw [mul_left_comm, mul_inv_cancel, mul_one]
      have hnorm_diff : ‖(z₁ : ℂ) - (z₂ : ℂ)‖ = 2 * |Real.sin (α / 2)| := by
        have hz₂ : (z₂ : ℂ) = (z₁ : ℂ) * (Circle.exp α : ℂ) := by
          rw [hw_exp, ← Circle.coe_mul]
          exact congrArg ((↑) : Circle → ℂ) hz₁w.symm
        have h1 : (z₁ : ℂ) - (z₂ : ℂ) = (z₁ : ℂ) * (1 - (Circle.exp α : ℂ)) := by
          rw [hz₂]; ring
        rw [h1, norm_mul, Circle.norm_coe, one_mul]
        have hsin_id : (1 : ℂ) - (Circle.exp α : ℂ) =
            -2 * Complex.I * (Circle.exp (α / 2) : ℂ) * (Real.sin (α / 2) : ℂ) := by
          have hs := circle_exp_pow_sub_inv 1 (α / 2)
          simp only [pow_one] at hs
          have heq1 : (Circle.exp (α / 2) : ℂ) * (Circle.exp (α / 2) : ℂ) = (Circle.exp α : ℂ) := by
            simp only [Circle.coe_exp, ← Complex.exp_add]
            congr 1
            rw [← add_mul, ← Complex.ofReal_add, add_halves]
          have heq2 : (Circle.exp (α / 2) : ℂ) * ((Circle.exp (α / 2) : ℂ))⁻¹ = 1 :=
            mul_inv_cancel₀ (Circle.exp (α / 2)).coe_ne_zero
          calc (1 : ℂ) - (Circle.exp α : ℂ)
              = (Circle.exp (α / 2) : ℂ) * ((Circle.exp (α / 2) : ℂ))⁻¹ -
                  (Circle.exp (α / 2) : ℂ) * (Circle.exp (α / 2) : ℂ) := by rw [heq1, heq2]
            _ = -(Circle.exp (α / 2) : ℂ) *
                  ((Circle.exp (α / 2) : ℂ) - ((Circle.exp (α / 2) : ℂ))⁻¹) := by ring
            _ = -2 * Complex.I * (Circle.exp (α / 2) : ℂ) * (Real.sin (α / 2) : ℂ) := by
                  rw [hs]; ring_nf
        rw [hsin_id, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I,
          mul_one, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hα_abs_le : |α| ≤ (Real.pi / 2) * ‖(z₁ : ℂ) - (z₂ : ℂ)‖ := by
        have hhalf_le : |α| / 2 ≤ Real.pi / 2 :=
          div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, hα_le⟩) (by norm_num)
        have hsin_ge := Real.mul_le_sin (abs_nonneg (α / 2)) (by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; exact hhalf_le)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin_ge
        have hsin_abs : |Real.sin (α / 2)| = Real.sin (|α| / 2) := by
          rcases le_total 0 α with hα0 | hα0
          · rw [abs_of_nonneg hα0,
              abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
          · rw [abs_of_nonpos hα0,
              abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)),
              neg_div, Real.sin_neg]
        rw [hnorm_diff, hsin_abs]
        have hpi_pos := Real.pi_pos
        calc |α| = Real.pi * ((2 / Real.pi) * (|α| / 2)) := by field_simp [hpi_pos.ne']
          _ ≤ Real.pi * Real.sin (|α| / 2) :=
              mul_le_mul_of_nonneg_left hsin_ge hpi_pos.le
          _ = (Real.pi / 2) * (2 * Real.sin (|α| / 2)) := by ring
      have hα_lt : |α| < (Real.pi / 2) * δ :=
        hα_abs_le.trans_lt (mul_lt_mul_of_pos_left hdist (by positivity))
      have hu_pos : 0 < (Real.pi / 2) * δ := by positivity
      let φ₁ := angleOfCircle z₁
      have hφ₁_mem := angleOfCircle_mem_Icc z₁
      have hz₂_exp : Circle.exp (φ₁ + α) = z₂ := by
        ext
        simp only [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add]
        have h1 : Complex.exp ((φ₁ : ℂ) * Complex.I) = (z₁ : ℂ) := by
          simpa [Circle.coe_exp] using congrArg ((↑) : Circle → ℂ) (circle_exp_angleOfCircle z₁)
        have h2 : Complex.exp ((α : ℂ) * Complex.I) = (w : ℂ) := by
          simpa [Circle.coe_exp] using congrArg ((↑) : Circle → ℂ) hw_exp
        rw [h1, h2, ← Circle.coe_mul]
        exact congrArg ((↑) : Circle → ℂ) hz₁w
      have hnorm_F : ‖F z₁ - F z₂‖ = |f φ₁ - (F z₂).re| := by
        dsimp [F, F_fn, φ₁]
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm_F]
      by_cases hlow : φ₁ + α < 0
      · have hshift_mem : φ₁ + α + 2 * Real.pi ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
          ⟨by linarith [hφ₁_mem.1], by linarith⟩
        have hexp_shift : Circle.exp (φ₁ + α + 2 * Real.pi) = z₂ := by
          rw [← hz₂_exp]
          ext
          simp only [Circle.coe_exp, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
          rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        have hFz₂ : (F z₂).re = f (φ₁ + α + 2 * Real.pi) := by
          rw [← hexp_shift]
          change (F_fn (Circle.exp (φ₁ + α + 2 * Real.pi))).re = _
          rw [hF_eval _ hshift_mem, Complex.ofReal_re]
        rw [hFz₂]
        have hd1 : |φ₁ - 0| < (Real.pi / 2) * δ := by
          rw [sub_zero, abs_of_nonneg hφ₁_mem.1]
          have hα_neg : α < 0 := by linarith [hφ₁_mem.1]
          rw [abs_of_neg hα_neg] at hα_lt
          linarith
        have hd2 : |2 * Real.pi - (φ₁ + α + 2 * Real.pi)| < (Real.pi / 2) * δ := by
          have heq : 2 * Real.pi - (φ₁ + α + 2 * Real.pi) = -(φ₁ + α) := by ring
          rw [heq, abs_of_pos (by linarith)]
          have hα_neg : α < 0 := by linarith [hφ₁_mem.1]
          rw [abs_of_neg hα_neg] at hα_lt
          linarith [hφ₁_mem.1]
        have hb1 := hperiod_le hu_pos hφ₁_mem ⟨le_rfl, Real.two_pi_pos.le⟩ hd1
        have hb2 := hperiod_le hu_pos ⟨Real.two_pi_pos.le, le_rfl⟩ hshift_mem hd2
        calc |f φ₁ - f (φ₁ + α + 2 * Real.pi)|
            ≤ |f φ₁ - f 0| + |f (2 * Real.pi) - f (φ₁ + α + 2 * Real.pi)| := by
              rw [hf_per]; exact abs_sub_le _ _ _
          _ ≤ periodModulus f ((Real.pi / 2) * δ) + periodModulus f ((Real.pi / 2) * δ) :=
              add_le_add hb1 hb2
          _ = 2 * periodModulus f ((Real.pi / 2) * δ) := by ring
      · by_cases hhigh : 2 * Real.pi < φ₁ + α
        · have hshift_mem : φ₁ + α - 2 * Real.pi ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
            ⟨by linarith, by linarith [hφ₁_mem.2]⟩
          have hexp_shift : Circle.exp (φ₁ + α - 2 * Real.pi) = z₂ := by
            rw [← hz₂_exp]
            ext
            simp only [Circle.coe_exp, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
            rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
          have hFz₂ : (F z₂).re = f (φ₁ + α - 2 * Real.pi) := by
            rw [← hexp_shift]
            change (F_fn (Circle.exp (φ₁ + α - 2 * Real.pi))).re = _
            rw [hF_eval _ hshift_mem, Complex.ofReal_re]
          rw [hFz₂]
          have hd1 : |φ₁ - 2 * Real.pi| < (Real.pi / 2) * δ := by
            rw [abs_of_nonpos (by linarith [hφ₁_mem.2])]
            have hα_pos : 0 < α := by linarith [hφ₁_mem.2]
            rw [abs_of_pos hα_pos] at hα_lt
            linarith
          have hd2 : |0 - (φ₁ + α - 2 * Real.pi)| < (Real.pi / 2) * δ := by
            rw [zero_sub, abs_neg, abs_of_pos (by linarith)]
            have hα_pos : 0 < α := by linarith [hφ₁_mem.2]
            rw [abs_of_pos hα_pos] at hα_lt
            linarith [hφ₁_mem.2]
          have hb1 := hperiod_le hu_pos hφ₁_mem ⟨Real.two_pi_pos.le, le_rfl⟩ hd1
          have hb2 := hperiod_le hu_pos ⟨le_rfl, Real.two_pi_pos.le⟩ hshift_mem hd2
          calc |f φ₁ - f (φ₁ + α - 2 * Real.pi)|
              ≤ |f φ₁ - f (2 * Real.pi)| + |f 0 - f (φ₁ + α - 2 * Real.pi)| := by
                rw [← hf_per]; exact abs_sub_le _ _ _
            _ ≤ periodModulus f ((Real.pi / 2) * δ) + periodModulus f ((Real.pi / 2) * δ) :=
                add_le_add hb1 hb2
            _ = 2 * periodModulus f ((Real.pi / 2) * δ) := by ring
        · push Not at hlow hhigh
          have hmem : φ₁ + α ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨hlow, hhigh⟩
          have hFz₂ : (F z₂).re = f (φ₁ + α) := by
            rw [← hz₂_exp]
            change (F_fn (Circle.exp (φ₁ + α))).re = _
            rw [hF_eval _ hmem, Complex.ofReal_re]
          rw [hFz₂]
          have hd : |φ₁ - (φ₁ + α)| < (Real.pi / 2) * δ := by
            have heq : φ₁ - (φ₁ + α) = -α := by ring
            rw [heq, abs_neg]; exact hα_lt
          have hb := hperiod_le hu_pos hφ₁_mem hmem hd
          linarith [hperiod_nonneg ((Real.pi / 2) * δ)]
  have hcircleMod_nonneg : ∀ δ : ℝ, 0 ≤ circleModulus F δ := by
    intro δ
    by_cases hδ : 0 < δ
    · obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hF_cont.norm.continuousOn
      refine le_csSup ?_ ⟨1, 1, by simpa using hδ, by simp⟩
      refine ⟨2 * B₀, ?_⟩
      rintro _ ⟨z₁, z₂, _, rfl⟩
      have h1 := hB₀ z₁ (Set.mem_univ _)
      have h2 := hB₀ z₂ (Set.mem_univ _)
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1 h2
      calc ‖F z₁ - F z₂‖ ≤ ‖F z₁‖ + ‖F z₂‖ := norm_sub_le _ _
        _ ≤ B₀ + B₀ := add_le_add h1 h2
        _ = 2 * B₀ := by ring
    · rw [circleModulus_def]
      have hemp :
          {r : ℝ | ∃ z₁ z₂ : Circle, ‖(z₁ : ℂ) - (z₂ : ℂ)‖ < δ ∧ r = ‖F z₁ - F z₂‖} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro z₁ z₂ hlt _
        linarith [norm_nonneg ((z₁ : ℂ) - (z₂ : ℂ))]
      rw [hemp, Real.sSup_empty]
  have hF_mod : IsLittleOHalf (circleModulus F) := by
    rw [IsLittleOHalf_iff, Asymptotics.isLittleO_iff] at hf_mod ⊢
    intro c hc
    have hc' : 0 < c / (2 * Real.sqrt (Real.pi / 2)) := by positivity
    obtain ⟨u₀, hu₀, hbound⟩ := Metric.mem_nhdsWithin_iff.mp (hf_mod hc')
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
    refine ⟨min 2 (u₀ / (Real.pi / 2)), lt_min (by norm_num) (by positivity), fun δ hδ ↦ ?_⟩
    have hδ1 : 0 < δ := Set.mem_Ioi.mp hδ.2
    have hδ_abs : |δ| < min 2 (u₀ / (Real.pi / 2)) := by
      simpa [Real.dist_eq] using hδ.1
    rw [abs_of_pos hδ1] at hδ_abs
    have hδ_lt2 : δ < 2 := lt_of_lt_of_le hδ_abs (min_le_left _ _)
    have hu_pos : 0 < (Real.pi / 2) * δ := by positivity
    have hu_lt : (Real.pi / 2) * δ < u₀ := by
      have h1 : δ < u₀ / (Real.pi / 2) := hδ_abs.trans_le (min_le_right _ _)
      have h2 := (lt_div_iff₀ (by positivity : 0 < Real.pi / 2)).mp h1
      linarith
    have hu_mem : (Real.pi / 2) * δ ∈ Metric.ball (0 : ℝ) u₀ ∩ Set.Ioi 0 := by
      refine ⟨?_, Set.mem_Ioi.mpr hu_pos⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu_pos]
      exact hu_lt
    have hb : ‖periodModulus f ((Real.pi / 2) * δ)‖ ≤
        c / (2 * Real.sqrt (Real.pi / 2)) * ‖((Real.pi / 2) * δ) ^ ((1 : ℝ) / 2)‖ :=
      hbound hu_mem
    rw [Real.norm_of_nonneg (hperiod_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _)] at hb
    have hsqrt_eq : ((Real.pi / 2) * δ) ^ ((1 : ℝ) / 2) =
        Real.sqrt (Real.pi / 2) * δ ^ ((1 : ℝ) / 2) := by
      rw [Real.mul_rpow (by positivity) hδ1.le, Real.sqrt_eq_rpow]
    rw [hsqrt_eq] at hb
    dsimp only [Set.mem_ofPred_eq]
    rw [Real.norm_of_nonneg (hcircleMod_nonneg δ),
      Real.norm_of_nonneg (Real.rpow_nonneg hδ1.le _)]
    have hmul : 2 * (c / (2 * Real.sqrt (Real.pi / 2)) *
        (Real.sqrt (Real.pi / 2) * δ ^ ((1 : ℝ) / 2))) = c * δ ^ ((1 : ℝ) / 2) := by
      have hs_ne : Real.sqrt (Real.pi / 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hs_ne]
    calc circleModulus F δ
        ≤ 2 * periodModulus f ((Real.pi / 2) * δ) := hF_mod_le hδ1 hδ_lt2
      _ ≤ 2 * (c / (2 * Real.sqrt (Real.pi / 2)) *
            (Real.sqrt (Real.pi / 2) * δ ^ ((1 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = c * δ ^ ((1 : ℝ) / 2) := hmul
  exact ⟨F, hF_eval, hF_mod⟩

/-! ### Theorem 6: Symmetric Trigonometric Nodal Systems on `[0, 2π]` -/

/-- The symmetric trigonometric nodal system `{θ_j}_{j=1}^{2n}` on `[0, 2π]` induced by
`x : Fin n → ℝ`: `θ_j = arccos(x_j) ∈ (0, π)` for `j < n`, and
`θ_{n+j} = 2π - θ_{n-1-j}` for `j < n`. -/
def symmetricTrigNodes {n : ℕ} (x : Fin n → ℝ) : Fin (n + n) → ℝ :=
  Fin.addCases (fun j : Fin n ↦ Real.arccos (x j))
    (fun j : Fin n ↦ 2 * Real.pi - Real.arccos (x ⟨n - 1 - j.1, by omega⟩))

private lemma symmetricTrigNodes_mem_Icc {n : ℕ} {x : Fin n → ℝ}
    (_hx : ∀ j : Fin n, x j ∈ Set.Ioo (-1 : ℝ) 1) (k : Fin (n + n)) :
    symmetricTrigNodes x k ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k
  · simp only [symmetricTrigNodes, Fin.addCases_left]
    exact ⟨Real.arccos_nonneg _, (Real.arccos_le_pi _).trans (by linarith [Real.pi_pos])⟩
  · simp only [symmetricTrigNodes, Fin.addCases_right]
    exact ⟨by linarith [Real.arccos_le_pi (x ⟨n - 1 - j.1, by omega⟩), Real.pi_pos],
      by linarith [Real.arccos_nonneg (x ⟨n - 1 - j.1, by omega⟩)]⟩

private lemma circle_exp_symmetricTrigNodes_eq {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ j : Fin n, x j ∈ Set.Ioo (-1 : ℝ) 1) (k : Fin (n + n)) :
    Circle.exp (symmetricTrigNodes x k) =
      pairedCircleNodes x hx
        (Fin.addCases (fun j ↦ Fin.castAdd n j)
          (fun j ↦ Fin.natAdd n ⟨n - 1 - j.1, by omega⟩) k) := by
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k
  · dsimp only [symmetricTrigNodes]
    rw [Fin.addCases_left, Fin.addCases_left, pairedCircleNodes_left]
    refine Subtype.ext (Complex.ext ?_ ?_)
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arccos (hx j).1.le (hx j).2.le,
        re_upperCircleLift (x j) ⟨(hx j).1.le, (hx j).2.le⟩]
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_arccos,
        im_upperCircleLift (x j) ⟨(hx j).1.le, (hx j).2.le⟩]
  · dsimp only [symmetricTrigNodes]
    rw [Fin.addCases_right, Fin.addCases_right, pairedCircleNodes_right]
    refine Subtype.ext (Complex.ext ?_ ?_)
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_two_pi_sub,
        Real.cos_arccos (hx _).1.le (hx _).2.le, Circle.coe_inv_eq_conj, Complex.conj_re,
        re_upperCircleLift (x ⟨n - 1 - j.1, by omega⟩)
          ⟨(hx ⟨n - 1 - j.1, by omega⟩).1.le, (hx ⟨n - 1 - j.1, by omega⟩).2.le⟩]
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_two_pi_sub, Real.sin_arccos,
        Circle.coe_inv_eq_conj, Complex.conj_im,
        im_upperCircleLift (x ⟨n - 1 - j.1, by omega⟩)
          ⟨(hx ⟨n - 1 - j.1, by omega⟩).1.le, (hx ⟨n - 1 - j.1, by omega⟩).2.le⟩]

private def fallbackTrigParaOrthogNodes {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (τ : Circle) (m : ℕ) : Fin m → Circle :=
  if hm : 1 ≤ m then
    Classical.choose (exists_paraOrthogPoly_nodes hsupp hm τ)
  else
    rotatedRootsOfUnity 1 m

private lemma fallbackTrigParaOrthogNodes_injective {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (τ : Circle) {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (fallbackTrigParaOrthogNodes hsupp τ m) := by
  dsimp only [fallbackTrigParaOrthogNodes]
  rw [dite_eq_left hm]
  exact (Classical.choose_spec (exists_paraOrthogPoly_nodes hsupp hm τ)).1

private lemma fallbackTrigParaOrthogNodes_roots {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (τ : Circle) {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    (paraOrthogPoly μ m τ).eval (fallbackTrigParaOrthogNodes hsupp τ m j : ℂ) = 0 := by
  dsimp only [fallbackTrigParaOrthogNodes]
  rw [dite_eq_left hm]
  have hsplit := (Classical.choose_spec (exists_paraOrthogPoly_nodes hsupp hm τ)).2
  conv_lhs => arg 2; rw [hsplit]
  rw [eval_mul, nodalPoly_def, eval_prod, mul_eq_zero]
  right
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [eval_sub, eval_X, eval_C, sub_self])

/-- **Theorem 6**: let `f` be a real continuous `2π`-periodic function on
`[0, 2π]` with modulus of continuity `λ(f, δ) = o(δ^{1/2})`, let `dμ(x) = w(x) dx` be a Borel
measure on `[-1, 1]` such that `g(x) = w(x) √(1 - x^2)` is positive on `[-1, 1]` and analytic on
an open neighborhood of `[-1, 1]`, and let `{θ_j}_{j=1}^{2n}` be the symmetric nodal system
`θ_j = arccos x_j` (`0 < θ_j < π`), `θ_{n+j} = 2π - θ_{n-j+1}` induced by the zeros
`{x_j}_{j=1}^n` of `P_n(x)`. Then there exist real trigonometric polynomials `τ_n(θ)` of degree
`≤ n` satisfying `τ_n(θ_j) = f(θ_j)` for `j = 1, ..., 2n` and converging uniformly to `f(θ)` on
`[0, 2π]`. -/
theorem theorem_6_symmetric_trig_interpolation
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) (2 * Real.pi)))
    (hf_per : f 0 = f (2 * Real.pi))
    (hf_mod : IsLittleOHalf (periodModulus f))
    {g : ℝ → ℝ} (hsz : IsAnalyticPositiveSzegoWeight g)
    {P₁ : ℕ → ℝ[X]} (hP₁ : IsIntervalMOPS g (fun _ ↦ 1) P₁)
    (x_nodes : ∀ n : ℕ, Fin n → ℝ)
    (hx_inj : ∀ n : ℕ, 1 ≤ n → Function.Injective (x_nodes n))
    (hx_mem : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin n, x_nodes n j ∈ Set.Ioo (-1 : ℝ) 1)
    (hx_roots : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin n, (P₁ n).eval (x_nodes n j) = 0) :
    ∃ τ : ℕ → ℝ → ℝ,
      (∀ n : ℕ, 1 ≤ n → IsRealTrigPolyOfDegree n (τ n)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ k : Fin (n + n),
        τ n (symmetricTrigNodes (x_nodes n) k) = f (symmetricTrigNodes (x_nodes n) k)) ∧
      Tendsto (fun n : ℕ ↦
        sSup ((fun θ : ℝ ↦ |τ n θ - f θ|) '' Set.Icc (0 : ℝ) (2 * Real.pi)))
        atTop (nhds 0) := by
  let ν := szegoCircleMeasure g
  have hsz_nu : IsSzegoAnalyticNonvanishing ν := isSzegoAnalyticNonvanishing_szegoCircleMeasure hsz
  have hfin : IsFiniteMeasure ν := isFiniteMeasure_of_isSzegoAnalyticNonvanishing hsz_nu
  have hsupp : ν.support.Infinite := infinite_support_of_isSzegoAnalyticNonvanishing hsz_nu
  obtain ⟨F, hF_eval, hF_mod⟩ := liftPeriodicToCircle_exists hf_cont hf_per hf_mod
  let z_sys : ∀ m : ℕ, Fin m → Circle := fun m ↦
    if hm : 2 ≤ m ∧ m % 2 = 0 then
      fun idx ↦ pairedCircleNodes (x_nodes (m / 2)) (hx_mem (m / 2) (by omega))
        (Fin.cast (by omega) idx)
    else fallbackTrigParaOrthogNodes hsupp 1 m
  have hz_sys_even : ∀ {n : ℕ} (hn : 1 ≤ n),
      z_sys (n + n) = pairedCircleNodes (x_nodes n) (hx_mem n hn) := by
    intro n hn
    have hcond : 2 ≤ n + n ∧ (n + n) % 2 = 0 := ⟨by omega, by omega⟩
    dsimp only [z_sys]
    rw [dite_eq_left hcond]
    have h1 : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkeq : k = n),
        (fun idx : Fin (n + n) ↦ pairedCircleNodes (x_nodes k) (hx_mem k hk1)
          (Fin.cast (by omega) idx)) =
        pairedCircleNodes (x_nodes n) (hx_mem n hn) := by
      rintro k hk1 rfl; rfl
    exact h1 ((n + n) / 2) (by omega) (by omega)
  have hz_inj_all : ∀ m : ℕ, 1 ≤ m → Function.Injective (z_sys m) := by
    intro m hm
    by_cases hcond : 2 ≤ m ∧ m % 2 = 0
    · dsimp only [z_sys]
      rw [dite_eq_left hcond]
      exact (pairedCircleNodes_injective (hx_inj (m / 2) (by omega))
        (hx_mem (m / 2) (by omega))).comp (Fin.cast_injective _)
    · dsimp only [z_sys]
      rw [dite_eq_right hcond]
      exact fallbackTrigParaOrthogNodes_injective hsupp 1 hm
  have hz_roots_all : ∀ m : ℕ, 1 ≤ m → ∀ j : Fin m,
      (paraOrthogPoly ν m 1).eval (z_sys m j : ℂ) = 0 := by
    intro m hm j
    by_cases hcond : 2 ≤ m ∧ m % 2 = 0
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + n := ⟨m / 2, by omega⟩
      have hn1 : 1 ≤ n := by omega
      rw [hz_sys_even hn1]
      have hid := szego_identity_mu1 hsz hP₁ n
        (pairedCircleNodes (x_nodes n) (hx_mem n hn1) j)
      have hre_eq : (pairedCircleNodes (x_nodes n) (hx_mem n hn1) j : ℂ).re =
          x_nodes n (Fin.addCases (fun i ↦ i) (fun i ↦ i) j) := by
        refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
        · rw [pairedCircleNodes_left, Fin.addCases_left,
            re_upperCircleLift (x_nodes n i) ⟨(hx_mem n hn1 i).1.le, (hx_mem n hn1 i).2.le⟩]
        · rw [pairedCircleNodes_right, Fin.addCases_right, Circle.coe_inv_eq_conj,
            Complex.conj_re,
            re_upperCircleLift (x_nodes n i) ⟨(hx_mem n hn1 i).1.le, (hx_mem n hn1 i).2.le⟩]
      rw [hre_eq, hx_roots n hn1, Complex.ofReal_zero] at hid
      have hden_ne : (1 / ((2 : ℂ) ^ n * (1 + (opucPhi ν (2 * n)).eval 0) *
          (pairedCircleNodes (x_nodes n) (hx_mem n hn1) j : ℂ) ^ n)) ≠ 0 := by
        refine one_div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_)
          (pow_ne_zero _ (Circle.coe_ne_zero _)))
        have hb := (opucPhi_szego_eval_zero_bounds hsz (2 * n)).1
        intro h0
        have hre0 := congrArg Complex.re h0
        rw [Complex.add_re, Complex.one_re, Complex.zero_re] at hre0
        linarith
      rw [show 2 * n = n + n by omega] at hid hden_ne
      exact (mul_eq_zero.mp hid.symm).resolve_left hden_ne
    · dsimp only [z_sys]
      rw [dite_eq_right hcond]
      exact fallbackTrigParaOrthogNodes_roots hsupp 1 hm j
  let p : ℕ → ℕ := fun m ↦ m / 2
  let q : ℕ → ℕ := fun m ↦ m - 1 - m / 2
  have hpq : ∀ m ≥ 2, p m + q m = m - 1 := fun _ _ ↦ by dsimp [p, q]; omega
  have hpr : Tendsto (fun m : ℕ ↦ (p m : ℝ) / ((m : ℝ) - 1)) atTop (nhds (1 / 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨Nat.ceil (2 / ε) + 3, fun m hm ↦ ?_⟩
    have hm3 : 3 ≤ m := (Nat.le_add_left 3 _).trans hm
    have hm_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      linarith
    have hpm_bounds : (m : ℝ) - 1 ≤ 2 * (p m : ℝ) ∧ 2 * (p m : ℝ) ≤ (m : ℝ) := by
      have hdiv := Nat.div_add_mod m 2
      dsimp [p]
      have hcast : ((2 * (m / 2) + m % 2 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hdiv
      push_cast at hcast
      have hmod_le : ((m % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show m % 2 ≤ 1 by omega)
      have hmod_nonneg : (0 : ℝ) ≤ ((m % 2 : ℕ) : ℝ) := Nat.cast_nonneg (m % 2)
      constructor <;> linarith
    have habs : |(p m : ℝ) / ((m : ℝ) - 1) - 1 / 2| ≤ 1 / (2 * ((m : ℝ) - 1)) := by
      have heq : (p m : ℝ) / ((m : ℝ) - 1) - 1 / 2 =
          (2 * (p m : ℝ) - ((m : ℝ) - 1)) / (2 * ((m : ℝ) - 1)) := by
        field_simp [hm_pos.ne']
      rw [heq, abs_div, abs_of_pos (by positivity : 0 < 2 * ((m : ℝ) - 1))]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [abs_le]
      constructor <;> linarith
    have hm_large : 2 / ε ≤ (m : ℝ) - 1 := by
      have h1 : Nat.ceil (2 / ε) ≤ m - 3 := by omega
      have h2 : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
      have h2' : (Nat.ceil (2 / ε) : ℝ) ≤ ((m - 3 : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((m - 3 : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm3]
        push_cast
        linarith
      linarith
    have hlt : 1 / (2 * ((m : ℝ) - 1)) < ε := by
      have hmul : 2 ≤ ((m : ℝ) - 1) * ε := (div_le_iff₀ hε).mp hm_large
      rw [div_lt_iff₀ (by positivity)]
      linarith
    rw [Real.dist_eq]
    exact habs.trans_lt hlt
  have hconv := corollary_1_para_orthogonal_convergence F hF_mod p q hpq
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hpr
    hsz_nu 1 z_sys hz_inj_all hz_roots_all
  let L_seq : ∀ n : ℕ, LaurentPolynomial ℂ := fun n ↦
    if hn : 1 ≤ n then
      laurentLagrangeInterp n (pairedCircleNodes (x_nodes n) (hx_mem n hn))
        (fun j ↦ F (pairedCircleNodes (x_nodes n) (hx_mem n hn) j))
    else 0
  refine ⟨fun n θ ↦ (evalCircle (L_seq n) (Circle.exp θ)).re, fun n hn ↦ ?_, fun n hn k ↦ ?_, ?_⟩
  · dsimp only [L_seq]
    rw [dite_eq_left hn]
    have hmem := laurentLagrangeInterp_mem_laurentSpan (p := n) (q := n - 1) (by omega)
      (pairedCircleNodes_injective (hx_inj n hn) (hx_mem n hn))
      (fun j ↦ F (pairedCircleNodes (x_nodes n) (hx_mem n hn) j))
    exact isRealTrigPolyOfDegree_re_evalCircle le_rfl (by omega) hmem
  · dsimp only [L_seq]
    rw [dite_eq_left hn]
    have hexp_k := circle_exp_symmetricTrigNodes_eq (hx_mem n hn) k
    have heval_node := evalCircle_laurentLagrangeInterp_node (n := n + n) n
      (pairedCircleNodes_injective (hx_inj n hn) (hx_mem n hn))
      (fun j ↦ F (pairedCircleNodes (x_nodes n) (hx_mem n hn) j))
      (Fin.addCases (fun j ↦ Fin.castAdd n j)
        (fun j ↦ Fin.natAdd n ⟨n - 1 - j.1, by omega⟩) k)
    rw [hexp_k, heval_node, ← hexp_k,
      hF_eval _ (symmetricTrigNodes_mem_Icc (hx_mem n hn) k), Complex.ofReal_re]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hconv (ε / 2) (half_pos hε)
    refine ⟨max 1 N₀, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn
    have h2n_ge : N₀ ≤ n + n := ((le_max_right 1 N₀).trans hn).trans (by omega)
    have hcirc : ∀ ζ : Circle, ‖evalCircle (L_seq n) ζ - F ζ‖ < ε / 2 := by
      intro ζ
      have h1 := hN₀ (n + n) h2n_ge ζ
      have hp2n : p (n + n) = n := by dsimp [p]; omega
      rw [hz_sys_even hn1, hp2n] at h1
      dsimp only [L_seq]
      rw [dite_eq_left hn1]
      exact h1
    have hsup_le : sSup ((fun θ : ℝ ↦ |(evalCircle (L_seq n) (Circle.exp θ)).re - f θ|) ''
        Set.Icc (0 : ℝ) (2 * Real.pi)) ≤ ε / 2 := by
      refine csSup_le ?_ ?_
      · exact ⟨|(evalCircle (L_seq n) (Circle.exp 0)).re - f 0|, 0,
          ⟨le_rfl, Real.two_pi_pos.le⟩, rfl⟩
      · rintro _ ⟨θ, hθ, rfl⟩
        have h1 := (hcirc (Circle.exp θ)).le
        rw [hF_eval θ hθ] at h1
        have hre_diff : |(evalCircle (L_seq n) (Circle.exp θ)).re - f θ| ≤
            ‖evalCircle (L_seq n) (Circle.exp θ) - (f θ : ℂ)‖ := by
          have hsub : (evalCircle (L_seq n) (Circle.exp θ)).re - f θ =
              (evalCircle (L_seq n) (Circle.exp θ) - (f θ : ℂ)).re := by
            simp [Complex.sub_re]
          rw [hsub]
          exact Complex.abs_re_le_norm _
        exact hre_diff.trans h1
    have hsup_nonneg : 0 ≤ sSup ((fun θ : ℝ ↦
        |(evalCircle (L_seq n) (Circle.exp θ)).re - f θ|) ''
        Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      le_csSup_of_le (by
        have hL_cont : Continuous (fun ζ : Circle ↦ (evalCircle (L_seq n) ζ).re) :=
          Complex.continuous_re.comp (continuous_evalCircle (L_seq n))
        obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (((hL_cont.comp Circle.exp.continuous).continuousOn.sub hf_cont).abs)
        refine ⟨B₀, ?_⟩
        rintro _ ⟨θ, hθ, rfl⟩
        have hb := hB₀ θ hθ
        rwa [Real.norm_of_nonneg (abs_nonneg _)] at hb)
        ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, rfl⟩ (abs_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
    linarith

/-! ### Theorem 7: Trigonometric Interpolation at Para-Orthogonal Arguments -/

/-- **Theorem 7**: let `ν` be a Szegő-class measure on `Circle` whose Szegő
function extends analytically across `Circle` without zeros on the closed unit disk, let
`{z_j}_{j=1}^n` be the distinct zeros of the para-orthogonal polynomial
`ω_n(z, τ) = φ_n(z) + τ φ_n^*(z)` (`|τ| = 1`), and let `θ_j ∈ [0, 2π]` satisfy
`e^{i θ_j} = z_j` for `j = 1, ..., n`. For any real continuous `2π`-periodic function `f` on
`[0, 2π]` with modulus of continuity `λ(f, δ) = o(δ^{1/2})`, there exist real trigonometric
polynomials `τ_{⌊n/2⌋}(θ)` of degree `≤ ⌊n/2⌋` satisfying `τ_{⌊n/2⌋}(θ_j) = f(θ_j)` for
`j = 1, ..., n` and converging uniformly to `f(θ)` on `[0, 2π]`. -/
theorem theorem_7_para_orthogonal_trig_interpolation
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) (2 * Real.pi)))
    (hf_per : f 0 = f (2 * Real.pi))
    (hf_mod : IsLittleOHalf (periodModulus f))
    {ν : Measure Circle} (hsz : IsSzegoAnalyticNonvanishing ν) (τ₀ : Circle)
    (z_nodes : ∀ n : ℕ, Fin n → Circle)
    (hz_inj : ∀ n : ℕ, 1 ≤ n → Function.Injective (z_nodes n))
    (hz_roots : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin n,
      (paraOrthogPoly ν n τ₀).eval (z_nodes n j : ℂ) = 0)
    (θ_nodes : ∀ n : ℕ, Fin n → ℝ)
    (hθ_mem : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin n, θ_nodes n j ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
    (hθ_exp : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin n, Circle.exp (θ_nodes n j) = z_nodes n j) :
    ∃ τ : ℕ → ℝ → ℝ,
      (∀ n : ℕ, 1 ≤ n → IsRealTrigPolyOfDegree (n / 2) (τ n)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ j : Fin n, τ n (θ_nodes n j) = f (θ_nodes n j)) ∧
      Tendsto (fun n : ℕ ↦
        sSup ((fun θ : ℝ ↦ |τ n θ - f θ|) '' Set.Icc (0 : ℝ) (2 * Real.pi)))
        atTop (nhds 0) := by
  obtain ⟨F, hF_eval, hF_mod⟩ := liftPeriodicToCircle_exists hf_cont hf_per hf_mod
  let p : ℕ → ℕ := fun n ↦ n / 2
  let q : ℕ → ℕ := fun n ↦ n - 1 - n / 2
  have hpq : ∀ n ≥ 2, p n + q n = n - 1 := fun _ _ ↦ by dsimp [p, q]; omega
  have hpr : Tendsto (fun n : ℕ ↦ (p n : ℝ) / ((n : ℝ) - 1)) atTop (nhds (1 / 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨Nat.ceil (2 / ε) + 3, fun n hn ↦ ?_⟩
    have hn3 : 3 ≤ n := (Nat.le_add_left 3 _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    have hpn_bounds : (n : ℝ) - 1 ≤ 2 * (p n : ℝ) ∧ 2 * (p n : ℝ) ≤ (n : ℝ) := by
      have hdiv := Nat.div_add_mod n 2
      dsimp [p]
      have hcast : ((2 * (n / 2) + n % 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
      push_cast at hcast
      have hmod_le : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show n % 2 ≤ 1 by omega)
      have hmod_nonneg : (0 : ℝ) ≤ ((n % 2 : ℕ) : ℝ) := Nat.cast_nonneg (n % 2)
      constructor <;> linarith
    have habs : |(p n : ℝ) / ((n : ℝ) - 1) - 1 / 2| ≤ 1 / (2 * ((n : ℝ) - 1)) := by
      have heq : (p n : ℝ) / ((n : ℝ) - 1) - 1 / 2 =
          (2 * (p n : ℝ) - ((n : ℝ) - 1)) / (2 * ((n : ℝ) - 1)) := by
        field_simp [hn_pos.ne']
      rw [heq, abs_div, abs_of_pos (by positivity : 0 < 2 * ((n : ℝ) - 1))]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [abs_le]
      constructor <;> linarith
    have hn_large : 2 / ε ≤ (n : ℝ) - 1 := by
      have h1 : Nat.ceil (2 / ε) ≤ n - 3 := by omega
      have h2 : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
      have h2' : (Nat.ceil (2 / ε) : ℝ) ≤ ((n - 3 : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((n - 3 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn3]
        push_cast
        linarith
      linarith
    have hlt : 1 / (2 * ((n : ℝ) - 1)) < ε := by
      have hmul : 2 ≤ ((n : ℝ) - 1) * ε := (div_le_iff₀ hε).mp hn_large
      rw [div_lt_iff₀ (by positivity)]
      linarith
    rw [Real.dist_eq]
    exact habs.trans_lt hlt
  have hconv := corollary_1_para_orthogonal_convergence F hF_mod p q hpq
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hpr
    hsz τ₀ z_nodes hz_inj hz_roots
  let L_seq : ∀ n : ℕ, LaurentPolynomial ℂ := fun n ↦
    laurentLagrangeInterp (p n) (z_nodes n) (fun j ↦ F (z_nodes n j))
  refine ⟨fun n θ ↦ (evalCircle (L_seq n) (Circle.exp θ)).re, fun n hn ↦ ?_, fun n hn j ↦ ?_, ?_⟩
  · have hmem := laurentLagrangeInterp_mem_laurentSpan (p := n / 2) (q := n - 1 - n / 2)
      (by omega)
      (hz_inj n hn) (fun j ↦ F (z_nodes n j))
    exact isRealTrigPolyOfDegree_re_evalCircle (by omega) (by omega) hmem
  · dsimp [L_seq]
    rw [hθ_exp n hn j,
      evalCircle_laurentLagrangeInterp_node (p n) (hz_inj n hn) (fun i ↦ F (z_nodes n i)) j,
      ← hθ_exp n hn j, hF_eval _ (hθ_mem n hn j), Complex.ofReal_re]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hconv (ε / 2) (half_pos hε)
    refine ⟨max 1 N₀, fun n hn ↦ ?_⟩
    have hn_ge : N₀ ≤ n := (le_max_right 1 N₀).trans hn
    have hsup_le : sSup ((fun θ : ℝ ↦ |(evalCircle (L_seq n) (Circle.exp θ)).re - f θ|) ''
        Set.Icc (0 : ℝ) (2 * Real.pi)) ≤ ε / 2 := by
      refine csSup_le ?_ ?_
      · exact ⟨|(evalCircle (L_seq n) (Circle.exp 0)).re - f 0|, 0,
          ⟨le_rfl, Real.two_pi_pos.le⟩, rfl⟩
      · rintro _ ⟨θ, hθ, rfl⟩
        have h1 := (hN₀ n hn_ge (Circle.exp θ)).le
        rw [hF_eval θ hθ] at h1
        have hre_diff : |(evalCircle (L_seq n) (Circle.exp θ)).re - f θ| ≤
            ‖evalCircle (L_seq n) (Circle.exp θ) - (f θ : ℂ)‖ := by
          have hsub : (evalCircle (L_seq n) (Circle.exp θ)).re - f θ =
              (evalCircle (L_seq n) (Circle.exp θ) - (f θ : ℂ)).re := by
            simp [Complex.sub_re]
          rw [hsub]
          exact Complex.abs_re_le_norm _
        exact hre_diff.trans h1
    have hsup_nonneg : 0 ≤ sSup ((fun θ : ℝ ↦
        |(evalCircle (L_seq n) (Circle.exp θ)).re - f θ|) ''
        Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      le_csSup_of_le (by
        have hL_cont : Continuous (fun ζ : Circle ↦ (evalCircle (L_seq n) ζ).re) :=
          Complex.continuous_re.comp (continuous_evalCircle (L_seq n))
        obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (((hL_cont.comp Circle.exp.continuous).continuousOn.sub hf_cont).abs)
        refine ⟨B₀, ?_⟩
        rintro _ ⟨θ, hθ, rfl⟩
        have hb := hB₀ θ hθ
        rwa [Real.norm_of_nonneg (abs_nonneg _)] at hb)
        ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, rfl⟩ (abs_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
    linarith

end Papers.arxiv_1705_06802
