module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Léka, "Rearrangements and
   Leibniz-type rules of mean oscillations", arXiv:1708.09263 (v1),
   https://arxiv.org/abs/1708.09263. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Leibniz Seminorms, Mean Oscillations, and First-Order Differential Calculus

This module formalizes under standard Lean axioms the algebraic and Hilbert-space infrastructure
underlying Zoltán Léka's paper *Rearrangements and Leibniz-type rules of mean oscillations*
(`arXiv:1708.09263v1`):

1. **Leibniz seminorms** on unital normed real algebras (`IsLeibnizSeminorm`), vanishing on the
   multiplicative identity (hence on all scalar multiples of `1`) and satisfying the sharp product
   bound `L (a * b) ≤ ‖b‖ * L a + ‖a‖ * L b`.
2. **Expected values and mean oscillations** (`meanVal`, `meanOsc`) on measure spaces, together with
   the symmetric algebraic identity `mul_sub_mul_eq_half_add_mul_sub` and the resulting product
   measure and iterated integral decompositions for `∫ (fg - (fg)_Ω) h dμ` over probability spaces.
3. **First-order differential calculus on `L²(Ω, μ)`**: the orthogonal mean-oscillation projection
   `meanOscL2`, the left and right `L^∞(Ω, μ)` bimodule actions `leftMulL2` and `rightMulL2` on
   `L²(Ω × Ω, μ ⊗ μ)`, the first-order derivation `diffCalcDeriv` given almost everywhere by
   `(∂f)(x, y) = f(x) - f(y)`, the exact Leibniz rule `diffCalcDeriv_lpTopMul`, the variance
   identities `norm_meanOscL2_sq` and `norm_diffCalcDeriv_sq`, and the explicit integral formula
   `coeFn_adjoint_diffCalcDeriv` for the Hilbert-space adjoint `(diffCalcDeriv μ)†`.

## Main declarations

* `Papers.arxiv_1708_09263.IsLeibnizSeminorm`: predicate characterizing Leibniz seminorms on a
  unital normed `ℝ`-algebra.
* `Papers.arxiv_1708_09263.meanVal`, `Papers.arxiv_1708_09263.meanOsc`: expected value `f_Ω`
  and pointwise mean oscillation `f - f_Ω`.
* `Papers.arxiv_1708_09263.mul_sub_mul_eq_half_add_mul_sub`: symmetric pointwise decomposition of
  `f(x)g(x) - f(y)g(y)`.
* `Papers.arxiv_1708_09263.neg_integral_meanOsc_mul_eq_half_iterated_of_memLp_top`,
  `Papers.arxiv_1708_09263.neg_integral_meanOsc_mul_eq_half_iterated_of_integrable_mul`:
  iterated integral decompositions of `∫ (fg - (fg)_Ω) h dμ` on probability spaces.
* `Papers.arxiv_1708_09263.meanOscL2`: continuous linear projection `f ↦ f - f_Ω` on `L²(Ω, μ)`.
* `Papers.arxiv_1708_09263.leftMulL2`, `Papers.arxiv_1708_09263.rightMulL2`: left and right
  `L^∞(Ω, μ)` bimodule multiplications on `L²(Ω × Ω, μ ⊗ μ)`.
* `Papers.arxiv_1708_09263.diffCalcDeriv`: first-order derivation
  `∂ : L²(Ω, μ) → L²(Ω × Ω, μ ⊗ μ)` satisfying `(∂f)(x, y) = f(x) - f(y)` almost everywhere.
* `Papers.arxiv_1708_09263.diffCalcDeriv_lpTopMul`: exact Leibniz rule `∂(fg) = f(∂g) + (∂f)g`
  for `f, g ∈ L^∞(Ω, μ)`.
* `Papers.arxiv_1708_09263.coeFn_adjoint_diffCalcDeriv`: almost-everywhere formula
  `(∂* F)(y) = ∫ (F(y, x) - F(x, y)) dμ(x)` for the Hilbert-space adjoint.
* `Papers.arxiv_1708_09263.adjoint_diffCalcDeriv_apply_self`: positive-semidefinite identity
  `∂* ∂f = 2 • (f - f_Ω)` in `L²(Ω, μ)`.
* `Papers.arxiv_1708_09263.coeFn_neg_adjoint_diffCalcDeriv_leftMulL2`,
  `Papers.arxiv_1708_09263.coeFn_neg_adjoint_diffCalcDeriv_rightMulL2`: exact integral formulas
  for `-∂*(f ∂g)` and `-∂*((∂f) g)`.

## Source correspondence

* Section 1 (p. 2, lines 87–88): definition of Leibniz seminorms (`IsLeibnizSeminorm`).
* Section 1 (p. 2, line 135): expected value `f_Ω` (`meanVal`) and mean oscillation `f - f_Ω`
  (`meanOsc`).
* Section 4, Equation (4.1) and proof of Theorem 4.1 (p. 7, lines 420–430):
  `mul_sub_mul_eq_half_add_mul_sub` and the product-measure / iterated-integral identities.
* Section 4, Remark 4.2 (p. 8, lines 440–460): `leftMulL2`, `rightMulL2`, `diffCalcDeriv`,
  `diffCalcDeriv_lpTopMul`, `norm_meanOscL2_sq`, `norm_diffCalcDeriv_sq`,
  `coeFn_adjoint_diffCalcDeriv`, `adjoint_diffCalcDeriv_apply_self`,
  `two_smul_meanOscL2_lpTopMul`, `coeFn_neg_adjoint_diffCalcDeriv_leftMulL2`, and
  `coeFn_neg_adjoint_diffCalcDeriv_rightMulL2`.

## Formalization notes

* In Section 4, Remark 4.2 (p. 8, lines 453–454), the preprint writes `-2(f - f_Ω) = ∂* ∂f` and
  `-2(fg - (fg)_Ω) = ∂*(f ∂g) + ∂*((∂f)g)`. Because `⟪∂* ∂f, f⟫ = ‖∂f‖² = 2 ‖f - f_Ω‖² ≥ 0` and
  `∫_Ω (f(y) - f(x)) dμ(x) = f(y) - f_Ω`, the operator `∂* ∂` is positive semidefinite and the
  exact coefficient is `+2` (`adjoint_diffCalcDeriv_apply_self` and `two_smul_meanOscL2_lpTopMul`),
  whereas the displayed integral formulas for `-∂*(f ∂g)` and `-∂*((∂f)g)` on lines 456 and 458
  hold verbatim as stated (`coeFn_neg_adjoint_diffCalcDeriv_leftMulL2` and
  `coeFn_neg_adjoint_diffCalcDeriv_rightMulL2`). The declaration
  `adjoint_diffCalcDeriv_apply_self_ne_neg_two_smul` witnesses on `([0, 1], dx)` with
  `f₀ = 1_{[0, 1/2]}` that `∂* ∂f₀ ≠ -2(f₀ - (f₀)_Ω)`.
* For the same reason (`∫_Ω (u(x) - u(y)) dμ(x) = u_Ω - u(y) = -(u(y) - u_Ω)`), the unnumbered
  display in the proof of Theorem 4.1 (p. 7, line 430; and identically in the proof of Theorem 4.3,
  p. 8, line 481) equates `∫_Ω (fg - (fg)_Ω) h dμ` with
  `∬ (f(x)g(x) - f(y)g(y)) h(y) dμ(x) dμ(y)`, which equals `-∫_Ω (fg - (fg)_Ω) h dμ`
  (`neg_integral_meanOsc_mul_eq_prod_of_memLp_top`, witnessed nonzero on `([0, 1], dx)` by
  `integral_meanOsc_mul_ne_prod_unnegated`). Replacing the dual witness `h` by `-h` leaves both
  `‖-h‖_{r'} = 1` and `(-h)* = h*` unchanged, so Theorem 4.1 and Theorem 4.3 are unaffected.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_1708_09263

/-! ### 1. Leibniz seminorms on unital normed algebras -/

section LeibnizSeminorm

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- A real seminorm `L` on a unital normed `ℝ`-algebra `A` is a *Leibniz seminorm* if `L 1 = 0`
and `L (a * b) ≤ ‖b‖ * L a + ‖a‖ * L b` for all `a, b : A`. -/
def IsLeibnizSeminorm (L : Seminorm ℝ A) : Prop :=
  L 1 = 0 ∧ ∀ a b : A, L (a * b) ≤ ‖b‖ * L a + ‖a‖ * L b

/-- Definitional unfolding of `IsLeibnizSeminorm`. -/
theorem isLeibnizSeminorm_def (L : Seminorm ℝ A) :
    IsLeibnizSeminorm L ↔ L 1 = 0 ∧ ∀ a b : A, L (a * b) ≤ ‖b‖ * L a + ‖a‖ * L b := by
  rfl

/-- Characterization of `IsLeibnizSeminorm` by unit vanishing and the product inequality. -/
@[simp, grind =]
theorem isLeibnizSeminorm_iff {L : Seminorm ℝ A} :
    IsLeibnizSeminorm L ↔ L 1 = 0 ∧ ∀ a b : A, L (a * b) ≤ ‖b‖ * L a + ‖a‖ * L b := by
  rfl

namespace IsLeibnizSeminorm

/-- The zero seminorm on a unital normed `ℝ`-algebra is a Leibniz seminorm. -/
theorem zero : IsLeibnizSeminorm (0 : Seminorm ℝ A) := by
  simp [IsLeibnizSeminorm]

/-- Nonnegative scalar multiples of a Leibniz seminorm are Leibniz seminorms. -/
theorem nnreal_smul {L : Seminorm ℝ A} (hL : IsLeibnizSeminorm L) (c : ℝ≥0) :
    IsLeibnizSeminorm (c • L) := by
  refine ⟨by simp [hL.1], fun a b ↦ ?_⟩
  simp only [smul_apply, NNReal.smul_def, smul_eq_mul]
  calc
    (c : ℝ) * L (a * b) ≤ (c : ℝ) * (‖b‖ * L a + ‖a‖ * L b) := by
      gcongr
      exact hL.2 a b
    _ = ‖b‖ * ((c : ℝ) * L a) + ‖a‖ * ((c : ℝ) * L b) := by ring

/-- A Leibniz seminorm vanishes on the multiplicative identity `1`. -/
theorem apply_one {L : Seminorm ℝ A} (hL : IsLeibnizSeminorm L) : L 1 = 0 :=
  hL.1

/-- A Leibniz seminorm satisfies the sharp product inequality
`L (a * b) ≤ ‖b‖ * L a + ‖a‖ * L b`. -/
theorem apply_mul_le {L : Seminorm ℝ A} (hL : IsLeibnizSeminorm L) (a b : A) :
    L (a * b) ≤ ‖b‖ * L a + ‖a‖ * L b :=
  hL.2 a b

/-- A Leibniz seminorm vanishes on real scalar multiples of `1`. -/
theorem apply_smul_one {L : Seminorm ℝ A} (hL : IsLeibnizSeminorm L) (c : ℝ) :
    L (c • (1 : A)) = 0 := by
  rw [map_smul_eq_mul, hL.apply_one, mul_zero]

/-- A Leibniz seminorm vanishes on scalar elements `algebraMap ℝ A c`. -/
theorem apply_algebraMap {L : Seminorm ℝ A} (hL : IsLeibnizSeminorm L) (c : ℝ) :
    L (algebraMap ℝ A c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, hL.apply_smul_one]

/-- A Leibniz seminorm vanishes on natural-number casts `(n : A)`. -/
theorem apply_natCast {L : Seminorm ℝ A} (hL : IsLeibnizSeminorm L) (n : ℕ) :
    L (n : A) = 0 := by
  rw [← map_natCast (algebraMap ℝ A) n, hL.apply_algebraMap]

/-- A Leibniz seminorm vanishes on integer casts `(z : A)`. -/
theorem apply_intCast {L : Seminorm ℝ A} (hL : IsLeibnizSeminorm L) (z : ℤ) :
    L (z : A) = 0 := by
  rw [← map_intCast (algebraMap ℝ A) z, hL.apply_algebraMap]

/-- A Leibniz seminorm is invariant under adding scalar multiples of the identity. -/
theorem apply_add_algebraMap {L : Seminorm ℝ A} (hL : IsLeibnizSeminorm L) (a : A) (c : ℝ) :
    L (a + algebraMap ℝ A c) = L a := by
  apply le_antisymm
  · exact (map_add_le_add L a (algebraMap ℝ A c)).trans (by simp [hL.apply_algebraMap])
  · calc
      L a = L (a + algebraMap ℝ A c - algebraMap ℝ A c) := by simp
      _ ≤ L (a + algebraMap ℝ A c) + L (algebraMap ℝ A c) := map_sub_le_add L _ _
      _ = L (a + algebraMap ℝ A c) := by simp [hL.apply_algebraMap]

/-- A Leibniz seminorm is invariant under subtracting scalar multiples of the identity. -/
theorem apply_sub_algebraMap {L : Seminorm ℝ A} (hL : IsLeibnizSeminorm L) (a : A) (c : ℝ) :
    L (a - algebraMap ℝ A c) = L a := by
  rw [sub_eq_add_neg, ← map_neg (algebraMap ℝ A) c, hL.apply_add_algebraMap]

end IsLeibnizSeminorm

end LeibnizSeminorm

/-! ### 2. Expected value, mean oscillation, and integral decompositions -/

/-- Symmetric pointwise decomposition of the difference of products `f(x)g(x) - f(y)g(y)` into
sums and differences of `f` and `g`. -/
theorem mul_sub_mul_eq_half_add_mul_sub {Ω : Type*} (f g : Ω → ℝ) (x y : Ω) :
    f x * g x - f y * g y =
      (1 / 2 : ℝ) * (f x + f y) * (g x - g y) + (1 / 2 : ℝ) * (f x - f y) * (g x + g y) := by
  ring

section MeanOscillation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Expected value (integral) `f_Ω = ∫ ω, f ω ∂μ` of a real-valued function with respect to a
measure `μ`. -/
noncomputable def meanVal (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ ω, f ω ∂μ

/-- Definitional unfolding of `meanVal`. -/
theorem meanVal_def (μ : Measure Ω) (f : Ω → ℝ) : meanVal μ f = ∫ ω, f ω ∂μ := by
  rfl

/-- Almost-everywhere equal functions have equal `meanVal`. -/
theorem meanVal_congr_ae {μ : Measure Ω} {f g : Ω → ℝ} (h : f =ᵐ[μ] g) :
    meanVal μ f = meanVal μ g := by
  exact integral_congr_ae h

/-- The expected value of the zero function is zero. -/
@[simp]
theorem meanVal_zero (μ : Measure Ω) : meanVal μ 0 = 0 := by
  exact integral_zero Ω ℝ

/-- On a probability space, the expected value of a constant function `fun _ ↦ c` is `c`. -/
@[simp]
theorem meanVal_const (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ) :
    meanVal μ (fun _ ↦ c) = c := by
  simp [meanVal]

/-- Compatibility of `meanVal` with negation. -/
theorem meanVal_neg (μ : Measure Ω) (f : Ω → ℝ) : meanVal μ (-f) = -meanVal μ f := by
  exact integral_neg f

/-- Linearity of `meanVal` with respect to addition of integrable functions. -/
theorem meanVal_add {μ : Measure Ω} {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    meanVal μ (f + g) = meanVal μ f + meanVal μ g := by
  exact integral_add hf hg

/-- Linearity of `meanVal` with respect to subtraction of integrable functions. -/
theorem meanVal_sub {μ : Measure Ω} {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    meanVal μ (f - g) = meanVal μ f - meanVal μ g := by
  exact integral_sub hf hg

/-- Homogeneity of `meanVal` with respect to scalar multiplication. -/
theorem meanVal_smul (μ : Measure Ω) (c : ℝ) (f : Ω → ℝ) :
    meanVal μ (c • f) = c * meanVal μ f := by
  exact integral_smul c f

/-- Pointwise mean oscillation `(f - f_Ω)(ω) = f ω - meanVal μ f` around the integral `meanVal μ f`.
-/
noncomputable def meanOsc (μ : Measure Ω) (f : Ω → ℝ) : Ω → ℝ :=
  fun ω ↦ f ω - meanVal μ f

/-- Definitional unfolding of `meanOsc`. -/
theorem meanOsc_def (μ : Measure Ω) (f : Ω → ℝ) :
    meanOsc μ f = fun ω ↦ f ω - meanVal μ f := by
  rfl

/-- Pointwise evaluation of `meanOsc`. -/
@[simp, grind =]
theorem meanOsc_apply (μ : Measure Ω) (f : Ω → ℝ) (ω : Ω) :
    meanOsc μ f ω = f ω - meanVal μ f := by
  rfl

/-- Almost-everywhere equal functions have almost-everywhere equal mean oscillations. -/
theorem meanOsc_congr_ae {μ : Measure Ω} {f g : Ω → ℝ} (h : f =ᵐ[μ] g) :
    meanOsc μ f =ᵐ[μ] meanOsc μ g := by
  have hm : meanVal μ f = meanVal μ g := meanVal_congr_ae h
  filter_upwards [h] with ω hω
  simp [hω, hm]

/-- The mean oscillation of the zero function is identically zero. -/
@[simp]
theorem meanOsc_zero (μ : Measure Ω) : meanOsc μ 0 = 0 := by
  ext ω
  simp

/-- On a probability space, the mean oscillation of any constant function is identically zero. -/
@[simp]
theorem meanOsc_const (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ) :
    meanOsc μ (fun _ ↦ c) = 0 := by
  ext ω
  simp

/-- Pairwise differences eliminate the constant shift `meanVal μ f`. -/
theorem meanOsc_sub_meanOsc (μ : Measure Ω) (f : Ω → ℝ) (x y : Ω) :
    meanOsc μ f x - meanOsc μ f y = f x - f y := by
  simp [sub_sub_sub_cancel_right]

/-- On a finite measure space, the mean oscillation of an integrable function is integrable. -/
theorem Integrable.meanOsc {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) : Integrable (meanOsc μ f) μ := by
  exact hf.sub (integrable_const (meanVal μ f))

/-- On a finite measure space, `MemLp` is preserved under taking mean oscillations. -/
theorem MemLp.meanOsc {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} {p : ℝ≥0∞}
    (hf : MemLp f p μ) : MemLp (meanOsc μ f) p μ := by
  exact hf.sub (memLp_const (meanVal μ f))

/-- On a probability space, every integrable function has mean-zero mean oscillation. -/
theorem integral_meanOsc_eq_zero {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) : ∫ ω, meanOsc μ f ω ∂μ = 0 := by
  rw [meanOsc_def, integral_sub hf (integrable_const _)]
  simp [meanVal]

/-- Additivity of `meanOsc` on integrable functions. -/
theorem meanOsc_add {μ : Measure Ω} {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    meanOsc μ (f + g) = meanOsc μ f + meanOsc μ g := by
  ext ω
  simp only [Pi.add_apply, meanOsc_apply, meanVal_add hf hg]
  ring

/-- Compatibility of `meanOsc` with subtraction of integrable functions. -/
theorem meanOsc_sub {μ : Measure Ω} {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    meanOsc μ (f - g) = meanOsc μ f - meanOsc μ g := by
  ext ω
  simp only [Pi.sub_apply, meanOsc_apply, meanVal_sub hf hg]
  ring

/-- Homogeneity of `meanOsc` under scalar multiplication. -/
theorem meanOsc_smul (μ : Measure Ω) (c : ℝ) (f : Ω → ℝ) :
    meanOsc μ (c • f) = c • meanOsc μ f := by
  ext ω
  simp [meanVal_smul, mul_sub]

/-- Subtracting a constant leaves `meanOsc` unchanged for integrable functions on a probability
space. -/
theorem meanOsc_sub_const {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (c : ℝ) :
    meanOsc μ (fun ω ↦ f ω - c) = meanOsc μ f := by
  change meanOsc μ (f - fun _ ↦ c) = meanOsc μ f
  rw [meanOsc_sub hf (integrable_const c), meanOsc_const, sub_zero]

/-- Idempotence of `meanOsc` on integrable functions over a probability space. -/
theorem meanOsc_idem {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) : meanOsc μ (meanOsc μ f) = meanOsc μ f :=
  meanOsc_sub_const hf (meanVal μ f)

/-! #### Product-measure and iterated-integral decompositions of mean oscillations -/

section Decomposition

private lemma integrable_mul_of_memLp_top_left {μ : Measure Ω} {f h : Ω → ℝ}
    (hf : MemLp f ∞ μ) (hh : Integrable h μ) :
    Integrable (fun y ↦ f y * h y) μ :=
  (hh.mul_of_top_right hf).congr (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma integrable_mul_of_memLp_top_right {μ : Measure Ω} {f h : Ω → ℝ}
    (hf : Integrable f μ) (hh : MemLp h ∞ μ) :
    Integrable (fun y ↦ f y * h y) μ :=
  (hf.mul_of_top_left hh).congr (Filter.Eventually.of_forall fun _ ↦ rfl)

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma integrable_prod_diff_mul {f g h : Ω → ℝ}
    (hfg : Integrable (fun x ↦ f x * g x) μ) (hh : Integrable h μ)
    (hfgh : Integrable (fun y ↦ f y * g y * h y) μ) :
    Integrable (fun p : Ω × Ω ↦ (f p.1 * g p.1 - f p.2 * g p.2) * h p.2) (μ.prod μ) := by
  have h1 : Integrable (fun p : Ω × Ω ↦ (f p.1 * g p.1) * h p.2) (μ.prod μ) :=
    hfg.mul_prod hh
  have h2 : Integrable (fun p : Ω × Ω ↦ f p.2 * g p.2 * h p.2) (μ.prod μ) :=
    ((memLp_one_iff_integrable.mpr hfgh).comp_snd μ).integrable le_rfl
  refine (h1.sub h2).congr (Filter.Eventually.of_forall fun p ↦ ?_)
  simp [sub_mul]

private lemma integrable_prod_add_mul_sub {f g h : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) (hh : Integrable h μ)
    (hfh : Integrable (fun y ↦ f y * h y) μ) (hgh : Integrable (fun y ↦ g y * h y) μ)
    (hfgh : Integrable (fun y ↦ f y * g y * h y) μ) :
    Integrable (fun p : Ω × Ω ↦ (f p.1 + f p.2) * (g p.1 - g p.2) * h p.2) (μ.prod μ) := by
  have hdiff := integrable_prod_diff_mul hfg hh hfgh
  have h3 : Integrable (fun p : Ω × Ω ↦ g p.1 * (f p.2 * h p.2)) (μ.prod μ) :=
    hg.mul_prod hfh
  have h4 : Integrable (fun p : Ω × Ω ↦ f p.1 * (g p.2 * h p.2)) (μ.prod μ) :=
    hf.mul_prod hgh
  refine (hdiff.add (h3.sub h4)).congr (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

private lemma neg_integral_meanOsc_mul_eq_prod_aux {f g h : Ω → ℝ}
    (hfg : Integrable (fun x ↦ f x * g x) μ) (hh : Integrable h μ)
    (hfgh : Integrable (fun y ↦ f y * g y * h y) μ) :
    -∫ y, meanOsc μ (fun x ↦ f x * g x) y * h y ∂μ =
      ∫ p : Ω × Ω, (f p.1 * g p.1 - f p.2 * g p.2) * h p.2 ∂(μ.prod μ) := by
  have h1 : Integrable (fun p : Ω × Ω ↦ (f p.1 * g p.1) * h p.2) (μ.prod μ) :=
    hfg.mul_prod hh
  have h2 : Integrable (fun p : Ω × Ω ↦ f p.2 * g p.2 * h p.2) (μ.prod μ) :=
    ((memLp_one_iff_integrable.mpr hfgh).comp_snd μ).integrable le_rfl
  have h_sub_prod :
      ∫ p : Ω × Ω, (f p.1 * g p.1 - f p.2 * g p.2) * h p.2 ∂(μ.prod μ) =
        ∫ p : Ω × Ω, (f p.1 * g p.1) * h p.2 ∂(μ.prod μ) -
          ∫ p : Ω × Ω, f p.2 * g p.2 * h p.2 ∂(μ.prod μ) := by
    simp_rw [sub_mul]
    exact integral_sub h1 h2
  rw [h_sub_prod, integral_prod_mul (fun x ↦ f x * g x) h,
    integral_fun_snd (fun y ↦ f y * g y * h y)]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have h_lhs :
      ∫ y, meanOsc μ (fun x ↦ f x * g x) y * h y ∂μ =
        ∫ y, f y * g y * h y ∂μ - meanVal μ (fun x ↦ f x * g x) * ∫ y, h y ∂μ := by
    simp_rw [meanOsc_apply, sub_mul]
    rw [integral_sub hfgh (hh.const_mul _), integral_const_mul]
  rw [h_lhs, meanVal_def]
  ring

private lemma neg_integral_meanOsc_mul_eq_half_iterated_aux {f g h : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) (hh : Integrable h μ)
    (hfh : Integrable (fun y ↦ f y * h y) μ) (hgh : Integrable (fun y ↦ g y * h y) μ)
    (hfgh : Integrable (fun y ↦ f y * g y * h y) μ) :
    -∫ y, meanOsc μ (fun x ↦ f x * g x) y * h y ∂μ =
      (1 / 2 : ℝ) * ∫ y, ∫ x, (f x + f y) * (meanOsc μ g x - meanOsc μ g y) * h y ∂μ ∂μ +
        (1 / 2 : ℝ) * ∫ y, ∫ x, (g x + g y) * (meanOsc μ f x - meanOsc μ f y) * h y ∂μ ∂μ := by
  have hI₁ : Integrable (fun p : Ω × Ω ↦ (f p.1 + f p.2) * (g p.1 - g p.2) * h p.2) (μ.prod μ) :=
    integrable_prod_add_mul_sub hf hg hfg hh hfh hgh hfgh
  have hfg_comm : Integrable (fun x ↦ g x * f x) μ := by simpa [mul_comm] using hfg
  have hgfh : Integrable (fun y ↦ g y * f y * h y) μ := by simpa [mul_comm] using hfgh
  have hI₂ : Integrable (fun p : Ω × Ω ↦ (g p.1 + g p.2) * (f p.1 - f p.2) * h p.2) (μ.prod μ) :=
    integrable_prod_add_mul_sub hg hf hfg_comm hh hgh hfh hgfh
  rw [neg_integral_meanOsc_mul_eq_prod_aux hfg hh hfgh]
  have hdecomp :
      (fun p : Ω × Ω ↦ (f p.1 * g p.1 - f p.2 * g p.2) * h p.2) =
        (fun p : Ω × Ω ↦ (1 / 2 : ℝ) * ((f p.1 + f p.2) * (g p.1 - g p.2) * h p.2) +
          (1 / 2 : ℝ) * ((g p.1 + g p.2) * (f p.1 - f p.2) * h p.2)) := by
    ext p
    have := mul_sub_mul_eq_half_add_mul_sub f g p.1 p.2
    linear_combination this * h p.2
  rw [hdecomp, integral_add (hI₁.const_mul _) (hI₂.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_prod_symm _ hI₁, integral_prod_symm _ hI₂]
  simp only [meanOsc_sub_meanOsc]

/-- Product-measure representation of `-∫ (fg - (fg)_Ω) h dμ` for bounded `f, g` and integrable
`h` on a probability space. -/
theorem neg_integral_meanOsc_mul_eq_prod_of_memLp_top {f g h : Ω → ℝ}
    (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ) (hh : Integrable h μ) :
    -∫ y, meanOsc μ (fun x ↦ f x * g x) y * h y ∂μ =
      ∫ p : Ω × Ω, (f p.1 * g p.1 - f p.2 * g p.2) * h p.2 ∂(μ.prod μ) := by
  have hfg_top : MemLp (fun x ↦ f x * g x) ∞ μ := hf.mul hg
  exact neg_integral_meanOsc_mul_eq_prod_aux
    (hfg_top.integrable le_top) hh (integrable_mul_of_memLp_top_left hfg_top hh)

/-- Product-measure representation of `∫ (fg - (fg)_Ω) h dμ` with test factor `h p.1` for bounded
`f, g` and integrable `h` on a probability space. -/
theorem integral_meanOsc_mul_eq_prod_fst_of_memLp_top {f g h : Ω → ℝ}
    (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ) (hh : Integrable h μ) :
    ∫ y, meanOsc μ (fun x ↦ f x * g x) y * h y ∂μ =
      ∫ p : Ω × Ω, (f p.1 * g p.1 - f p.2 * g p.2) * h p.1 ∂(μ.prod μ) := by
  have h1 := neg_integral_meanOsc_mul_eq_prod_of_memLp_top hf hg hh
  have h2 :
      ∫ y, meanOsc μ (fun x ↦ f x * g x) y * h y ∂μ =
        -∫ p : Ω × Ω, (f p.1 * g p.1 - f p.2 * g p.2) * h p.2 ∂(μ.prod μ) :=
    neg_eq_iff_eq_neg.mp h1
  rw [h2, ← integral_neg,
    ← integral_prod_swap (fun p : Ω × Ω ↦ (f p.1 * g p.1 - f p.2 * g p.2) * h p.1)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [Prod.fst_swap, Prod.snd_swap]
  ring

/-- Iterated-integral expansion of `-∫ (fg - (fg)_Ω) h dμ` in terms of `meanOsc μ f` and
`meanOsc μ g` for `f, g ∈ L^∞(μ)` and `h ∈ L¹(μ)` over a probability space. -/
theorem neg_integral_meanOsc_mul_eq_half_iterated_of_memLp_top {f g h : Ω → ℝ}
    (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ) (hh : Integrable h μ) :
    -∫ y, meanOsc μ (fun x ↦ f x * g x) y * h y ∂μ =
      (1 / 2 : ℝ) * ∫ y, ∫ x, (f x + f y) * (meanOsc μ g x - meanOsc μ g y) * h y ∂μ ∂μ +
        (1 / 2 : ℝ) * ∫ y, ∫ x, (g x + g y) * (meanOsc μ f x - meanOsc μ f y) * h y ∂μ ∂μ := by
  have hfg_top : MemLp (fun x ↦ f x * g x) ∞ μ := hf.mul hg
  exact neg_integral_meanOsc_mul_eq_half_iterated_aux
    (hf.integrable le_top) (hg.integrable le_top) (hfg_top.integrable le_top) hh
    (integrable_mul_of_memLp_top_left hf hh) (integrable_mul_of_memLp_top_left hg hh)
    (integrable_mul_of_memLp_top_left hfg_top hh)

/-- Iterated-integral expansion of `∫ (fg - (fg)_Ω) h dμ` (with `-h` in the kernel) for
`f, g ∈ L^∞(μ)` and `h ∈ L¹(μ)` over a probability space. -/
theorem integral_meanOsc_mul_eq_half_iterated_neg_of_memLp_top {f g h : Ω → ℝ}
    (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ) (hh : Integrable h μ) :
    ∫ y, meanOsc μ (fun x ↦ f x * g x) y * h y ∂μ =
      (1 / 2 : ℝ) * ∫ y, ∫ x, (f x + f y) * (meanOsc μ g x - meanOsc μ g y) * (-h y) ∂μ ∂μ +
        (1 / 2 : ℝ) * ∫ y, ∫ x, (g x + g y) * (meanOsc μ f x - meanOsc μ f y) * (-h y) ∂μ ∂μ := by
  simpa [mul_neg, integral_neg] using
    neg_integral_meanOsc_mul_eq_half_iterated_of_memLp_top hf hg hh.neg

/-- Product-measure representation of `-∫ (fg - (fg)_Ω) h dμ` for integrable `fg` and bounded `h`
on a probability space. -/
theorem neg_integral_meanOsc_mul_eq_prod_of_integrable_mul {f g h : Ω → ℝ}
    (hfg : Integrable (fun x ↦ f x * g x) μ) (hh : MemLp h ∞ μ) :
    -∫ y, meanOsc μ (fun x ↦ f x * g x) y * h y ∂μ =
      ∫ p : Ω × Ω, (f p.1 * g p.1 - f p.2 * g p.2) * h p.2 ∂(μ.prod μ) :=
  neg_integral_meanOsc_mul_eq_prod_aux hfg (hh.integrable le_top)
    (integrable_mul_of_memLp_top_right hfg hh)

/-- Product-measure representation of `∫ (fg - (fg)_Ω) h dμ` with test factor `h p.1` for
integrable `fg` and bounded `h` on a probability space. -/
theorem integral_meanOsc_mul_eq_prod_fst_of_integrable_mul {f g h : Ω → ℝ}
    (hfg : Integrable (fun x ↦ f x * g x) μ) (hh : MemLp h ∞ μ) :
    ∫ y, meanOsc μ (fun x ↦ f x * g x) y * h y ∂μ =
      ∫ p : Ω × Ω, (f p.1 * g p.1 - f p.2 * g p.2) * h p.1 ∂(μ.prod μ) := by
  have h1 := neg_integral_meanOsc_mul_eq_prod_of_integrable_mul hfg hh
  have h2 :
      ∫ y, meanOsc μ (fun x ↦ f x * g x) y * h y ∂μ =
        -∫ p : Ω × Ω, (f p.1 * g p.1 - f p.2 * g p.2) * h p.2 ∂(μ.prod μ) :=
    neg_eq_iff_eq_neg.mp h1
  rw [h2, ← integral_neg,
    ← integral_prod_swap (fun p : Ω × Ω ↦ (f p.1 * g p.1 - f p.2 * g p.2) * h p.1)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [Prod.fst_swap, Prod.snd_swap]
  ring

/-- Iterated-integral expansion of `-∫ (fg - (fg)_Ω) h dμ` for integrable `f, g, fg` and
`h ∈ L^∞(μ)` over a probability space. -/
theorem neg_integral_meanOsc_mul_eq_half_iterated_of_integrable_mul {f g h : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) (hh : MemLp h ∞ μ) :
    -∫ y, meanOsc μ (fun x ↦ f x * g x) y * h y ∂μ =
      (1 / 2 : ℝ) * ∫ y, ∫ x, (f x + f y) * (meanOsc μ g x - meanOsc μ g y) * h y ∂μ ∂μ +
        (1 / 2 : ℝ) * ∫ y, ∫ x, (g x + g y) * (meanOsc μ f x - meanOsc μ f y) * h y ∂μ ∂μ :=
  neg_integral_meanOsc_mul_eq_half_iterated_aux hf hg hfg (hh.integrable le_top)
    (integrable_mul_of_memLp_top_right hf hh) (integrable_mul_of_memLp_top_right hg hh)
    (integrable_mul_of_memLp_top_right hfg hh)

/-- Iterated-integral expansion of `∫ (fg - (fg)_Ω) h dμ` (with `-h` in the kernel) for integrable
`f, g, fg` and `h ∈ L^∞(μ)` over a probability space. -/
theorem integral_meanOsc_mul_eq_half_iterated_neg_of_integrable_mul {f g h : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) (hh : MemLp h ∞ μ) :
    ∫ y, meanOsc μ (fun x ↦ f x * g x) y * h y ∂μ =
      (1 / 2 : ℝ) * ∫ y, ∫ x, (f x + f y) * (meanOsc μ g x - meanOsc μ g y) * (-h y) ∂μ ∂μ +
        (1 / 2 : ℝ) * ∫ y, ∫ x, (g x + g y) * (meanOsc μ f x - meanOsc μ f y) * (-h y) ∂μ ∂μ := by
  simpa [mul_neg, integral_neg] using
    neg_integral_meanOsc_mul_eq_half_iterated_of_integrable_mul hf hg hfg hh.neg

end Decomposition

end MeanOscillation

/-! ### 3. First-order differential calculus and Hilbert adjoint on `L²(Ω, μ)` -/

section DifferentialCalculus

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma ae_norm_le_norm_lpTop {μ : Measure Ω} (m : Lp ℝ ∞ μ) :
    ∀ᵐ ω ∂μ, ‖m ω‖ ≤ ‖m‖ := by
  simpa [Lp.norm_def, lpNorm] using ae_le_lpNorm_exponent_top (Lp.memLp m)

private lemma memLp_lpTopMul {μ : Measure Ω} (f g : Lp ℝ ∞ μ) :
    MemLp (fun ω ↦ f ω * g ω) ∞ μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ f ω * g ω) μ :=
    ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable g)).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine memLp_top_of_bound hmeas (‖f‖ * ‖g‖) ?_
  filter_upwards [ae_norm_le_norm_lpTop f, ae_norm_le_norm_lpTop g] with ω hf hg
  rw [norm_mul]
  exact mul_le_mul hf hg (norm_nonneg _) (norm_nonneg _)

/-- Pointwise multiplication of elements in `Lp ℝ ∞ μ`. -/
noncomputable def lpTopMul {μ : Measure Ω} (f g : Lp ℝ ∞ μ) : Lp ℝ ∞ μ :=
  (memLp_lpTopMul f g).toLp (fun ω ↦ f ω * g ω)

/-- `lpTopMul f g` agrees almost everywhere with the pointwise product `fun ω ↦ f ω * g ω`. -/
theorem coeFn_lpTopMul {μ : Measure Ω} (f g : Lp ℝ ∞ μ) :
    (lpTopMul f g : Ω → ℝ) =ᵐ[μ] fun ω ↦ f ω * g ω := by
  exact MemLp.coeFn_toLp (memLp_lpTopMul f g)

/-- Commutativity of pointwise multiplication `lpTopMul` on `Lp ℝ ∞ μ`. -/
theorem lpTopMul_comm {μ : Measure Ω} (f g : Lp ℝ ∞ μ) :
    lpTopMul f g = lpTopMul g f := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_lpTopMul f g, coeFn_lpTopMul g f] with ω hfg hgf
  rw [hfg, hgf, mul_comm]

/-- Submultiplicativity of the `L^∞` norm on `lpTopMul`. -/
theorem norm_lpTopMul_le {μ : Measure Ω} (f g : Lp ℝ ∞ μ) :
    ‖lpTopMul f g‖ ≤ ‖f‖ * ‖g‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_lpTopMul f g, ae_norm_le_norm_lpTop f] with ω hmul hf
  rw [hmul, norm_mul]
  exact mul_le_mul_of_nonneg_right hf (norm_nonneg _)

/-! #### Left and right `L^∞(Ω, μ)` bimodule actions on `L²(Ω × Ω, μ ⊗ μ)` -/

section Bimodule

private lemma memLp_coordMulL2 (μ : Measure Ω) {π : Ω × Ω → Ω}
    (hπ : QuasiMeasurePreserving π (μ.prod μ) μ)
    (m : Lp ℝ ∞ μ) (F : Lp ℝ 2 (μ.prod μ)) :
    MemLp (fun p : Ω × Ω ↦ m (π p) * F p) 2 (μ.prod μ) := by
  have hm_meas : AEStronglyMeasurable (fun p : Ω × Ω ↦ m (π p)) (μ.prod μ) :=
    (Lp.aestronglyMeasurable m).comp_quasiMeasurePreserving hπ
  have hprod_meas : AEStronglyMeasurable (fun p : Ω × Ω ↦ m (π p) * F p) (μ.prod μ) :=
    (hm_meas.mul (Lp.aestronglyMeasurable F)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hm_bdd : ∀ᵐ p : Ω × Ω ∂(μ.prod μ), ‖m (π p)‖ ≤ ‖m‖ :=
    hπ.ae (ae_norm_le_norm_lpTop m)
  refine (Lp.memLp F).of_le_mul (c := ‖m‖) hprod_meas ?_
  filter_upwards [hm_bdd] with p hp
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

private noncomputable def coordMulL2Linear (μ : Measure Ω) {π : Ω × Ω → Ω}
    (hπ : QuasiMeasurePreserving π (μ.prod μ) μ)
    (m : Lp ℝ ∞ μ) : Lp ℝ 2 (μ.prod μ) →ₗ[ℝ] Lp ℝ 2 (μ.prod μ) where
  toFun F := (memLp_coordMulL2 μ hπ m F).toLp (fun p ↦ m (π p) * F p)
  map_add' F G := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add F G] with p hp
    rw [hp, Pi.add_apply, Pi.add_apply, mul_add]
  map_smul' c F := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c F] with p hp
    rw [hp, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

private lemma norm_coordMulL2Linear_le (μ : Measure Ω) {π : Ω × Ω → Ω}
    (hπ : QuasiMeasurePreserving π (μ.prod μ) μ)
    (m : Lp ℝ ∞ μ) (F : Lp ℝ 2 (μ.prod μ)) :
    ‖coordMulL2Linear μ hπ m F‖ ≤ ‖m‖ * ‖F‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  change ∀ᵐ p ∂(μ.prod μ),
    ‖(memLp_coordMulL2 μ hπ m F).toLp (fun p ↦ m (π p) * F p) p‖ ≤ ‖m‖ * ‖F p‖
  have hm_bdd : ∀ᵐ p : Ω × Ω ∂(μ.prod μ), ‖m (π p)‖ ≤ ‖m‖ :=
    hπ.ae (ae_norm_le_norm_lpTop m)
  filter_upwards [MemLp.coeFn_toLp (memLp_coordMulL2 μ hπ m F), hm_bdd] with p hp hm
  rw [hp, norm_mul]
  exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)

variable (μ : Measure Ω)

/-- Left module action of `m ∈ L^∞(Ω, μ)` on `F ∈ L²(Ω × Ω, μ ⊗ μ)`, given almost everywhere by
`(m · F)(x, y) = m(x) F(x, y)`. -/
noncomputable def leftMulL2 (m : Lp ℝ ∞ μ) :
    Lp ℝ 2 (μ.prod μ) →L[ℝ] Lp ℝ 2 (μ.prod μ) :=
  LinearMap.mkContinuous (coordMulL2Linear μ Measure.quasiMeasurePreserving_fst m) ‖m‖
    (norm_coordMulL2Linear_le μ Measure.quasiMeasurePreserving_fst m)

/-- Almost-everywhere formula for the left `L^∞` multiplication `leftMulL2`. -/
theorem coeFn_leftMulL2 (m : Lp ℝ ∞ μ) (F : Lp ℝ 2 (μ.prod μ)) :
    (leftMulL2 μ m F : Ω × Ω → ℝ) =ᵐ[μ.prod μ] fun p ↦ m p.1 * F p := by
  exact MemLp.coeFn_toLp (memLp_coordMulL2 μ Measure.quasiMeasurePreserving_fst m F)

/-- Norm bound `‖leftMulL2 μ m F‖ ≤ ‖m‖ * ‖F‖` for the left `L^∞` action on `L²(Ω × Ω, μ ⊗ μ)`. -/
theorem norm_leftMulL2_apply_le (m : Lp ℝ ∞ μ) (F : Lp ℝ 2 (μ.prod μ)) :
    ‖leftMulL2 μ m F‖ ≤ ‖m‖ * ‖F‖ := by
  exact norm_coordMulL2Linear_le μ Measure.quasiMeasurePreserving_fst m F

/-- Operator norm bound `‖leftMulL2 μ m‖ ≤ ‖m‖`. -/
theorem opNorm_leftMulL2_le (m : Lp ℝ ∞ μ) :
    ‖leftMulL2 μ m‖ ≤ ‖m‖ := by
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg m) _

/-- Right module action of `m ∈ L^∞(Ω, μ)` on `F ∈ L²(Ω × Ω, μ ⊗ μ)`, given almost everywhere by
`(F · m)(x, y) = m(y) F(x, y)`. -/
noncomputable def rightMulL2 (m : Lp ℝ ∞ μ) :
    Lp ℝ 2 (μ.prod μ) →L[ℝ] Lp ℝ 2 (μ.prod μ) :=
  LinearMap.mkContinuous (coordMulL2Linear μ Measure.quasiMeasurePreserving_snd m) ‖m‖
    (norm_coordMulL2Linear_le μ Measure.quasiMeasurePreserving_snd m)

/-- Almost-everywhere formula for the right `L^∞` multiplication `rightMulL2`. -/
theorem coeFn_rightMulL2 (m : Lp ℝ ∞ μ) (F : Lp ℝ 2 (μ.prod μ)) :
    (rightMulL2 μ m F : Ω × Ω → ℝ) =ᵐ[μ.prod μ] fun p ↦ m p.2 * F p := by
  exact MemLp.coeFn_toLp (memLp_coordMulL2 μ Measure.quasiMeasurePreserving_snd m F)

/-- Norm bound `‖rightMulL2 μ m F‖ ≤ ‖m‖ * ‖F‖` for the right `L^∞` action on `L²(Ω × Ω, μ ⊗ μ)`. -/
theorem norm_rightMulL2_apply_le (m : Lp ℝ ∞ μ) (F : Lp ℝ 2 (μ.prod μ)) :
    ‖rightMulL2 μ m F‖ ≤ ‖m‖ * ‖F‖ := by
  exact norm_coordMulL2Linear_le μ Measure.quasiMeasurePreserving_snd m F

/-- Operator norm bound `‖rightMulL2 μ m‖ ≤ ‖m‖`. -/
theorem opNorm_rightMulL2_le (m : Lp ℝ ∞ μ) :
    ‖rightMulL2 μ m‖ ≤ ‖m‖ := by
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg m) _

private lemma ae_ae_prod_both [SigmaFinite μ] {P : Ω × Ω → Prop} (h : ∀ᵐ p ∂(μ.prod μ), P p) :
    ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, P (y, x) ∧ P (x, y) := by
  have h1 : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, P (y, x) := Measure.ae_ae_of_ae_prod h
  have hswap : ∀ᵐ p ∂(μ.prod μ), P (p.2, p.1) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae h
  have h2 : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, P (x, y) := Measure.ae_ae_of_ae_prod hswap
  filter_upwards [h1, h2] with y hy1 hy2
  exact hy1.and hy2

end Bimodule

/-! #### Mean-oscillation projection, first-order derivation, and Hilbert adjoint -/

section ProbabilityCalculus

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

private noncomputable def oneL2 : Lp ℝ 2 μ :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℝ)

private lemma coeFn_oneL2 : (oneL2 μ : Ω → ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
  have h : (oneL2 μ : Ω → ℝ) =ᵐ[μ] Set.univ.indicator (fun _ ↦ (1 : ℝ)) :=
    indicatorConstLp_coeFn
  filter_upwards [h] with ω hω
  rw [hω, Set.indicator_univ]

private lemma inner_oneL2_eq_meanVal (f : Lp ℝ 2 μ) :
    ⟪oneL2 μ, f⟫ = meanVal μ f := by
  rw [oneL2, L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top μ Set.univ) f,
    Measure.restrict_univ, meanVal_def]

private lemma inner_oneL2_self : ⟪oneL2 μ, oneL2 μ⟫ = 1 := by
  rw [oneL2, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one]
  simp [measureReal_def]

/-- Orthogonal projection `f ↦ f - f_Ω` onto the mean-zero subspace of `L²(Ω, μ)`. -/
noncomputable def meanOscL2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ContinuousLinearMap.id ℝ (Lp ℝ 2 μ) - (innerSL ℝ (oneL2 μ)).smulRight (oneL2 μ)

/-- `meanOscL2 μ f` agrees almost everywhere with the pointwise mean oscillation `meanOsc μ f`. -/
theorem coeFn_meanOscL2 (f : Lp ℝ 2 μ) :
    (meanOscL2 μ f : Ω → ℝ) =ᵐ[μ] meanOsc μ f := by
  have hval :
      (meanOscL2 μ f : Ω → ℝ) = ((f - meanVal μ f • oneL2 μ : Lp ℝ 2 μ) : Ω → ℝ) :=
    congrArg (fun g : Lp ℝ 2 μ ↦ (g : Ω → ℝ)) (by simp [meanOscL2, inner_oneL2_eq_meanVal])
  rw [hval]
  filter_upwards [Lp.coeFn_sub f (meanVal μ f • oneL2 μ),
    Lp.coeFn_smul (meanVal μ f) (oneL2 μ), coeFn_oneL2 μ] with ω hsub hsmul hone
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hone, smul_eq_mul, mul_one, meanOsc_apply]

/-- Idempotence of the `L²` mean-oscillation projection `meanOscL2`. -/
@[simp]
theorem meanOscL2_idem (f : Lp ℝ 2 μ) :
    meanOscL2 μ (meanOscL2 μ f) = meanOscL2 μ f := by
  have happly : ∀ g : Lp ℝ 2 μ, meanOscL2 μ g = g - ⟪oneL2 μ, g⟫ • oneL2 μ := fun _ ↦ rfl
  have horth : ⟪oneL2 μ, meanOscL2 μ f⟫ = 0 := by
    rw [happly, inner_sub_right, real_inner_smul_right, inner_oneL2_self, mul_one, sub_self]
  rw [happly (meanOscL2 μ f), horth, zero_smul, sub_zero]

private noncomputable def lpTopToL2Linear : Lp ℝ ∞ μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := ((Lp.memLp f).mono_exponent le_top).toLp f
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Lp.coeFn_add f g)
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Lp.coeFn_smul c f)

private lemma norm_lpTopToL2Linear_le (f : Lp ℝ ∞ μ) :
    ‖lpTopToL2Linear μ f‖ ≤ 1 * ‖f‖ := by
  have hbdd : ∀ᵐ ω ∂μ, ‖lpTopToL2Linear μ f ω‖ ≤ ‖f‖ := by
    change ∀ᵐ ω ∂μ, ‖((Lp.memLp f).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)).toLp f ω‖ ≤ ‖f‖
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)),
      ae_norm_le_norm_lpTop f] with ω hω hf
    rwa [hω]
  have hle := Lp.norm_le_of_ae_bound (norm_nonneg f) hbdd
  have huniv : measureUnivNNReal μ = 1 := by
    simp [measureUnivNNReal]
  simpa [huniv] using hle

/-- Canonical contractive continuous linear embedding `L^∞(Ω, μ) →L[ℝ] L²(Ω, μ)` on a probability
space. -/
noncomputable def lpTopToL2 : Lp ℝ ∞ μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous (lpTopToL2Linear μ) 1 (norm_lpTopToL2Linear_le μ)

/-- `lpTopToL2 μ f` agrees almost everywhere with `f`. -/
theorem coeFn_lpTopToL2 (f : Lp ℝ ∞ μ) :
    (lpTopToL2 μ f : Ω → ℝ) =ᵐ[μ] f := by
  exact MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent le_top)

/-- Contractive norm bound `‖lpTopToL2 μ f‖ ≤ ‖f‖` on a probability space. -/
theorem norm_lpTopToL2_apply_le (f : Lp ℝ ∞ μ) :
    ‖lpTopToL2 μ f‖ ≤ ‖f‖ := by
  change ‖lpTopToL2Linear μ f‖ ≤ ‖f‖
  simpa using norm_lpTopToL2Linear_le μ f

/-- First-order derivation `∂ : L²(Ω, μ) →L[ℝ] L²(Ω × Ω, μ ⊗ μ)` associated with a probability
space `(Ω, μ)`, defined as the difference of the two coordinate pullbacks
`(∂f)(x, y) = f(x) - f(y)`. -/
noncomputable def diffCalcDeriv : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.prod μ) :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst measurePreserving_fst).toContinuousLinearMap -
    (Lp.compMeasurePreservingₗᵢ ℝ Prod.snd measurePreserving_snd).toContinuousLinearMap

/-- Almost-everywhere pointwise formula `(∂f)(x, y) = f(x) - f(y)` for `diffCalcDeriv`. -/
theorem coeFn_diffCalcDeriv (f : Lp ℝ 2 μ) :
    (diffCalcDeriv μ f : Ω × Ω → ℝ) =ᵐ[μ.prod μ] fun p ↦ f p.1 - f p.2 := by
  have hdef :
      (diffCalcDeriv μ f : Ω × Ω → ℝ) =
        ((Lp.compMeasurePreserving Prod.fst measurePreserving_fst f -
          Lp.compMeasurePreserving Prod.snd measurePreserving_snd f : Lp ℝ 2 (μ.prod μ)) :
            Ω × Ω → ℝ) :=
    rfl
  rw [hdef]
  filter_upwards [Lp.coeFn_sub
      (Lp.compMeasurePreserving Prod.fst measurePreserving_fst f)
      (Lp.compMeasurePreserving Prod.snd measurePreserving_snd f),
    Lp.coeFn_compMeasurePreserving f measurePreserving_fst,
    Lp.coeFn_compMeasurePreserving f measurePreserving_snd] with p hsub h1 h2
  rw [hsub, Pi.sub_apply, h1, h2, Function.comp_apply, Function.comp_apply]

/-- Exact Leibniz rule `∂(fg) = f (∂g) + (∂f) g` in `L²(Ω × Ω, μ ⊗ μ)` for `f, g ∈ L^∞(Ω, μ)`. -/
theorem diffCalcDeriv_lpTopMul (f g : Lp ℝ ∞ μ) :
    diffCalcDeriv μ (lpTopToL2 μ (lpTopMul f g)) =
      leftMulL2 μ f (diffCalcDeriv μ (lpTopToL2 μ g)) +
        rightMulL2 μ g (diffCalcDeriv μ (lpTopToL2 μ f)) := by
  rw [Lp.ext_iff]
  have hfg : (lpTopToL2 μ (lpTopMul f g) : Ω → ℝ) =ᵐ[μ] fun ω ↦ f ω * g ω :=
    (coeFn_lpTopToL2 μ (lpTopMul f g)).trans (coeFn_lpTopMul f g)
  have hf := coeFn_lpTopToL2 μ f
  have hg := coeFn_lpTopToL2 μ g
  filter_upwards [coeFn_diffCalcDeriv μ (lpTopToL2 μ (lpTopMul f g)),
    Lp.coeFn_add (leftMulL2 μ f (diffCalcDeriv μ (lpTopToL2 μ g)))
      (rightMulL2 μ g (diffCalcDeriv μ (lpTopToL2 μ f))),
    coeFn_leftMulL2 μ f (diffCalcDeriv μ (lpTopToL2 μ g)),
    coeFn_rightMulL2 μ g (diffCalcDeriv μ (lpTopToL2 μ f)),
    coeFn_diffCalcDeriv μ (lpTopToL2 μ g),
    coeFn_diffCalcDeriv μ (lpTopToL2 μ f),
    Measure.quasiMeasurePreserving_fst.ae hfg,
    Measure.quasiMeasurePreserving_snd.ae hfg,
    Measure.quasiMeasurePreserving_fst.ae hf,
    Measure.quasiMeasurePreserving_snd.ae hf,
    Measure.quasiMeasurePreserving_fst.ae hg,
    Measure.quasiMeasurePreserving_snd.ae hg] with p hL hR hleft hright hdg hdf hfg1 hfg2 hf1 hf2
      hg1 hg2
  rw [hL, hR, Pi.add_apply, hleft, hright, hdg, hdf, hfg1, hfg2, hf1, hf2, hg1, hg2]
  ring

private lemma norm_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (u : Lp ℝ 2 ν) : ‖u‖ ^ 2 = ∫ a, u a ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq u, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  simp [sq]

/-- Classical variance decomposition `‖f - f_Ω‖₂² = ∫ f² dμ - (∫ f dμ)²` for `f ∈ L²(Ω, μ)`. -/
theorem norm_meanOscL2_sq_eq_integral_sub_sq (f : Lp ℝ 2 μ) :
    ‖meanOscL2 μ f‖ ^ 2 = (∫ ω, f ω ^ 2 ∂μ) - meanVal μ f ^ 2 := by
  have hval : meanOscL2 μ f = f - meanVal μ f • oneL2 μ := by
    simp [meanOscL2, inner_oneL2_eq_meanVal]
  rw [← real_inner_self_eq_norm_sq (meanOscL2 μ f), hval,
    inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (oneL2 μ) f, inner_oneL2_self, inner_oneL2_eq_meanVal,
    real_inner_self_eq_norm_sq f, norm_sq_eq_integral_sq f]
  ring

/-- Double-integral variance identity
`‖f - f_Ω‖₂² = (1 / 2) ∬ (f(x) - f(y))² d(μ ⊗ μ)(x, y)` for `f ∈ L²(Ω, μ)`. -/
theorem norm_meanOscL2_sq (f : Lp ℝ 2 μ) :
    ‖meanOscL2 μ f‖ ^ 2 = (1 / 2 : ℝ) * ∫ p : Ω × Ω, (f p.1 - f p.2) ^ 2 ∂(μ.prod μ) := by
  have hf_int : Integrable f μ := (Lp.memLp f).integrable one_le_two
  have hf_sq : Integrable (fun ω ↦ f ω ^ 2) μ := by
    simpa [sq] using L2.integrable_inner (𝕜 := ℝ) f f
  have h1 : Integrable (fun p : Ω × Ω ↦ f p.1 ^ 2) (μ.prod μ) :=
    ((memLp_one_iff_integrable.mpr hf_sq).comp_fst μ).integrable le_rfl
  have h2 : Integrable (fun p : Ω × Ω ↦ f p.2 ^ 2) (μ.prod μ) :=
    ((memLp_one_iff_integrable.mpr hf_sq).comp_snd μ).integrable le_rfl
  have h1p2 : Integrable (fun p : Ω × Ω ↦ f p.1 ^ 2 + f p.2 ^ 2) (μ.prod μ) :=
    (h1.add h2).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h12 : Integrable (fun p : Ω × Ω ↦ f p.1 * f p.2) (μ.prod μ) :=
    hf_int.mul_prod hf_int
  have hexp :
      (fun p : Ω × Ω ↦ (f p.1 - f p.2) ^ 2) =
        fun p ↦ (f p.1 ^ 2 + f p.2 ^ 2) - 2 * (f p.1 * f p.2) := by
    ext p
    ring
  rw [hexp, integral_sub h1p2 (h12.const_mul 2), integral_add h1 h2, integral_const_mul,
    integral_fun_fst (fun ω ↦ f ω ^ 2), integral_fun_snd (fun ω ↦ f ω ^ 2),
    integral_prod_mul f f, norm_meanOscL2_sq_eq_integral_sub_sq, meanVal_def]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  ring

/-- Relation `‖∂f‖₂² = 2 ‖f - f_Ω‖₂²` between the `L²` norm of the derivation `diffCalcDeriv` and
the `L²` mean oscillation. -/
theorem norm_diffCalcDeriv_sq (f : Lp ℝ 2 μ) :
    ‖diffCalcDeriv μ f‖ ^ 2 = 2 * ‖meanOscL2 μ f‖ ^ 2 := by
  have hsq : ‖diffCalcDeriv μ f‖ ^ 2 = ∫ p : Ω × Ω, (f p.1 - f p.2) ^ 2 ∂(μ.prod μ) := by
    rw [norm_sq_eq_integral_sq (diffCalcDeriv μ f)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_diffCalcDeriv μ f] with p hp
    rw [hp]
  rw [hsq, norm_meanOscL2_sq μ f]
  ring

/-- Sharp Leibniz-type product inequality for the first-order derivation `diffCalcDeriv` on
`L^∞(Ω, μ)`. -/
theorem norm_diffCalcDeriv_lpTopMul_le (f g : Lp ℝ ∞ μ) :
    ‖diffCalcDeriv μ (lpTopToL2 μ (lpTopMul f g))‖ ≤
      ‖g‖ * ‖diffCalcDeriv μ (lpTopToL2 μ f)‖ + ‖f‖ * ‖diffCalcDeriv μ (lpTopToL2 μ g)‖ := by
  rw [diffCalcDeriv_lpTopMul μ f g]
  calc
    ‖leftMulL2 μ f (diffCalcDeriv μ (lpTopToL2 μ g)) +
        rightMulL2 μ g (diffCalcDeriv μ (lpTopToL2 μ f))‖
      ≤ ‖leftMulL2 μ f (diffCalcDeriv μ (lpTopToL2 μ g))‖ +
          ‖rightMulL2 μ g (diffCalcDeriv μ (lpTopToL2 μ f))‖ := norm_add_le _ _
    _ ≤ ‖f‖ * ‖diffCalcDeriv μ (lpTopToL2 μ g)‖ +
          ‖g‖ * ‖diffCalcDeriv μ (lpTopToL2 μ f)‖ :=
        add_le_add (norm_leftMulL2_apply_le μ f _) (norm_rightMulL2_apply_le μ g _)
    _ = ‖g‖ * ‖diffCalcDeriv μ (lpTopToL2 μ f)‖ +
          ‖f‖ * ‖diffCalcDeriv μ (lpTopToL2 μ g)‖ := add_comm _ _

/-- Sharp `L²` Leibniz seminorm inequality for the standard deviation
`‖meanOscL2 μ (lpTopToL2 μ ·)‖` on `L^∞(Ω, μ)`, derived directly from the first-order differential
calculus. -/
theorem norm_meanOscL2_lpTopMul_le (f g : Lp ℝ ∞ μ) :
    ‖meanOscL2 μ (lpTopToL2 μ (lpTopMul f g))‖ ≤
      ‖g‖ * ‖meanOscL2 μ (lpTopToL2 μ f)‖ + ‖f‖ * ‖meanOscL2 μ (lpTopToL2 μ g)‖ := by
  have hnorm : ∀ u : Lp ℝ 2 μ, ‖diffCalcDeriv μ u‖ = √2 * ‖meanOscL2 μ u‖ := fun u ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (diffCalcDeriv μ u)), norm_diffCalcDeriv_sq μ u,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  have h := norm_diffCalcDeriv_lpTopMul_le μ f g
  rw [hnorm, hnorm, hnorm] at h
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  refine le_of_mul_le_mul_left ?_ h2
  linarith

/-- Explicit almost-everywhere integral formula
`((diffCalcDeriv μ)† F)(y) = ∫ (F(y, x) - F(x, y)) dμ(x)` for the Hilbert-space adjoint of
`diffCalcDeriv` on `L²(Ω × Ω, μ ⊗ μ)`. -/
theorem coeFn_adjoint_diffCalcDeriv (F : Lp ℝ 2 (μ.prod μ)) :
    (ContinuousLinearMap.adjoint (diffCalcDeriv μ) F : Ω → ℝ) =ᵐ[μ]
      fun y ↦ ∫ x, (F (y, x) - F (x, y)) ∂μ := by
  have hF : Integrable F (μ.prod μ) := (Lp.memLp F).integrable one_le_two
  have hFswap : Integrable (fun p : Ω × Ω ↦ F (p.2, p.1)) (μ.prod μ) := hF.swap
  have hint_adj : Integrable (ContinuousLinearMap.adjoint (diffCalcDeriv μ) F) μ :=
    (Lp.memLp _).integrable one_le_two
  have hint_rhs : Integrable (fun y ↦ ∫ x, (F (y, x) - F (x, y)) ∂μ) μ := by
    have hdiff : Integrable (fun p : Ω × Ω ↦ F p - F (p.2, p.1)) (μ.prod μ) :=
      (hF.sub hFswap).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact hdiff.integral_prod_left
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ _ ↦ hint_adj.integrableOn)
    (fun s _ _ ↦ hint_rhs.integrableOn)
    (fun s hs _ ↦ ?_)
  let indS : Lp ℝ 2 μ := indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)
  have hindS_ae : (indS : Ω → ℝ) =ᵐ[μ] s.indicator (fun _ ↦ (1 : ℝ)) :=
    indicatorConstLp_coeFn
  have hinner :
      ∫ y in s, (ContinuousLinearMap.adjoint (diffCalcDeriv μ) F) y ∂μ =
        ⟪diffCalcDeriv μ indS, F⟫ := by
    rw [← L2.inner_indicatorConstLp_one hs (measure_ne_top μ s)
      (ContinuousLinearMap.adjoint (diffCalcDeriv μ) F)]
    exact ContinuousLinearMap.adjoint_inner_right (diffCalcDeriv μ) indS F
  rw [hinner, L2.inner_def]
  have hprod_ae :
      (fun p : Ω × Ω ↦ ⟪diffCalcDeriv μ indS p, F p⟫) =ᵐ[μ.prod μ]
        fun p : Ω × Ω ↦
          s.indicator (fun _ ↦ (1 : ℝ)) p.1 * F p -
            s.indicator (fun _ ↦ (1 : ℝ)) p.2 * F p := by
    filter_upwards [coeFn_diffCalcDeriv μ indS,
      Measure.quasiMeasurePreserving_fst.ae hindS_ae,
      Measure.quasiMeasurePreserving_snd.ae hindS_ae] with p hd h1 h2
    rw [real_inner_comm, RCLike.inner_apply, conj_trivial, hd, h1, h2]
    ring
  rw [integral_congr_ae hprod_ae]
  have hi1 : Integrable (fun p : Ω × Ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) p.1 * F p) (μ.prod μ) := by
    refine hF.bdd_mul (c := 1)
      ((measurable_const.indicator hs).comp measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p.1 ∈ s <;> simp [hp]
  have hi2 : Integrable (fun p : Ω × Ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) p.2 * F p) (μ.prod μ) := by
    refine hF.bdd_mul (c := 1)
      ((measurable_const.indicator hs).comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p.2 ∈ s <;> simp [hp]
  have hsub_int :
      ∫ p : Ω × Ω,
          (s.indicator (fun _ ↦ (1 : ℝ)) p.1 * F p -
            s.indicator (fun _ ↦ (1 : ℝ)) p.2 * F p) ∂(μ.prod μ) =
        (∫ p : Ω × Ω, s.indicator (fun _ ↦ (1 : ℝ)) p.1 * F p ∂(μ.prod μ)) -
          ∫ p : Ω × Ω, s.indicator (fun _ ↦ (1 : ℝ)) p.2 * F p ∂(μ.prod μ) :=
    integral_sub hi1 hi2
  rw [hsub_int, integral_prod _ hi1, integral_prod_symm _ hi2]
  have h_left :
      (∫ y, ∫ x, s.indicator (fun _ ↦ (1 : ℝ)) y * F (y, x) ∂μ ∂μ) =
        ∫ y in s, (∫ x, F (y, x) ∂μ) ∂μ := by
    rw [← integral_indicator hs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ s <;> simp [hy]
  have h_right :
      (∫ y, ∫ x, s.indicator (fun _ ↦ (1 : ℝ)) y * F (x, y) ∂μ ∂μ) =
        ∫ y in s, (∫ x, F (x, y) ∂μ) ∂μ := by
    rw [← integral_indicator hs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ s <;> simp [hy]
  rw [h_left, h_right,
    ← integral_sub hF.integral_prod_left.integrableOn hF.integral_prod_right.integrableOn]
  refine setIntegral_congr_ae hs ?_
  filter_upwards [hF.prod_right_ae, hFswap.prod_right_ae] with y hy1 hy2 _
  exact (integral_sub hy1 hy2).symm

/-- Positive-semidefinite Laplacian identity `∂* ∂f = 2 • (f - f_Ω)` in `L²(Ω, μ)`. -/
theorem adjoint_diffCalcDeriv_apply_self (f : Lp ℝ 2 μ) :
    ContinuousLinearMap.adjoint (diffCalcDeriv μ) (diffCalcDeriv μ f) =
      (2 : ℝ) • meanOscL2 μ f := by
  rw [Lp.ext_iff]
  have hf_int : Integrable f μ := (Lp.memLp f).integrable one_le_two
  filter_upwards [coeFn_adjoint_diffCalcDeriv μ (diffCalcDeriv μ f),
    ae_ae_prod_both μ (coeFn_diffCalcDeriv μ f),
    Lp.coeFn_smul (2 : ℝ) (meanOscL2 μ f),
    coeFn_meanOscL2 μ f] with y hadj hprod hsmul hmosc
  rw [hadj, hsmul, Pi.smul_apply, hmosc, smul_eq_mul, meanOsc_apply]
  have hcongr :
      ∫ x, (diffCalcDeriv μ f (y, x) - diffCalcDeriv μ f (x, y)) ∂μ =
        ∫ x, (2 * f y - 2 * f x) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hprod] with x ⟨hyx, hxy⟩
    rw [hyx, hxy]
    ring
  rw [hcongr, integral_sub (integrable_const (2 * f y)) (hf_int.const_mul 2),
    integral_const, integral_const_mul, meanVal_def]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  ring

/-- Adjoint Leibniz decomposition `2 • (fg - (fg)_Ω) = ∂*(f ∂g) + ∂*((∂f) g)` in `L²(Ω, μ)` for
`f, g ∈ L^∞(Ω, μ)`. -/
theorem two_smul_meanOscL2_lpTopMul (f g : Lp ℝ ∞ μ) :
    (2 : ℝ) • meanOscL2 μ (lpTopToL2 μ (lpTopMul f g)) =
      ContinuousLinearMap.adjoint (diffCalcDeriv μ)
        (leftMulL2 μ f (diffCalcDeriv μ (lpTopToL2 μ g))) +
      ContinuousLinearMap.adjoint (diffCalcDeriv μ)
        (rightMulL2 μ g (diffCalcDeriv μ (lpTopToL2 μ f))) := by
  rw [← adjoint_diffCalcDeriv_apply_self μ (lpTopToL2 μ (lpTopMul f g)),
    diffCalcDeriv_lpTopMul μ f g, map_add]

/-- Almost-everywhere integral formula `(-∂*(f ∂g))(y) = ∫ (f(x) + f(y))(g(x) - g(y)) dμ(x)` for
`f, g ∈ L^∞(Ω, μ)`. -/
theorem coeFn_neg_adjoint_diffCalcDeriv_leftMulL2 (f g : Lp ℝ ∞ μ) :
    (-ContinuousLinearMap.adjoint (diffCalcDeriv μ)
        (leftMulL2 μ f (diffCalcDeriv μ (lpTopToL2 μ g))) : Ω → ℝ) =ᵐ[μ]
      fun y ↦ ∫ x, (f x + f y) * (g x - g y) ∂μ := by
  let F := leftMulL2 μ f (diffCalcDeriv μ (lpTopToL2 μ g))
  have hF_ae : (F : Ω × Ω → ℝ) =ᵐ[μ.prod μ] fun p ↦ f p.1 * (g p.1 - g p.2) := by
    have hg := coeFn_lpTopToL2 μ g
    filter_upwards [coeFn_leftMulL2 μ f (diffCalcDeriv μ (lpTopToL2 μ g)),
      coeFn_diffCalcDeriv μ (lpTopToL2 μ g),
      Measure.quasiMeasurePreserving_fst.ae hg,
      Measure.quasiMeasurePreserving_snd.ae hg] with p hleft hdg hg1 hg2
    rw [hleft, hdg, hg1, hg2]
  filter_upwards [coeFn_adjoint_diffCalcDeriv μ F, ae_ae_prod_both μ hF_ae] with y hadj hprod
  rw [Pi.neg_apply, hadj, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hprod] with x ⟨hyx, hxy⟩
  rw [hyx, hxy]
  ring

/-- Almost-everywhere integral formula `(-∂*((∂f) g))(y) = ∫ (g(x) + g(y))(f(x) - f(y)) dμ(x)` for
`f, g ∈ L^∞(Ω, μ)`. -/
theorem coeFn_neg_adjoint_diffCalcDeriv_rightMulL2 (f g : Lp ℝ ∞ μ) :
    (-ContinuousLinearMap.adjoint (diffCalcDeriv μ)
        (rightMulL2 μ g (diffCalcDeriv μ (lpTopToL2 μ f))) : Ω → ℝ) =ᵐ[μ]
      fun y ↦ ∫ x, (g x + g y) * (f x - f y) ∂μ := by
  let F := rightMulL2 μ g (diffCalcDeriv μ (lpTopToL2 μ f))
  have hF_ae : (F : Ω × Ω → ℝ) =ᵐ[μ.prod μ] fun p ↦ g p.2 * (f p.1 - f p.2) := by
    have hf := coeFn_lpTopToL2 μ f
    filter_upwards [coeFn_rightMulL2 μ g (diffCalcDeriv μ (lpTopToL2 μ f)),
      coeFn_diffCalcDeriv μ (lpTopToL2 μ f),
      Measure.quasiMeasurePreserving_fst.ae hf,
      Measure.quasiMeasurePreserving_snd.ae hf] with p hright hdf hf1 hf2
    rw [hright, hdf, hf1, hf2]
  filter_upwards [coeFn_adjoint_diffCalcDeriv μ F, ae_ae_prod_both μ hF_ae] with y hadj hprod
  rw [Pi.neg_apply, hadj, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hprod] with x ⟨hyx, hxy⟩
  rw [hyx, hxy]
  ring

end ProbabilityCalculus

end DifferentialCalculus

/-! ### 4. Unit-interval witnesses for the sign discrepancies -/

section UnitIntervalCounterexample

/-- Lebesgue probability measure on the closed unit interval `[0, 1] ⊆ ℝ`. -/
noncomputable def unitIntervalProbMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)

/-- `unitIntervalProbMeasure` is a genuine probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnitIntervalProbMeasure :
    IsProbabilityMeasure unitIntervalProbMeasure where
  measure_univ := by
    rw [unitIntervalProbMeasure, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num

/-- Indicator function `1_{[0, 1/2]}` viewed in `L²([0, 1], dx)`. -/
noncomputable def halfIntervalIndicatorL2 : Lp ℝ 2 unitIntervalProbMeasure :=
  indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) (1 / 2)))
    (measure_ne_top unitIntervalProbMeasure _) (1 : ℝ)

private lemma unitIntervalProbMeasure_Icc_half :
    unitIntervalProbMeasure.real (Set.Icc (0 : ℝ) (1 / 2)) = 1 / 2 := by
  have hsub : Set.Icc (0 : ℝ) (1 / 2) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (1 / 2) :=
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (by norm_num))
  rw [measureReal_def, unitIntervalProbMeasure, Measure.restrict_apply measurableSet_Icc,
    hsub, Real.volume_Icc]
  norm_num

/-- On `([0, 1], dx)`, the `L²` variance `‖f₀ - (f₀)_Ω‖₂²` of `f₀ = 1_{[0, 1/2]}` equals `1 / 4`. -/
theorem norm_meanOscL2_halfIntervalIndicatorL2_sq :
    ‖meanOscL2 unitIntervalProbMeasure halfIntervalIndicatorL2‖ ^ 2 = 1 / 4 := by
  have hmean : meanVal unitIntervalProbMeasure halfIntervalIndicatorL2 = 1 / 2 := by
    rw [← inner_oneL2_eq_meanVal unitIntervalProbMeasure halfIntervalIndicatorL2,
      oneL2, halfIntervalIndicatorL2, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one,
      Set.univ_inter, unitIntervalProbMeasure_Icc_half]
  have hnorm_sq : ∫ x, halfIntervalIndicatorL2 x ^ 2 ∂unitIntervalProbMeasure = 1 / 2 := by
    rw [← norm_sq_eq_integral_sq halfIntervalIndicatorL2,
      ← real_inner_self_eq_norm_sq halfIntervalIndicatorL2, halfIntervalIndicatorL2,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, Set.inter_self,
      unitIntervalProbMeasure_Icc_half]
  rw [norm_meanOscL2_sq_eq_integral_sub_sq, hnorm_sq, hmean]
  norm_num

/-- The mean oscillation of `1_{[0, 1/2]}` in `L²([0, 1], dx)` is nonzero. -/
theorem meanOscL2_halfIntervalIndicatorL2_ne_zero :
    meanOscL2 unitIntervalProbMeasure halfIntervalIndicatorL2 ≠ 0 := by
  intro hzero
  have h := norm_meanOscL2_halfIntervalIndicatorL2_sq
  rw [hzero, norm_zero] at h
  norm_num at h

/-- On `([0, 1], dx)`, the indicator `f₀ = 1_{[0, 1/2]} ∈ L²` witnesses that
`∂* ∂f₀ ≠ (-2) • (f₀ - (f₀)_Ω)`, confirming that the coefficient in `∂* ∂f = +2(f - f_Ω)` cannot
be `-2`. -/
theorem adjoint_diffCalcDeriv_apply_self_ne_neg_two_smul :
    ContinuousLinearMap.adjoint (diffCalcDeriv unitIntervalProbMeasure)
        (diffCalcDeriv unitIntervalProbMeasure halfIntervalIndicatorL2) ≠
      (-2 : ℝ) • meanOscL2 unitIntervalProbMeasure halfIntervalIndicatorL2 := by
  rw [adjoint_diffCalcDeriv_apply_self]
  intro heq
  have hzero : (4 : ℝ) • meanOscL2 unitIntervalProbMeasure halfIntervalIndicatorL2 = 0 := by
    calc
      (4 : ℝ) • meanOscL2 unitIntervalProbMeasure halfIntervalIndicatorL2
        = (2 : ℝ) • meanOscL2 unitIntervalProbMeasure halfIntervalIndicatorL2 -
            (-2 : ℝ) • meanOscL2 unitIntervalProbMeasure halfIntervalIndicatorL2 := by
              rw [← sub_smul]
              norm_num
      _ = 0 := sub_eq_zero.mpr heq
  rcases smul_eq_zero.mp hzero with h4 | hm
  · norm_num at h4
  · exact meanOscL2_halfIntervalIndicatorL2_ne_zero hm

/-- On `([0, 1], dx)`, bounded functions `f₀ = 1_{[0, 1/2]}`, `g₀ = 1`, and `h₀ = f₀` satisfy all
hypotheses `f₀, g₀ ∈ L^∞` and `h₀ ∈ L¹`, while
`∫ (f₀ g₀ - (f₀ g₀)_Ω) h₀ dμ₀ = +1/4 ≠ -1/4 = ∬ (f₀(x)g₀(x) - f₀(y)g₀(y)) h₀(y) d(μ₀ ⊗ μ₀)`. -/
theorem integral_meanOsc_mul_ne_prod_unnegated :
    ∃ f g h : ℝ → ℝ,
      MemLp f ∞ unitIntervalProbMeasure ∧
      MemLp g ∞ unitIntervalProbMeasure ∧
      Integrable h unitIntervalProbMeasure ∧
      (∫ y, meanOsc unitIntervalProbMeasure (fun x ↦ f x * g x) y * h y
          ∂unitIntervalProbMeasure) ≠
        ∫ p : ℝ × ℝ, (f p.1 * g p.1 - f p.2 * g p.2) * h p.2
          ∂(unitIntervalProbMeasure.prod unitIntervalProbMeasure) := by
  let s : Set ℝ := Set.Icc (0 : ℝ) (1 / 2)
  have hs : MeasurableSet s := measurableSet_Icc
  let f : ℝ → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  let g : ℝ → ℝ := fun _ ↦ (1 : ℝ)
  have hf_top : MemLp f ∞ unitIntervalProbMeasure := by
    refine memLp_top_of_bound (measurable_const.indicator hs).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ s <;> simp [f, hx]
  have hg_top : MemLp g ∞ unitIntervalProbMeasure := memLp_top_const (1 : ℝ)
  have hf_int : Integrable f unitIntervalProbMeasure := hf_top.integrable le_top
  refine ⟨f, g, f, hf_top, hg_top, hf_int, ?_⟩
  have hneg := neg_integral_meanOsc_mul_eq_prod_of_memLp_top hf_top hg_top hf_int
  have h_fg : (fun x ↦ f x * g x) = f := by
    ext x
    simp [g]
  have h_int_f : ∫ x, f x ∂unitIntervalProbMeasure = 1 / 2 := by
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one,
      unitIntervalProbMeasure_Icc_half]
  have hlhs :
      ∫ y, meanOsc unitIntervalProbMeasure (fun x ↦ f x * g x) y * f y
          ∂unitIntervalProbMeasure = 1 / 4 := by
    have heq_int :
        (fun y ↦ meanOsc unitIntervalProbMeasure (fun x ↦ f x * g x) y * f y) =
          fun y ↦ f y - meanVal unitIntervalProbMeasure f * f y := by
      ext y
      have hfy : f y * f y = f y := by
        by_cases hy : y ∈ s <;> simp [f, hy]
      rw [h_fg, meanOsc_apply, sub_mul, hfy]
    rw [integral_congr_ae (Filter.Eventually.of_forall (congrFun heq_int)),
      integral_sub hf_int (hf_int.const_mul _), integral_const_mul, meanVal_def, h_int_f]
    norm_num
  intro heq
  rw [hlhs] at hneg heq
  linarith

end UnitIntervalCounterexample

end Papers.arxiv_1708_09263
