module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arezoo Khatibi, Omid Khatibi, "Criteria for
   the Application of Double Exponential Transformation", arXiv:1704.05752 (v2),
   https://arxiv.org/abs/1704.05752. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Papers.arxiv_1704_05752.OouraMori
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Double-Exponential Quadrature, Sinc-Galerkin Error Comparison, and Benchmark Integrals

This module formalizes Sections 1, 2, and 3 of Arezoo Khatibi and Omid Khatibi,
*Criteria for the Application of Double Exponential Transformation* (`arXiv:1704.05752v2`):

1. **Double-exponential quadrature and change of variables**: infinite and asymmetrically truncated
   double-exponential trapezoidal sums (`deTrapezoidalInf`, `deTrapezoidalTrunc`), node count
   combinatorics (`deTrapezoidalTrunc_nodeCount`, `deTrapezoidalTrunc_nodeCount_example`),
   pointwise double-exponential decay (`HasDoubleExpPointwiseDecay`), improper Lebesgue
   change-of-variables (`integral_deTransform_eq`, `integrable_deTransform_iff`), and the
   $\tanh\text{--}\sinh$ specialization on $(-1, 1)$ and $(a, b)$ (`deUnitMap`, `deUnitDeriv`,
   `deAbscissa`, `deWeight`, `deQuadTrunc`, `tanhSinhTrapezoidalTrunc`,
   `tanhSinhTrapezoidalTrunc_symm_eq`, `integral_tanhSinh_eq`, `deUnitDeriv_doubleExp_decay`).
2. **Sinc-Galerkin error comparison**: cardinal Sinc basis functions (`sincBasis`),
   $(2n + 1)$-node Sinc-Galerkin approximations (`sincGalerkinApprox`), single- and
   double-exponential solution decay (`HasSingleExpDecay`, `HasDoubleExpDecay`,
   `HasDoubleExpDecay.to_singleExpDecay`), quadratic-discriminant exponential growth (`exp_gt_mul`),
   asymptotic domination of the double-exponential error bound over the single-exponential error
   bound (`exists_deErrorBound_lt_seErrorBound`, `deErrorBound_lt_seErrorBound`,
   `tendsto_deErrorBound_div_seErrorBound_zero`, `abs_sub_lt_seErrorBound_of_deEstimate`), and a
   sharpness counterexample showing that bound domination does not force actual pointwise error
   domination (`actualError_comparison_counterexample`).
3. **Numerical experience benchmark integrals**: interval integrability and exact analytical
   evaluations or bounds for the four benchmark integrals `numExpIntegral₁`, `numExpIntegral₂`,
   `numExpIntegral₃`, and `numExpIntegral₄`, together with the double-exponential pullback identity
   `dePullback_numExpIntegral₁_eq`.

## Main declarations

- `Papers.arxiv_1704_05752.deTrapezoidalInf`, `Papers.arxiv_1704_05752.deTrapezoidalTrunc`,
  `Papers.arxiv_1704_05752.deTrapezoidalTrunc_nodeCount`,
  `Papers.arxiv_1704_05752.HasDoubleExpPointwiseDecay`,
  `Papers.arxiv_1704_05752.integral_deTransform_eq`,
  `Papers.arxiv_1704_05752.integrable_deTransform_iff`,
  `Papers.arxiv_1704_05752.deUnitMap`, `Papers.arxiv_1704_05752.deUnitDeriv`,
  `Papers.arxiv_1704_05752.deAbscissa`, `Papers.arxiv_1704_05752.deWeight`,
  `Papers.arxiv_1704_05752.deQuadTrunc`,
  `Papers.arxiv_1704_05752.tanhSinhTrapezoidalTrunc`,
  `Papers.arxiv_1704_05752.tanhSinhTrapezoidalTrunc_symm_eq`,
  `Papers.arxiv_1704_05752.integral_tanhSinh_eq`,
  `Papers.arxiv_1704_05752.deUnitDeriv_doubleExp_decay`.
- `Papers.arxiv_1704_05752.sincBasis`, `Papers.arxiv_1704_05752.sincBasis_zero_node`,
  `Papers.arxiv_1704_05752.sincBasis_of_ne`, `Papers.arxiv_1704_05752.sincBasis_intCast`,
  `Papers.arxiv_1704_05752.sincGalerkinApprox`,
  `Papers.arxiv_1704_05752.sincGalerkinApprox_nodeCount`,
  `Papers.arxiv_1704_05752.HasSingleExpDecay`, `Papers.arxiv_1704_05752.HasDoubleExpDecay`,
  `Papers.arxiv_1704_05752.HasDoubleExpDecay.to_singleExpDecay`,
  `Papers.arxiv_1704_05752.seErrorBound`, `Papers.arxiv_1704_05752.deErrorBound`,
  `Papers.arxiv_1704_05752.exp_gt_mul`,
  `Papers.arxiv_1704_05752.exists_deErrorBound_lt_seErrorBound`,
  `Papers.arxiv_1704_05752.deErrorBound_lt_seErrorBound`,
  `Papers.arxiv_1704_05752.tendsto_deErrorBound_div_seErrorBound_zero`,
  `Papers.arxiv_1704_05752.abs_sub_lt_seErrorBound_of_deEstimate`,
  `Papers.arxiv_1704_05752.actualError_comparison_counterexample`.
- `Papers.arxiv_1704_05752.numExpIntegral₁`, `Papers.arxiv_1704_05752.numExpIntegral₁_def`,
  `Papers.arxiv_1704_05752.numExpIntegral₂`, `Papers.arxiv_1704_05752.numExpIntegral₂_def`,
  `Papers.arxiv_1704_05752.numExpIntegral₃`, `Papers.arxiv_1704_05752.numExpIntegral₃_def`,
  `Papers.arxiv_1704_05752.numExpIntegral₄`, `Papers.arxiv_1704_05752.numExpIntegral₄_def`,
  `Papers.arxiv_1704_05752.intervalIntegrable_numExpIntegral₁`,
  `Papers.arxiv_1704_05752.intervalIntegrable_numExpIntegral₂`,
  `Papers.arxiv_1704_05752.intervalIntegrable_numExpIntegral₃`,
  `Papers.arxiv_1704_05752.intervalIntegrable_numExpIntegral₄`,
  `Papers.arxiv_1704_05752.numExpIntegral₁_eq`,
  `Papers.arxiv_1704_05752.dePullback_numExpIntegral₁_eq`,
  `Papers.arxiv_1704_05752.numExpIntegral₂_eq`,
  `Papers.arxiv_1704_05752.abs_numExpIntegral₃_le`,
  `Papers.arxiv_1704_05752.numExpIntegral₄_eq`.

## Source correspondence

- `arXiv:1704.05752v2`:
  - Section 1 (`Conception of Double Exponential Transformation`): Equations (1.1)–(1.10).
  - Section 2 (`Numerical Experience and Comparison between D.E Approximation Error and S.E
    Transformation Approximation Error in Sinc Theory`): Theorem 2.1, Lemma 2.2, and Lemma 2.3.
  - Section 3 (`NUMERICAL EXPERIENCE`): Table 1 benchmark integrals $I_1, I_2, I_3, I_4$.

## Implementation notes

- In Section 2, Theorem 2.1 states that a double-exponentially decaying solution has smaller
  Sinc-Galerkin approximation error than a single-exponentially decaying solution, whereas the
  proof establishes that the double-exponential upper bound `deErrorBound` is asymptotically
  smaller than the single-exponential upper bound `seErrorBound`. As witnessed by
  `actualError_comparison_counterexample`, two error estimates satisfying both bounds need not
  satisfy the reverse inequality for the actual pointwise errors.
-/

public section

noncomputable section

namespace Papers.arxiv_1704_05752

open Filter MeasureTheory Set intervalIntegral
open scoped Topology Real

/-! ### Section 1: Conception of Double Exponential Transformation -/

/-- Infinite trapezoidal rule applied to the variable-transformed integrand
$f(\varphi(t))\varphi'(t)$ with mesh size $h$. -/
@[expose]
def deTrapezoidalInf (f φ φ' : ℝ → ℝ) (h : ℝ) : ℝ :=
  h * ∑' k : ℤ, f (φ (k * h)) * φ' (k * h)

/-- Defining formula for `deTrapezoidalInf`. -/
theorem deTrapezoidalInf_def (f φ φ' : ℝ → ℝ) (h : ℝ) :
    deTrapezoidalInf f φ φ' h = h * ∑' k : ℤ, f (φ (k * h)) * φ' (k * h) := rfl

/-- Infinite double-exponential trapezoidal rule vanishes on the zero integrand. -/
@[simp, grind =]
theorem deTrapezoidalInf_zero_left (φ φ' : ℝ → ℝ) (h : ℝ) :
    deTrapezoidalInf (fun _ ↦ 0) φ φ' h = 0 := by
  simp [deTrapezoidalInf]

/-- Infinite double-exponential trapezoidal rule vanishes at mesh size zero. -/
@[simp, grind =]
theorem deTrapezoidalInf_zero_right (f φ φ' : ℝ → ℝ) :
    deTrapezoidalInf f φ φ' 0 = 0 := by
  simp [deTrapezoidalInf]

/-- Truncated double-exponential trapezoidal rule summing over integer indices
$k \in [-N^-, N^+]$. -/
@[expose]
def deTrapezoidalTrunc (f φ φ' : ℝ → ℝ) (h : ℝ) (NMinus NPlus : ℕ) : ℝ :=
  h * ∑ k ∈ Finset.Icc (-(NMinus : ℤ)) (NPlus : ℤ), f (φ (k * h)) * φ' (k * h)

/-- Defining formula for `deTrapezoidalTrunc`. -/
theorem deTrapezoidalTrunc_def (f φ φ' : ℝ → ℝ) (h : ℝ) (NMinus NPlus : ℕ) :
    deTrapezoidalTrunc f φ φ' h NMinus NPlus =
      h * ∑ k ∈ Finset.Icc (-(NMinus : ℤ)) (NPlus : ℤ), f (φ (k * h)) * φ' (k * h) := rfl

/-- Truncated double-exponential trapezoidal rule vanishes on the zero integrand. -/
@[simp, grind =]
theorem deTrapezoidalTrunc_zero_left (φ φ' : ℝ → ℝ) (h : ℝ) (NMinus NPlus : ℕ) :
    deTrapezoidalTrunc (fun _ ↦ 0) φ φ' h NMinus NPlus = 0 := by
  simp [deTrapezoidalTrunc]

/-- Truncated double-exponential trapezoidal rule vanishes at mesh size zero. -/
@[simp, grind =]
theorem deTrapezoidalTrunc_zero_right (f φ φ' : ℝ → ℝ) (NMinus NPlus : ℕ) :
    deTrapezoidalTrunc f φ φ' 0 NMinus NPlus = 0 := by
  simp [deTrapezoidalTrunc]

/-- Number of quadrature nodes in the asymmetric index range $[-N^-, N^+]$ equals
$N^+ + N^- + 1$. -/
theorem deTrapezoidalTrunc_nodeCount (NMinus NPlus : ℕ) :
    (Finset.Icc (-(NMinus : ℤ)) (NPlus : ℤ)).card = NPlus + NMinus + 1 := by
  rw [Int.card_Icc]
  omega

/-- Concrete $30$-node quadrature count example with $N^- = 14$ and $N^+ = 15$. -/
theorem deTrapezoidalTrunc_nodeCount_example :
    (Finset.Icc (-14 : ℤ) 15).card = 30 := by
  simp

/-- Pointwise double-exponential decay bound $|g(t)| \le D \exp(-c \exp |t|)$ for all
$t \in \mathbb{R}$. -/
@[expose]
def HasDoubleExpPointwiseDecay (g : ℝ → ℝ) (D c : ℝ) : Prop :=
  ∀ t : ℝ, |g t| ≤ D * Real.exp (-c * Real.exp |t|)

/-- Defining predicate formula for `HasDoubleExpPointwiseDecay`. -/
theorem hasDoubleExpPointwiseDecay_def (g : ℝ → ℝ) (D c : ℝ) :
    HasDoubleExpPointwiseDecay g D c =
      (∀ t : ℝ, |g t| ≤ D * Real.exp (-c * Real.exp |t|)) := rfl

/-- Characterization of `HasDoubleExpPointwiseDecay`. -/
theorem hasDoubleExpPointwiseDecay_iff {g : ℝ → ℝ} {D c : ℝ} :
    HasDoubleExpPointwiseDecay g D c ↔
      ∀ t : ℝ, |g t| ≤ D * Real.exp (-c * Real.exp |t|) := Iff.rfl

/-- Improper Lebesgue change-of-variables identity on $(a, b)$ ($a < b$) for a strictly increasing
differentiable map $\varphi : \mathbb{R} \to \mathbb{R}$ with $\mathrm{range}(\varphi) = (a, b)$. -/
theorem integral_deTransform_eq {a b : ℝ} (hab : a < b) {φ φ' : ℝ → ℝ}
    (hφ_mono : StrictMono φ) (hφ_range : Set.range φ = Set.Ioo a b)
    (hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (f : ℝ → ℝ) :
    (∫ t : ℝ, f (φ t) * φ' t) = ∫ x in a..b, f x := by
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn
    MeasurableSet.univ (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt)
    (hφ_mono.monotone.monotoneOn univ) f
  rw [image_univ, hφ_range, setIntegral_univ, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab.le] at h
  simpa only [smul_eq_mul, mul_comm (φ' _)] using h.symm

/-- Integrability pullback equivalence on $(a, b)$ for a strictly increasing differentiable map
$\varphi : \mathbb{R} \to \mathbb{R}$ with $\mathrm{range}(\varphi) = (a, b)$. -/
theorem integrable_deTransform_iff {a b : ℝ} {φ φ' : ℝ → ℝ}
    (hφ_mono : StrictMono φ) (hφ_range : Set.range φ = Set.Ioo a b)
    (hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (f : ℝ → ℝ) :
    Integrable (fun t : ℝ ↦ f (φ t) * φ' t) ↔ IntegrableOn f (Set.Ioo a b) := by
  have h := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    MeasurableSet.univ (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt)
    (hφ_mono.monotone.monotoneOn univ) f
  rw [image_univ, hφ_range, integrableOn_univ] at h
  simpa only [smul_eq_mul, mul_comm (φ' _)] using h.symm

/-- Unit-interval Takahasi–Mori double-exponential map
$\psi(t) = \tanh(\frac{\pi}{2} \sinh t)$. -/
@[expose]
def deUnitMap (t : ℝ) : ℝ :=
  Real.tanh (Real.pi / 2 * Real.sinh t)

/-- Derivative of `deUnitMap`:
$\psi'(t) = \frac{\frac{\pi}{2} \cosh t}{\cosh^2(\frac{\pi}{2} \sinh t)}$. -/
@[expose]
def deUnitDeriv (t : ℝ) : ℝ :=
  (Real.pi / 2 * Real.cosh t) / (Real.cosh (Real.pi / 2 * Real.sinh t)) ^ 2

/-- Double-exponential abscissa on $(a, b)$:
$x_{a, b}(t) = \frac{a + b}{2} + \frac{b - a}{2} \psi(t)$. -/
@[expose]
def deAbscissa (a b t : ℝ) : ℝ :=
  (a + b) / 2 + (b - a) / 2 * deUnitMap t

/-- Double-exponential quadrature weight on $(a, b)$:
$w_{a, b}(t) = \frac{b - a}{2} \psi'(t)$. -/
@[expose]
def deWeight (a b t : ℝ) : ℝ :=
  (b - a) / 2 * deUnitDeriv t

/-- Symmetric $(2N + 1)$-node Takahasi–Mori double-exponential quadrature rule on $[a, b]$. -/
@[expose]
def deQuadTrunc (f : ℝ → ℝ) (a b h : ℝ) (N : ℕ) : ℝ :=
  h * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (deAbscissa a b (k * h)) * deWeight a b (k * h)

/-- Defining formula for `deUnitMap`. -/
theorem deUnitMap_def (t : ℝ) : deUnitMap t = Real.tanh (Real.pi / 2 * Real.sinh t) := rfl

/-- Defining formula for `deUnitDeriv`. -/
theorem deUnitDeriv_def (t : ℝ) :
    deUnitDeriv t =
      (Real.pi / 2 * Real.cosh t) / (Real.cosh (Real.pi / 2 * Real.sinh t)) ^ 2 := rfl

/-- Defining formula for `deAbscissa`. -/
theorem deAbscissa_def (a b t : ℝ) :
    deAbscissa a b t = (a + b) / 2 + (b - a) / 2 * deUnitMap t := rfl

/-- Defining formula for `deWeight`. -/
theorem deWeight_def (a b t : ℝ) :
    deWeight a b t = (b - a) / 2 * deUnitDeriv t := rfl

/-- Defining formula for `deQuadTrunc`. -/
theorem deQuadTrunc_def (f : ℝ → ℝ) (a b h : ℝ) (N : ℕ) :
    deQuadTrunc f a b h N =
      h * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        f (deAbscissa a b (k * h)) * deWeight a b (k * h) := rfl

/-- `deUnitMap` is odd. -/
@[simp, grind =]
theorem deUnitMap_neg (t : ℝ) : deUnitMap (-t) = -deUnitMap t := by
  simp [deUnitMap]

/-- `deUnitMap t` lies strictly inside $(-1, 1)$ for every $t \in \mathbb{R}$. -/
theorem deUnitMap_mem_Ioo (t : ℝ) : deUnitMap t ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

/-- `deUnitDeriv t` is strictly positive for every $t \in \mathbb{R}$. -/
theorem deUnitDeriv_pos (t : ℝ) : 0 < deUnitDeriv t :=
  div_pos (mul_pos (div_pos Real.pi_pos zero_lt_two) (Real.cosh_pos t))
    (pow_pos (Real.cosh_pos _) 2)

/-- For $a < b$, `deAbscissa a b t` lies strictly inside $(a, b)$ for all $t \in \mathbb{R}$. -/
theorem deAbscissa_mem_Ioo {a b : ℝ} (hab : a < b) (t : ℝ) :
    deAbscissa a b t ∈ Set.Ioo a b := by
  have h := deUnitMap_mem_Ioo t
  rw [deAbscissa_def, Set.mem_Ioo] at *
  exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩

/-- For $a < b$, `deWeight a b t` is strictly positive for all $t \in \mathbb{R}$. -/
theorem deWeight_pos {a b : ℝ} (hab : a < b) (t : ℝ) : 0 < deWeight a b t :=
  mul_pos (div_pos (sub_pos.mpr hab) zero_lt_two) (deUnitDeriv_pos t)

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / (Real.cosh x) ^ 2) x := by
  rw [funext Real.tanh_eq_sinh_div_cosh]
  refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').congr_deriv
    ?_
  have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  have hnum : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    rw [← sq, ← sq, hsq]
  rw [hnum]

private lemma strictMono_tanh : StrictMono Real.tanh :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_tanh x).deriv]
    positivity

private lemma contDiff_tanh {n : WithTop ℕ∞} : ContDiff ℝ n Real.tanh := by
  rw [funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have heq : ∀ x : ℝ, Real.tanh x = (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) := by
    intro x
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      show -2 * x = -(x + x) by ring, Real.exp_neg (x + x), Real.exp_add, Real.exp_neg]
    have hexp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    have hden1 : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
    have hden2 : 1 + (Real.exp x * Real.exp x)⁻¹ ≠ 0 := by positivity
    field_simp [hexp, hden1, hden2]
  have hlim : Tendsto (fun x : ℝ ↦ Real.exp (-2 * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
  have hdiv : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)))
      atTop (𝓝 ((1 - 0) / (1 + 0))) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hlim) (by norm_num)
  rw [sub_zero, add_zero, div_one] at hdiv
  exact hdiv.congr fun x ↦ (heq x).symm

/-- `deUnitMap` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_deUnitMap : StrictMono deUnitMap :=
  strictMono_tanh.comp
    ((strictMono_mul_left_of_pos (div_pos Real.pi_pos zero_lt_two)).comp Real.sinh_strictMono)

/-- For $a < b$, `deAbscissa a b` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_deAbscissa {a b : ℝ} (hab : a < b) : StrictMono (deAbscissa a b) :=
  fun _ _ h ↦ by
    rw [deAbscissa_def, deAbscissa_def]
    linarith [mul_lt_mul_of_pos_left (strictMono_deUnitMap h)
      (div_pos (sub_pos.mpr hab) zero_lt_two)]

/-- `deUnitMap t` tends to $1$ as $t \to +\infty$. -/
theorem tendsto_deUnitMap_atTop : Tendsto deUnitMap atTop (𝓝 1) :=
  tendsto_tanh_atTop.comp
    (Real.sinhOrderIso.tendsto_atTop.const_mul_atTop' (div_pos Real.pi_pos zero_lt_two))

/-- `deUnitMap t` tends to $-1$ as $t \to -\infty$. -/
theorem tendsto_deUnitMap_atBot : Tendsto deUnitMap atBot (𝓝 (-1)) := by
  simpa [deUnitMap_neg, Function.comp_def] using
    (tendsto_deUnitMap_atTop.comp tendsto_neg_atBot_atTop).neg

/-- `deUnitMap` has derivative `deUnitDeriv t` at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_deUnitMap (t : ℝ) : HasDerivAt deUnitMap (deUnitDeriv t) t :=
  ((hasDerivAt_tanh (Real.pi / 2 * Real.sinh t)).comp t
    ((Real.hasDerivAt_sinh t).const_mul (Real.pi / 2))).congr_deriv (by rw [deUnitDeriv_def]; ring)

/-- `deAbscissa a b` has derivative `deWeight a b t` at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_deAbscissa (a b t : ℝ) : HasDerivAt (deAbscissa a b) (deWeight a b t) t := by
  rw [funext (deAbscissa_def a b), deWeight_def]
  exact ((hasDerivAt_deUnitMap t).const_mul ((b - a) / 2)).const_add ((a + b) / 2)

/-- `deUnitMap` is smooth ($C^\infty$) on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_deUnitMap {n : WithTop ℕ∞} : ContDiff ℝ n deUnitMap :=
  contDiff_tanh.comp (contDiff_const.mul Real.contDiff_sinh)

/-- `deAbscissa a b` is smooth ($C^\infty$) on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_deAbscissa {n : WithTop ℕ∞} (a b : ℝ) : ContDiff ℝ n (deAbscissa a b) :=
  contDiff_const.add (contDiff_const.mul contDiff_deUnitMap)

/-- The range of `deUnitMap` on $\mathbb{R}$ equals $(-1, 1)$. -/
theorem range_deUnitMap : Set.range deUnitMap = Set.Ioo (-1 : ℝ) 1 := by
  ext y
  refine ⟨by rintro ⟨t, rfl⟩; exact deUnitMap_mem_Ioo t, fun hy ↦ ?_⟩
  obtain ⟨a, ha⟩ := (tendsto_deUnitMap_atBot.eventually (eventually_lt_nhds hy.1)).exists
  obtain ⟨b, hb⟩ := (tendsto_deUnitMap_atTop.eventually (eventually_gt_nhds hy.2)).exists
  have hab : a ≤ b := strictMono_deUnitMap.le_iff_le.mp (ha.le.trans hb.le)
  have hcont : Continuous deUnitMap := (contDiff_deUnitMap (n := 1)).continuous
  exact image_subset_range _ _
    (intermediate_value_Icc hab hcont.continuousOn ⟨ha.le, hb.le⟩)

/-- For $a < b$, the range of `deAbscissa a b` on $\mathbb{R}$ equals $(a, b)$. -/
theorem range_deAbscissa {a b : ℝ} (hab : a < b) : Set.range (deAbscissa a b) = Set.Ioo a b := by
  ext x
  refine ⟨by rintro ⟨t, rfl⟩; exact deAbscissa_mem_Ioo hab t, fun hx ↦ ?_⟩
  have hy : (2 * x - (a + b)) / (b - a) ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [Set.mem_Ioo, lt_div_iff₀ (sub_pos.mpr hab), div_lt_iff₀ (sub_pos.mpr hab)]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [← range_deUnitMap] at hy
  obtain ⟨t, ht⟩ := hy
  refine ⟨t, ?_⟩
  rw [deAbscissa_def, ht]
  field_simp [(sub_pos.mpr hab).ne']
  ring

/-- Improper Takahasi–Mori double-exponential change-of-variables formula on $(a, b)$ ($a < b$). -/
theorem integral_dePullback_eq_intervalIntegral {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    (∫ t : ℝ, f (deAbscissa a b t) * deWeight a b t) = ∫ x in a..b, f x :=
  integral_deTransform_eq hab (strictMono_deAbscissa hab) (range_deAbscissa hab)
    (hasDerivAt_deAbscissa a b) f

/-- Hyperbolic-exponential upper bound
$\psi'(t) \le 2 \pi \cosh t \exp(-\pi |\sinh t|)$. -/
theorem deUnitDeriv_le_two_pi_cosh_mul_exp (t : ℝ) :
    deUnitDeriv t ≤ 2 * Real.pi * Real.cosh t * Real.exp (-Real.pi * |Real.sinh t|) := by
  set u : ℝ := Real.pi / 2 * Real.sinh t
  have hcosh_ge : Real.exp |u| / 2 ≤ Real.cosh u := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    linarith [Real.exp_pos (-|u|)]
  have hcosh_sq : Real.exp (2 * |u|) / 4 ≤ (Real.cosh u) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ Real.exp |u| / 2) hcosh_ge 2
    have hexp : (Real.exp |u|) ^ 2 = Real.exp (2 * |u|) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    linarith [show (Real.exp |u| / 2) ^ 2 = Real.exp (2 * |u|) / 4 by rw [div_pow, hexp]; norm_num]
  have h2u : 2 * |u| = Real.pi * |Real.sinh t| := by
    dsimp [u]
    rw [abs_mul, abs_of_pos (div_pos Real.pi_pos zero_lt_two)]
    ring
  rw [deUnitDeriv_def]
  change (Real.pi / 2 * Real.cosh t) / (Real.cosh u) ^ 2 ≤ _
  calc (Real.pi / 2 * Real.cosh t) / (Real.cosh u) ^ 2
      ≤ (Real.pi / 2 * Real.cosh t) / (Real.exp (2 * |u|) / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hcosh_sq
    _ = 2 * Real.pi * Real.cosh t * Real.exp (-Real.pi * |Real.sinh t|) := by
        rw [h2u, neg_mul, Real.exp_neg, ← div_eq_mul_inv]
        ring

/-- Truncated $\tanh\text{--}\sinh$ double-exponential quadrature rule on $[-1, 1]$ over
$k \in [-N^-, N^+]$. -/
@[expose]
def tanhSinhTrapezoidalTrunc (f : ℝ → ℝ) (h : ℝ) (NMinus NPlus : ℕ) : ℝ :=
  deTrapezoidalTrunc f deUnitMap deUnitDeriv h NMinus NPlus

/-- Defining formula for `tanhSinhTrapezoidalTrunc`. -/
theorem tanhSinhTrapezoidalTrunc_def (f : ℝ → ℝ) (h : ℝ) (NMinus NPlus : ℕ) :
    tanhSinhTrapezoidalTrunc f h NMinus NPlus =
      h * ∑ k ∈ Finset.Icc (-(NMinus : ℤ)) (NPlus : ℤ),
        f (deUnitMap (k * h)) * deUnitDeriv (k * h) := rfl

private lemma deAbscissa_neg_one_one (t : ℝ) :
    deAbscissa (-1) 1 t = deUnitMap t := by
  rw [deAbscissa_def]; ring

private lemma deWeight_neg_one_one (t : ℝ) :
    deWeight (-1) 1 t = deUnitDeriv t := by
  rw [deWeight_def]; ring

/-- Symmetric truncation $N^- = N^+ = N$ of `tanhSinhTrapezoidalTrunc` agrees with
`deQuadTrunc f (-1) 1 h N`. -/
theorem tanhSinhTrapezoidalTrunc_symm_eq (f : ℝ → ℝ) (h : ℝ) (N : ℕ) :
    tanhSinhTrapezoidalTrunc f h N N = deQuadTrunc f (-1) 1 h N := by
  simp [tanhSinhTrapezoidalTrunc_def, deQuadTrunc_def,
    deAbscissa_neg_one_one, deWeight_neg_one_one]

/-- Improper $\tanh\text{--}\sinh$ change-of-variables formula over $(-1, 1)$. -/
theorem integral_tanhSinh_eq (f : ℝ → ℝ) :
    (∫ t : ℝ, f (deUnitMap t) * deUnitDeriv t) =
      ∫ x in (-1 : ℝ)..1, f x := by
  have h := integral_dePullback_eq_intervalIntegral (by norm_num : (-1 : ℝ) < 1) f
  simpa only [deAbscissa_neg_one_one, deWeight_neg_one_one] using h

private lemma two_mul_le_exp_three_quarters_mul {u : ℝ} (hu : 0 ≤ u) :
    2 * u ≤ Real.exp ((3 / 4 : ℝ) * u) := by
  have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) hu) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  have hpoly : 2 * u ≤
      1 + ((3 / 4 : ℝ) * u) ^ 1 / 1 + ((3 / 4 : ℝ) * u) ^ 2 / 2 +
        ((3 / 4 : ℝ) * u) ^ 3 / 6 + ((3 / 4 : ℝ) * u) ^ 4 / 24 := by
    have hsos : 0 ≤ 3 * (3 * u ^ 2 + 8 * u - 16) ^ 2 + 672 * (u - 4 / 3) ^ 2 + 256 / 3 := by
      positivity
    linarith
  exact hpoly.trans (by simpa using hsum)

/-- Explicit double-exponential pointwise decay of the $\tanh\text{--}\sinh$ weight derivative
`deUnitDeriv` on $\mathbb{R}$. -/
theorem deUnitDeriv_doubleExp_decay :
    HasDoubleExpPointwiseDecay deUnitDeriv
      (Real.pi * Real.exp (Real.pi / 2)) (Real.pi / 4) := by
  intro t
  rw [abs_of_pos (deUnitDeriv_pos t)]
  refine (deUnitDeriv_le_two_pi_cosh_mul_exp t).trans ?_
  set u : ℝ := Real.exp |t|
  have hu_ge : 1 ≤ u := Real.one_le_exp (abs_nonneg t)
  have hu_pos : 0 < u := Real.exp_pos |t|
  have hinv_le : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu_ge
  have hcosh_le : Real.cosh t ≤ u := by
    rw [← Real.cosh_abs, Real.cosh_eq, Real.exp_neg]
    change (u + u⁻¹) / 2 ≤ u
    linarith
  have hsinh_ge : (u - 1) / 2 ≤ |Real.sinh t| := by
    have h_abs_sinh : |Real.sinh t| = Real.sinh |t| := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht, abs_of_nonneg (Real.sinh_nonneg_iff.mpr ht)]
      · rw [abs_of_nonpos ht, ← abs_neg (Real.sinh t), ← Real.sinh_neg,
          abs_of_nonneg (Real.sinh_nonneg_iff.mpr (neg_nonneg.mpr ht))]
    rw [h_abs_sinh, Real.sinh_eq, Real.exp_neg]
    change (u - 1) / 2 ≤ (u - u⁻¹) / 2
    linarith
  have hexp_sinh : Real.exp (-Real.pi * |Real.sinh t|) ≤
      Real.exp (Real.pi / 2) * Real.exp (-(Real.pi / 2) * u) := by
    have harg : -Real.pi * |Real.sinh t| ≤ Real.pi / 2 + -(Real.pi / 2) * u := by
      have hm := mul_le_mul_of_nonneg_left hsinh_ge Real.pi_pos.le
      linarith
    exact (Real.exp_le_exp.mpr harg).trans_eq (Real.exp_add _ _)
  have h2u_le : 2 * u ≤ Real.exp ((Real.pi / 4) * u) := by
    refine (two_mul_le_exp_three_quarters_mul hu_pos.le).trans (Real.exp_le_exp.mpr ?_)
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hprod1 : 2 * Real.pi * Real.cosh t * Real.exp (-Real.pi * |Real.sinh t|) ≤
      Real.pi * Real.exp (Real.pi / 2) * (2 * u * Real.exp (-(Real.pi / 2) * u)) := by
    have h1 : 2 * Real.pi * Real.cosh t ≤ 2 * Real.pi * u :=
      mul_le_mul_of_nonneg_left hcosh_le (by positivity)
    exact (mul_le_mul h1 hexp_sinh (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have hprod2 : 2 * u * Real.exp (-(Real.pi / 2) * u) ≤ Real.exp (-(Real.pi / 4) * u) := by
    calc 2 * u * Real.exp (-(Real.pi / 2) * u)
        ≤ Real.exp ((Real.pi / 4) * u) * Real.exp (-(Real.pi / 2) * u) :=
          mul_le_mul_of_nonneg_right h2u_le (Real.exp_pos _).le
      _ = Real.exp (-(Real.pi / 4) * u) := by
          rw [← Real.exp_add]; congr 1; ring
  exact hprod1.trans (mul_le_mul_of_nonneg_left hprod2 (by positivity))

/-! ### Section 2: Sinc-Galerkin Error Comparison -/

/-- Normalized cardinal Sinc basis function $S(k, h)(t) = \mathrm{sinc}((t - k h) / h)$. -/
@[expose]
def sincBasis (k : ℤ) (h t : ℝ) : ℝ :=
  Real.sinc (Real.pi * ((t - k * h) / h))

/-- Defining formula for `sincBasis`. -/
theorem sincBasis_def (k : ℤ) (h t : ℝ) :
    sincBasis k h t = Real.sinc (Real.pi * ((t - k * h) / h)) := rfl

/-- Cardinal value of `sincBasis k h` at its own node $t = k h$. -/
@[simp, grind =]
theorem sincBasis_zero_node (k : ℤ) (h : ℝ) : sincBasis k h (k * h) = 1 := by
  simp [sincBasis]

/-- Off-node trigonometric quotient formula for `sincBasis k h t` when $h \ne 0$ and
$t \ne k h$. -/
theorem sincBasis_of_ne {k : ℤ} {h t : ℝ} (hh : h ≠ 0) (ht : t ≠ k * h) :
    sincBasis k h t = Real.sin (Real.pi / h * (t - k * h)) / (Real.pi / h * (t - k * h)) := by
  rw [sincBasis_def,
    Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (div_ne_zero (sub_ne_zero.mpr ht) hh))]
  have harg : Real.pi * ((t - (k : ℝ) * h) / h) = Real.pi / h * (t - (k : ℝ) * h) := by ring
  rw [harg]

/-- Kronecker delta property of `sincBasis` across grid nodes $t = m h$ for $h \ne 0$. -/
theorem sincBasis_intCast {k m : ℤ} {h : ℝ} (hh : h ≠ 0) :
    sincBasis k h (m * h) = if m = k then 1 else 0 := by
  rw [sincBasis_def,
    show ((m : ℝ) * h - (k : ℝ) * h) / h = ((m - k : ℤ) : ℝ) by push_cast; field_simp [hh]]
  split_ifs with hmk
  · subst hmk; simp
  · have hne : ((m - k : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmk)
    rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hne), mul_comm Real.pi,
      Real.sin_int_mul_pi, zero_div]

/-- $(2n + 1)$-term Sinc-Galerkin approximation $y_N(t) = \sum_{k = -n}^{n} w_k S(k, h)(t)$ with
$N = 2n + 1$. -/
@[expose]
def sincGalerkinApprox (w : ℤ → ℝ) (h : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), w k * sincBasis k h t

/-- Defining formula for `sincGalerkinApprox`. -/
theorem sincGalerkinApprox_def (w : ℤ → ℝ) (h : ℝ) (n : ℕ) (t : ℝ) :
    sincGalerkinApprox w h n t =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), w k * sincBasis k h t := rfl

/-- Node count of the symmetric Sinc-Galerkin index set $[-n, n]$ equals $2n + 1$. -/
theorem sincGalerkinApprox_nodeCount (n : ℕ) :
    (Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 := by
  rw [deTrapezoidalTrunc_nodeCount, two_mul]

/-- Single-exponential decay bound $|y(t)| \le \alpha \exp(-\beta |t|)$ on $\mathbb{R}$. -/
@[expose]
def HasSingleExpDecay (y : ℝ → ℝ) (α β : ℝ) : Prop :=
  ∀ t : ℝ, |y t| ≤ α * Real.exp (-β * |t|)

/-- Defining predicate formula for `HasSingleExpDecay`. -/
theorem hasSingleExpDecay_def (y : ℝ → ℝ) (α β : ℝ) :
    HasSingleExpDecay y α β = (∀ t : ℝ, |y t| ≤ α * Real.exp (-β * |t|)) := rfl

/-- Characterization of `HasSingleExpDecay`. -/
theorem hasSingleExpDecay_iff {y : ℝ → ℝ} {α β : ℝ} :
    HasSingleExpDecay y α β ↔ ∀ t : ℝ, |y t| ≤ α * Real.exp (-β * |t|) := Iff.rfl

/-- Double-exponential decay bound $|y(t)| \le \alpha \exp(-\beta \exp(\gamma |t|))$ on
$\mathbb{R}$. -/
@[expose]
def HasDoubleExpDecay (y : ℝ → ℝ) (α β γ : ℝ) : Prop :=
  ∀ t : ℝ, |y t| ≤ α * Real.exp (-β * Real.exp (γ * |t|))

/-- Defining predicate formula for `HasDoubleExpDecay`. -/
theorem hasDoubleExpDecay_def (y : ℝ → ℝ) (α β γ : ℝ) :
    HasDoubleExpDecay y α β γ =
      (∀ t : ℝ, |y t| ≤ α * Real.exp (-β * Real.exp (γ * |t|))) := rfl

/-- Characterization of `HasDoubleExpDecay`. -/
theorem hasDoubleExpDecay_iff {y : ℝ → ℝ} {α β γ : ℝ} :
    HasDoubleExpDecay y α β γ ↔ ∀ t : ℝ, |y t| ≤ α * Real.exp (-β * Real.exp (γ * |t|)) :=
  Iff.rfl

/-- Double-exponential decay with parameters $(\alpha, \beta, \gamma)$ implies single-exponential
decay with parameters $(\alpha, \beta \gamma)$ whenever $\alpha \ge 0$, $\beta \ge 0$, and
$\gamma > 0$. -/
theorem HasDoubleExpDecay.to_singleExpDecay {y : ℝ → ℝ} {α β γ : ℝ}
    (hy : HasDoubleExpDecay y α β γ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 < γ) :
    HasSingleExpDecay y α (β * γ) := by
  intro t
  have hx_nn : 0 ≤ γ * |t| := mul_nonneg hγ.le (abs_nonneg t)
  have hsum := Real.sum_le_exp_of_nonneg hx_nn 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  have hx_le : γ * |t| ≤ Real.exp (γ * |t|) := by linarith
  have hexp_le : Real.exp (-β * Real.exp (γ * |t|)) ≤ Real.exp (-(β * γ) * |t|) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact (hy t).trans (mul_le_mul_of_nonneg_left hexp_le hα)

/-- Single-exponential Sinc-Galerkin error bound $c'' N^{5/2} \exp(-c \sqrt{N})$. -/
@[expose]
def seErrorBound (c'' c : ℝ) (N : ℕ) : ℝ :=
  c'' * (N : ℝ) ^ ((5 : ℝ) / 2) * Real.exp (-c * Real.sqrt N)

/-- Defining formula for `seErrorBound`. -/
theorem seErrorBound_def (c'' c : ℝ) (N : ℕ) :
    seErrorBound c'' c N = c'' * (N : ℝ) ^ ((5 : ℝ) / 2) * Real.exp (-c * Real.sqrt N) := rfl

/-- Double-exponential Sinc-Galerkin error bound $c' N^2 \exp(-c N / \log N)$. -/
@[expose]
def deErrorBound (c' c : ℝ) (N : ℕ) : ℝ :=
  c' * (N : ℝ) ^ 2 * Real.exp (-c * (N : ℝ) / Real.log N)

/-- Defining formula for `deErrorBound`. -/
theorem deErrorBound_def (c' c : ℝ) (N : ℕ) :
    deErrorBound c' c N = c' * (N : ℝ) ^ 2 * Real.exp (-c * (N : ℝ) / Real.log N) := rfl

/-- Exponential domination over linear growth: for $a > 0$ and $t > 2a$, $a t < e^t$. -/
theorem exp_gt_mul {a t : ℝ} (ha : 0 < a) (ht : 2 * a < t) : a * t < Real.exp t :=
  exp_gt_mul_of_two_mul_lt ha ht

private lemma rpow_five_div_two_eq {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((5 : ℝ) / 2) = x ^ 2 * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · norm_num
  · rw [show (5 : ℝ) / 2 = (2 : ℝ) + (1 : ℝ) / 2 by norm_num, Real.rpow_add hx_pos,
      Real.rpow_two, Real.sqrt_eq_rpow]

/-- Asymptotic domination of the double-exponential error bound over the single-exponential error
bound: for any $c > 0$, $c' \in \mathbb{R}$, and $c'' > 0$, there exists $N_0 \in \mathbb{N}$ such
that `deErrorBound c' c N < seErrorBound c'' c N` for all $N > N_0$. -/
theorem exists_deErrorBound_lt_seErrorBound {c c' c'' : ℝ} (hc : 0 < c) (hc'' : 0 < c'') :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ < N → deErrorBound c' c N < seErrorBound c'' c N := by
  rcases le_or_gt c' 0 with hc' | hc'
  · refine ⟨0, fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hde_le : deErrorBound c' c N ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc' (sq_nonneg _))
        (Real.exp_pos _).le
    have hse_pos : 0 < seErrorBound c'' c N :=
      mul_pos (mul_pos hc'' (Real.rpow_pos_of_pos hN_pos _)) (Real.exp_pos _)
    exact hde_le.trans_lt hse_pos
  · refine ⟨max (max 1 (Nat.ceil (Real.exp 8))) (Nat.ceil ((c' / c'') ^ 2)), fun N hN ↦ ?_⟩
    have h1N : 1 < N := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hexpN : Nat.ceil (Real.exp 8) < N :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hratioN : Nat.ceil ((c' / c'') ^ 2) < N := lt_of_le_of_lt (le_max_right _ _) hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast h1N
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have h8_lt_log : 8 < Real.log (N : ℝ) := by
      have hexp_lt : Real.exp 8 < (N : ℝ) :=
        (Nat.le_ceil (Real.exp 8)).trans_lt (by exact_mod_cast hexpN)
      exact (Real.lt_log_iff_exp_lt hN_pos).mpr hexp_lt
    have hlog_lt_sqrt : Real.log (N : ℝ) < Real.sqrt (N : ℝ) := by
      have hexp_half : Real.exp (Real.log (N : ℝ) / 2) = Real.sqrt (N : ℝ) := by
        rw [div_eq_mul_inv, ← one_div, Real.exp_mul, Real.exp_log hN_pos, Real.sqrt_eq_rpow]
      have hmul := exp_gt_mul (by norm_num : (0 : ℝ) < 2)
        (by linarith : 2 * 2 < Real.log (N : ℝ) / 2)
      linarith
    have hexp_lt_exp : Real.exp (-c * (N : ℝ) / Real.log (N : ℝ)) <
        Real.exp (-c * Real.sqrt (N : ℝ)) := by
      refine Real.exp_lt_exp.mpr ?_
      have h1 : c * Real.sqrt (N : ℝ) * Real.log (N : ℝ) < c * (N : ℝ) := by
        calc c * Real.sqrt (N : ℝ) * Real.log (N : ℝ)
            < c * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
              mul_lt_mul_of_pos_left hlog_lt_sqrt (mul_pos hc hsqrt_pos)
          _ = c * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
          _ = c * (N : ℝ) := by rw [Real.mul_self_sqrt hN_pos.le]
      have h2 : c * Real.sqrt (N : ℝ) < c * (N : ℝ) / Real.log (N : ℝ) :=
        (lt_div_iff₀ hlog_pos).mpr h1
      rw [show -c * (N : ℝ) / Real.log (N : ℝ) = -(c * (N : ℝ) / Real.log (N : ℝ)) by ring]
      linarith
    have hc'_lt : c' < c'' * Real.sqrt (N : ℝ) := by
      have hsq_lt : (c' / c'') ^ 2 < (N : ℝ) :=
        (Nat.le_ceil ((c' / c'') ^ 2)).trans_lt (by exact_mod_cast hratioN)
      have hdiv_lt : c' / c'' < Real.sqrt (N : ℝ) := by
        calc c' / c'' ≤ |c' / c''| := le_abs_self _
          _ = Real.sqrt ((c' / c'') ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ < Real.sqrt (N : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
      exact ((div_lt_iff₀ hc'').mp hdiv_lt).trans_eq (mul_comm _ _)
    rw [deErrorBound_def, seErrorBound_def, rpow_five_div_two_eq hN_pos.le]
    calc c' * (N : ℝ) ^ 2 * Real.exp (-c * (N : ℝ) / Real.log (N : ℝ))
        = (N : ℝ) ^ 2 * (c' * Real.exp (-c * (N : ℝ) / Real.log (N : ℝ))) := by ring
      _ < (N : ℝ) ^ 2 * ((c'' * Real.sqrt (N : ℝ)) * Real.exp (-c * Real.sqrt (N : ℝ))) :=
          mul_lt_mul_of_pos_left
            (mul_lt_mul'' hc'_lt hexp_lt_exp hc'.le (Real.exp_pos _).le) (sq_pos_of_pos hN_pos)
      _ = c'' * ((N : ℝ) ^ 2 * Real.sqrt (N : ℝ)) * Real.exp (-c * Real.sqrt (N : ℝ)) := by ring

/-- Theorem comparing the double-exponential and single-exponential Sinc-Galerkin error bounds
for all sufficiently large node counts $N > N_0$. -/
theorem deErrorBound_lt_seErrorBound {c c' c'' : ℝ} (hc : 0 < c) (hc'' : 0 < c'') :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ < N → deErrorBound c' c N < seErrorBound c'' c N :=
  exists_deErrorBound_lt_seErrorBound hc hc''

/-- The ratio `deErrorBound c' c N / seErrorBound c'' c N` converges to $0$ as $N \to \infty$
whenever $c > 0$ and $c'' \ne 0$. -/
theorem tendsto_deErrorBound_div_seErrorBound_zero {c c' c'' : ℝ}
    (hc : 0 < c) (hc'' : c'' ≠ 0) :
    Tendsto (fun N : ℕ ↦ deErrorBound c' c N / seErrorBound c'' c N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_deErrorBound_lt_seErrorBound (c' := |c'|)
    (c'' := ε * |c''|) hc (mul_pos hε (abs_pos.mpr hc''))
  refine ⟨N₀ + 1, fun N hN ↦ ?_⟩
  have hN_gt : N₀ < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hse_pos : 0 < seErrorBound |c''| c N :=
    mul_pos (mul_pos (abs_pos.mpr hc'') (Real.rpow_pos_of_pos hN_pos _)) (Real.exp_pos _)
  have habs_ratio : |deErrorBound c' c N / seErrorBound c'' c N| =
      deErrorBound |c'| c N / seErrorBound |c''| c N := by
    rw [deErrorBound_def, seErrorBound_def, deErrorBound_def, seErrorBound_def,
      abs_div, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg (N : ℝ)), abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.rpow_nonneg hN_pos.le _), abs_of_pos (Real.exp_pos _)]
  rw [Real.dist_eq, sub_zero, habs_ratio, div_lt_iff₀ hse_pos]
  calc deErrorBound |c'| c N
      < seErrorBound (ε * |c''|) c N := hN₀ N hN_gt
    _ = ε * seErrorBound |c''| c N := by rw [seErrorBound_def, seErrorBound_def]; ring

/-- Any Sinc-Galerkin approximation satisfying the double-exponential error bound at $(2n + 1)$
nodes strictly satisfies the single-exponential error bound once $2n + 1 > N_0$. -/
theorem abs_sub_lt_seErrorBound_of_deEstimate {y : ℝ → ℝ} {w : ℤ → ℝ} {h c c' c'' t : ℝ}
    (hc : 0 < c) (hc'' : 0 < c'')
    (hDE : ∀ n : ℕ, 1 ≤ n → |y t - sincGalerkinApprox w h n t| ≤ deErrorBound c' c (2 * n + 1)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, 1 ≤ n → N₀ < 2 * n + 1 →
      |y t - sincGalerkinApprox w h n t| < seErrorBound c'' c (2 * n + 1) := by
  obtain ⟨N₀, hN₀⟩ := deErrorBound_lt_seErrorBound (c' := c') hc hc''
  exact ⟨N₀, fun n hn hN ↦ (hDE n hn).trans_lt (hN₀ (2 * n + 1) hN)⟩

/-- Counterexample showing that asymptotic domination of the double-exponential error bound over
the single-exponential error bound does not imply that the actual pointwise approximation error of
a double-exponentially decaying function is smaller than that of a single-exponentially decaying
function. -/
theorem actualError_comparison_counterexample :
    ∃ (ySE yDE : ℝ → ℝ) (wSE wDE : ℤ → ℝ)
      (c c' c'' h t α₁ β₁ α₂ β₂ γ₂ : ℝ) (n : ℕ),
      0 < c ∧ 0 < c' ∧ 0 < c'' ∧ 0 < h ∧ 1 ≤ n ∧
      0 < α₁ ∧ 0 < β₁ ∧ 0 < α₂ ∧ 0 < β₂ ∧ 0 < γ₂ ∧
      HasSingleExpDecay ySE α₁ β₁ ∧ HasDoubleExpDecay yDE α₂ β₂ γ₂ ∧
      |ySE t - sincGalerkinApprox wSE h n t| ≤ seErrorBound c'' c (2 * n + 1) ∧
      |yDE t - sincGalerkinApprox wDE h n t| ≤ deErrorBound c' c (2 * n + 1) ∧
      deErrorBound c' c (2 * n + 1) < seErrorBound c'' c (2 * n + 1) ∧
      |ySE t - sincGalerkinApprox wSE h n t| < |yDE t - sincGalerkinApprox wDE h n t| := by
  let B : ℝ := deErrorBound 1 1 3
  have hB_pos : 0 < B := by
    dsimp [B, deErrorBound]
    positivity
  refine ⟨fun _ ↦ 0, fun x ↦ B * Real.exp (1 - Real.exp |x|), fun _ ↦ 0, fun _ ↦ 0,
    1, 1, 1, 1, 0, 1, 1, B * Real.exp 1, 1, 1, 1, ?_⟩
  refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, le_rfl,
    zero_lt_one, zero_lt_one, mul_pos hB_pos (Real.exp_pos 1), zero_lt_one, zero_lt_one,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [abs_zero, one_mul]
    exact (Real.exp_pos _).le
  · intro x
    dsimp only
    have hexp_eq : B * Real.exp (1 - Real.exp |x|) =
        B * Real.exp 1 * Real.exp (-1 * Real.exp (1 * |x|)) := by
      rw [sub_eq_add_neg, Real.exp_add, one_mul, neg_one_mul]; ring
    rw [hexp_eq, abs_of_pos (mul_pos (mul_pos hB_pos (Real.exp_pos 1)) (Real.exp_pos _))]
  · simp only [sincGalerkinApprox, zero_mul, Finset.sum_const_zero, sub_zero, abs_zero]
    dsimp [seErrorBound]
    positivity
  · simp only [sincGalerkinApprox, zero_mul, Finset.sum_const_zero, sub_zero, abs_zero,
      Real.exp_zero, sub_self, mul_one]
    change |B| ≤ B
    rw [abs_of_pos hB_pos]
  · have hs_gt : 1 < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hs_lt : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs_pos : 0 < Real.sqrt 3 := zero_lt_one.trans hs_gt
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlog3_lt_sqrt : Real.log 3 < Real.sqrt 3 := by
      have h3_eq : (3 : ℝ) = Real.sqrt 3 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      have hle := Real.log_le_sub_one_of_pos hs_pos
      calc Real.log 3 = Real.log (Real.sqrt 3 ^ 2) := by rw [← h3_eq]
        _ = 2 * Real.log (Real.sqrt 3) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * (Real.sqrt 3 - 1) := by linarith
        _ < Real.sqrt 3 := by linarith
    have hexp_lt : Real.exp (-3 / Real.log 3) < Real.exp (-Real.sqrt 3) := by
      refine Real.exp_lt_exp.mpr ?_
      have hmul : Real.sqrt 3 * Real.log 3 < 3 := by
        calc Real.sqrt 3 * Real.log 3 < Real.sqrt 3 * Real.sqrt 3 :=
              mul_lt_mul_of_pos_left hlog3_lt_sqrt hs_pos
          _ = 3 := Real.mul_self_sqrt (by norm_num)
      have hdiv : Real.sqrt 3 < 3 / Real.log 3 := (lt_div_iff₀ hlog3_pos).mpr hmul
      rw [neg_div]
      linarith
    rw [deErrorBound_def, seErrorBound_def, rpow_five_div_two_eq (by norm_num)]
    norm_num
    calc 9 * Real.exp (-3 / Real.log 3)
        < 9 * Real.exp (-Real.sqrt 3) := by linarith
      _ < (9 * Real.sqrt 3) * Real.exp (-Real.sqrt 3) :=
          mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
  · simpa [sincGalerkinApprox, B] using hB_pos.ne'

/-! ### Section 3: Numerical Experience -/

/-- First benchmark integral $I_1 = \int_0^1 x^{-1/4} \log(1 / x)\,\mathrm{d}x$. -/
@[expose]
def numExpIntegral₁ : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ (-(1 / 4 : ℝ)) * Real.log (1 / x)

/-- Defining formula for `numExpIntegral₁`. -/
theorem numExpIntegral₁_def :
    numExpIntegral₁ = ∫ x in (0 : ℝ)..1, x ^ (-(1 / 4 : ℝ)) * Real.log (1 / x) := rfl

/-- Second benchmark integral $I_2 = \int_0^1 \frac{1}{16(x - \pi/4)^2 + 1/16}\,\mathrm{d}x$. -/
@[expose]
def numExpIntegral₂ : ℝ :=
  ∫ x in (0 : ℝ)..1, 1 / (16 * (x - Real.pi / 4) ^ 2 + 1 / 16)

/-- Defining formula for `numExpIntegral₂`. -/
theorem numExpIntegral₂_def :
    numExpIntegral₂ = ∫ x in (0 : ℝ)..1, 1 / (16 * (x - Real.pi / 4) ^ 2 + 1 / 16) := rfl

/-- Third benchmark integral $I_3 = \int_0^\pi \cos(64 \sin x)\,\mathrm{d}x$. -/
@[expose]
def numExpIntegral₃ : ℝ :=
  ∫ x in (0 : ℝ)..Real.pi, Real.cos (64 * Real.sin x)

/-- Defining formula for `numExpIntegral₃`. -/
theorem numExpIntegral₃_def :
    numExpIntegral₃ = ∫ x in (0 : ℝ)..Real.pi, Real.cos (64 * Real.sin x) := rfl

/-- Fourth benchmark integral $I_4 = \int_0^1 \exp(20(x - 1)) \sin(256 x)\,\mathrm{d}x$. -/
@[expose]
def numExpIntegral₄ : ℝ :=
  ∫ x in (0 : ℝ)..1, Real.exp (20 * (x - 1)) * Real.sin (256 * x)

/-- Defining formula for `numExpIntegral₄`. -/
theorem numExpIntegral₄_def :
    numExpIntegral₄ = ∫ x in (0 : ℝ)..1, Real.exp (20 * (x - 1)) * Real.sin (256 * x) := rfl

/-- Interval integrability of the integrand of `numExpIntegral₁` on $[0, 1]$. -/
theorem intervalIntegrable_numExpIntegral₁ :
    IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 4 : ℝ)) * Real.log (1 / x)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hdom : IntegrableOn (fun x : ℝ ↦ 4 * x ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 1) := by
    rw [show (fun x : ℝ ↦ 4 * x ^ (-(1 / 2 : ℝ))) = fun x : ℝ ↦ 4 * x ^ (-1 / 2 : ℝ) by
      ext x; ring_nf]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2))).const_mul 4
  refine hdom.mono' (by fun_prop : Measurable fun x : ℝ ↦
      x ^ (-(1 / 4 : ℝ)) * Real.log (1 / x)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx_pos : 0 < x := hx.1
  have hrpow_pos : 0 < x ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hx_pos _
  have hlog_nn : 0 ≤ Real.log (1 / x) :=
    Real.log_nonneg ((one_le_div hx_pos).mpr hx.2.le)
  have hpow4 : (x ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) = 1 / x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    norm_num
    rw [Real.rpow_neg_one, inv_eq_one_div]
  have hlog_le : Real.log (1 / x) ≤ 4 * x ^ (-(1 / 4 : ℝ)) := by
    rw [← hpow4, Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos hrpow_pos
    push_cast
    linarith
  have hrpow_prod : x ^ (-(1 / 4 : ℝ)) * x ^ (-(1 / 4 : ℝ)) = x ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hx_pos]
    norm_num
  rw [Real.norm_of_nonneg (mul_nonneg hrpow_pos.le hlog_nn)]
  calc x ^ (-(1 / 4 : ℝ)) * Real.log (1 / x)
      ≤ x ^ (-(1 / 4 : ℝ)) * (4 * x ^ (-(1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hlog_le hrpow_pos.le
    _ = 4 * (x ^ (-(1 / 4 : ℝ)) * x ^ (-(1 / 4 : ℝ))) := by ring
    _ = 4 * x ^ (-(1 / 2 : ℝ)) := by rw [hrpow_prod]

/-- Interval integrability of the integrand of `numExpIntegral₂` on $[0, 1]$. -/
theorem intervalIntegrable_numExpIntegral₂ :
    IntervalIntegrable (fun x : ℝ ↦ 1 / (16 * (x - Real.pi / 4) ^ 2 + 1 / 16)) volume 0 1 := by
  refine Continuous.intervalIntegrable (continuous_const.div (by fun_prop) fun x ↦ ?_) 0 1
  nlinarith [sq_nonneg (x - Real.pi / 4)]

/-- Interval integrability of the integrand of `numExpIntegral₃` on $[0, \pi]$. -/
theorem intervalIntegrable_numExpIntegral₃ :
    IntervalIntegrable (fun x : ℝ ↦ Real.cos (64 * Real.sin x)) volume 0 Real.pi :=
  (by fun_prop : Continuous fun x : ℝ ↦ Real.cos (64 * Real.sin x)).intervalIntegrable 0 Real.pi

/-- Interval integrability of the integrand of `numExpIntegral₄` on $[0, 1]$. -/
theorem intervalIntegrable_numExpIntegral₄ :
    IntervalIntegrable (fun x : ℝ ↦ Real.exp (20 * (x - 1)) * Real.sin (256 * x))
      volume 0 1 :=
  (by fun_prop : Continuous fun x : ℝ ↦
    Real.exp (20 * (x - 1)) * Real.sin (256 * x)).intervalIntegrable 0 1

/-- Exact evaluation $I_1 = \int_0^1 x^{-1/4} \log(1 / x)\,\mathrm{d}x = \frac{16}{9}$. -/
theorem numExpIntegral₁_eq : numExpIntegral₁ = 16 / 9 := by
  let F : ℝ → ℝ := fun x ↦
    (16 / 9 : ℝ) * x ^ (3 / 4 : ℝ) - (4 / 3 : ℝ) * (x ^ (3 / 4 : ℝ) * Real.log x)
  have hcont : ContinuousOn F (Set.Icc 0 1) := by
    have hpow : ContinuousOn (fun x : ℝ ↦ x ^ (3 / 4 : ℝ)) (Set.Icc 0 1) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)
    have hmul_log : ContinuousOn (fun x : ℝ ↦ x ^ (3 / 4 : ℝ) * Real.log x) (Set.Icc 0 1) := by
      intro x hx
      rcases eq_or_ne x 0 with rfl | hx0
      · rw [ContinuousWithinAt, Real.zero_rpow (by norm_num), zero_mul]
        have hIcc : Set.Icc (0 : ℝ) 1 = {0} ∪ Set.Ioc 0 1 := by
          ext y
          simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
          refine ⟨fun ⟨h0, h1⟩ ↦ h0.eq_or_lt.imp Eq.symm fun h ↦ ⟨h, h1⟩, ?_⟩
          rintro (rfl | ⟨h0, h1⟩)
          · exact ⟨le_rfl, zero_le_one⟩
          · exact ⟨h0.le, h1⟩
        rw [hIcc, nhdsWithin_union, Filter.tendsto_sup]
        refine ⟨?_, ?_⟩
        · simpa using tendsto_pure_nhds (fun y : ℝ ↦ y ^ (3 / 4 : ℝ) * Real.log y) 0
        · have ht := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 3 / 4)
          exact (ht.mono_left (nhdsWithin_mono 0 Ioc_subset_Ioi_self)).congr
            fun y ↦ mul_comm (Real.log y) (y ^ (3 / 4 : ℝ))
      · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
        exact ((continuousAt_id.rpow_const (Or.inl hx_pos.ne')).mul
          (Real.continuousAt_log hx_pos.ne')).continuousWithinAt
    exact (continuousOn_const.mul hpow).sub (continuousOn_const.mul hmul_log)
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F (x ^ (-(1 / 4 : ℝ)) * Real.log (1 / x)) x := by
    intro x hx
    have hx_pos : 0 < x := hx.1
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (3 / 4 : ℝ))
        ((3 / 4 : ℝ) * x ^ ((3 / 4 : ℝ) - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
    have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_pos.ne'
    have hF := (h1.const_mul (16 / 9 : ℝ)).sub ((h1.mul h2).const_mul (4 / 3 : ℝ))
    refine hF.congr_deriv ?_
    have hexp_eq : (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) := by norm_num
    have hmul_inv : x ^ (3 / 4 : ℝ) * x⁻¹ = x ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx_pos]
      norm_num
    rw [hexp_eq, hmul_inv, show (1 : ℝ) / x = x⁻¹ from one_div x, Real.log_inv]
    ring
  rw [numExpIntegral₁_def, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hcont hderiv intervalIntegrable_numExpIntegral₁]
  simp [F, Real.log_zero]

/-- Double-exponential pullback evaluation for `numExpIntegral₁` over $\mathbb{R}$. -/
theorem dePullback_numExpIntegral₁_eq :
    (∫ t : ℝ,
      ((deAbscissa 0 1 t) ^ (-(1 / 4 : ℝ)) *
        Real.log (1 / deAbscissa 0 1 t)) *
      deWeight 0 1 t) = 16 / 9 := by
  rw [integral_dePullback_eq_intervalIntegral zero_lt_one
    (fun x : ℝ ↦ x ^ (-(1 / 4 : ℝ)) * Real.log (1 / x))]
  exact numExpIntegral₁_eq

/-- Exact evaluation
$I_2 = \int_0^1 \frac{1}{16(x - \pi/4)^2 + 1/16}\,\mathrm{d}x =
\arctan(16 - 4\pi) + \arctan(4\pi)$. -/
theorem numExpIntegral₂_eq :
    numExpIntegral₂ = Real.arctan (16 - 4 * Real.pi) + Real.arctan (4 * Real.pi) := by
  let G : ℝ → ℝ := fun x ↦ Real.arctan (16 * x - 4 * Real.pi)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G (1 / (16 * (x - Real.pi / 4) ^ 2 + 1 / 16)) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ ↦ 16 * t - 4 * Real.pi) 16 x := by
      simpa using ((hasDerivAt_id x).const_mul (16 : ℝ)).sub_const (4 * Real.pi)
    refine ((Real.hasDerivAt_arctan _).comp x hlin).congr_deriv ?_
    have hpos : 1 + (16 * x - 4 * Real.pi) ^ 2 ≠ 0 := by positivity
    have hpos2 : 16 * (x - Real.pi / 4) ^ 2 + 1 / 16 ≠ 0 := by positivity
    field_simp [hpos, hpos2]
    ring
  rw [numExpIntegral₂_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    intervalIntegrable_numExpIntegral₂]
  dsimp [G]
  rw [mul_one, mul_zero, zero_sub, Real.arctan_neg, sub_neg_eq_add]

/-- Uniform bound $|I_3| = \left|\int_0^\pi \cos(64 \sin x)\,\mathrm{d}x\right| \le \pi$. -/
theorem abs_numExpIntegral₃_le : |numExpIntegral₃| ≤ Real.pi := by
  rw [numExpIntegral₃_def]
  calc |∫ x in (0 : ℝ)..Real.pi, Real.cos (64 * Real.sin x)|
      ≤ ∫ x in (0 : ℝ)..Real.pi, |Real.cos (64 * Real.sin x)| :=
        intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
    _ ≤ ∫ _ in (0 : ℝ)..Real.pi, (1 : ℝ) :=
        intervalIntegral.integral_mono_on Real.pi_pos.le
          intervalIntegrable_numExpIntegral₃.abs intervalIntegrable_const
          fun x _ ↦ Real.abs_cos_le_one _
    _ = Real.pi := by simp

/-- Exact evaluation
$I_4 = \int_0^1 \exp(20(x - 1)) \sin(256 x)\,\mathrm{d}x =
\frac{20 \sin 256 - 256 \cos 256 + 256 \exp(-20)}{20^2 + 256^2}$. -/
theorem numExpIntegral₄_eq :
    numExpIntegral₄ =
      (20 * Real.sin 256 - 256 * Real.cos 256 + 256 * Real.exp (-20)) /
        (20 ^ 2 + 256 ^ 2) := by
  let D : ℝ := 20 ^ 2 + 256 ^ 2
  let H : ℝ → ℝ := fun x ↦
    Real.exp (20 * (x - 1)) * (20 * Real.sin (256 * x) - 256 * Real.cos (256 * x)) / D
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt H (Real.exp (20 * (x - 1)) * Real.sin (256 * x)) x := by
    intro x _
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (20 * (t - 1)))
        (Real.exp (20 * (x - 1)) * 20) x :=
      ((((hasDerivAt_id' x).sub_const 1).const_mul (20 : ℝ)).exp).congr_deriv (by ring)
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (256 * t)) (Real.cos (256 * x) * 256) x :=
      (((hasDerivAt_id' x).const_mul (256 : ℝ)).sin).congr_deriv (by ring)
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (256 * t)) (-Real.sin (256 * x) * 256) x :=
      (((hasDerivAt_id' x).const_mul (256 : ℝ)).cos).congr_deriv (by ring)
    have htrig : HasDerivAt (fun t : ℝ ↦ 20 * Real.sin (256 * t) - 256 * Real.cos (256 * t))
        (20 * (Real.cos (256 * x) * 256) - 256 * (-Real.sin (256 * x) * 256)) x :=
      (hsin.const_mul (20 : ℝ)).sub (hcos.const_mul (256 : ℝ))
    refine ((hexp.mul htrig).div_const D).congr_deriv ?_
    have hD : D ≠ 0 := by norm_num [D]
    dsimp only [D]
    field_simp [hD]
    ring
  rw [numExpIntegral₄_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    intervalIntegrable_numExpIntegral₄]
  dsimp [H, D]
  rw [show (20 : ℝ) * (1 - 1) = 0 by norm_num, Real.exp_zero,
    show (20 : ℝ) * (0 - 1) = -20 by norm_num]
  norm_num
  ring

end Papers.arxiv_1704_05752

end
