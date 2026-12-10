module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Chen, Jie Shen, Li-Lian Wang,
   "Laguerre Functions and Their Applications to Tempered Fractional Differential Equations on
   Infinite Intervals", arXiv:1703.04942 (v1), https://arxiv.org/abs/1703.04942. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.FractionalCalculus.Tempered.TemperedCalculus
public import PaperLib.Analysis.FractionalCalculus.WeylFourier

import PaperLib.Analysis.FractionalCalculus.PrabhakarOperator
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Classical and Whole-Line Tempered Fractional Calculus Foundations

Formalizes Section 2.1 (`L208–L267`) and the pointwise / $L^1$ / Parseval portion of Section 2.2
(`L270–L341`, `L462–L475`) of Chen–Shen–Wang (`arXiv:1703.04942`).

## Main declarations

* Whole-line left-sided Riemann–Liouville fractional integral/derivative
  `Papers.arxiv_1703_04942.riemannLiouvilleIntegralLeftInf`,
  `Papers.arxiv_1703_04942.riemannLiouvilleDerivLeftInfOrder`, integer-order reductions, `L¹`
  left-inversion `ae_riemannLiouvilleDerivOrder_riemannLiouvilleIntegral_of_integrableOn`, and
  finite-interval / whole-line affine scaling laws (reusing `MeasureTheory.caputoDerivOrder` /
  `MeasureTheory.caputoDerivRightOrder` for Eq. `(2.8)`).
* Whole-line tempered fractional integral `temperedIntegralLeftInf`, convolution kernel
  `temperedKernelReal` with integrability and $L^1$ norm $\lambda^{-\mu}$, shifted differential
  operators `shiftedDerivLeft` / `shiftedDerivRight`, angular-frequency $L^2$ Fourier transform
  `angularFourierLp`, Parseval identities, and $L^1$ tempered Fourier multiplier identities.

## Source correspondence (`final_submitted.tex`, `arXiv:1703.04942v1`)

* Section 2.1 (`L208–L267`): Definition 2.1 (Eqs. `(2.2)–(2.4)`), integer reductions (Eq. `(2.5)`),
  composition form (Eq. `(2.6)`), `L¹` inversion (Eq. `(2.7)`), Caputo derivatives (Eq. `(2.8)`),
  and affine scaling (Eqs. `(2.9)–(2.10)`).
* Section 2.2 (`L270–L341`, `L462–L475`): Definition 2.2 (Eqs. `(2.11)–(2.14)`), angular Fourier
  transform & Parseval (Eqs. `(2.15)–(2.16)`), convolution form (Eq. `(2.17)`), $L^1$ multipliers
  (Eqs. `(2.18)–(2.19)`), and reflection duality (Remark 2.1, Eq. `(2.31)`).

## Formalization notes

* In Eq. `(2.10)` (`L265`), the right-hand side of the right-sided integral
  scaling identity writes ${}_t\mathrm{I}_{\lambda b}^\rho v(x)$ instead of
  ${}_x\mathrm{I}_{\lambda b}^\rho v(x)$ ($x = \lambda t$). We formalize the repaired identity with
  lower endpoint $\lambda t$ in `riemannLiouvilleIntegralRight_comp_mul`.
-/

public section

noncomputable section

open Complex Filter Finset FourierTransform MeasureTheory Set
open scoped Convolution ENNReal InnerProductSpace Nat Real SchwartzMap Topology

namespace Papers.arxiv_1703_04942

/-! ### Section 2.1: Classical Riemann–Liouville & Caputo Calculus -/

section ClassicalRL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Definition 2.1 (Riemann–Liouville fractional integrals, Eq. (2.2),
`final_submitted.tex:210–223`)**: left-sided improper Riemann–Liouville fractional integral on
$(-\infty, x)$,
$\frac{1}{\Gamma(\mu)} \int_{-\infty}^x \frac{u(y)}{(x - y)^{1 - \mu}}\,dy$. -/
def riemannLiouvilleIntegralLeftInf (μ : ℝ) (u : ℝ → E) (x : ℝ) : E :=
  ∫ y in Iio x, ((x - y) ^ (μ - 1) / Real.Gamma μ) • u y

/-- Definitional unfolding of `riemannLiouvilleIntegralLeftInf`. -/
lemma riemannLiouvilleIntegralLeftInf_def (μ : ℝ) (u : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegralLeftInf μ u x =
      ∫ y in Iio x, ((x - y) ^ (μ - 1) / Real.Gamma μ) • u y := by rfl

/-- Shifted $(0, \infty)$ representation of `riemannLiouvilleIntegralLeftInf`. -/
theorem riemannLiouvilleIntegralLeftInf_eq_integral_Ioi_zero (μ : ℝ) (u : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegralLeftInf μ u x =
      ∫ t in Ioi (0 : ℝ), (t ^ (μ - 1) / Real.Gamma μ) • u (x - t) := by
  rw [riemannLiouvilleIntegralLeftInf_def, ← integral_indicator measurableSet_Iio,
    ← integral_indicator measurableSet_Ioi]
  have hsub : ∀ f : ℝ → E, ∫ y : ℝ, f y = ∫ t : ℝ, f (x - t) := fun f ↦
    (integral_sub_left_eq_self f (volume : Measure ℝ) x).symm
  rw [hsub]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : 0 < t
  · simp [ht, sub_lt_self_iff]
  · simp [ht, show ¬ x - t < x by linarith]

/-- Bridge between `riemannLiouvilleIntegralLeftInf` on $\mathbb{C}$ and
`MeasureTheory.weylComplexIntegral`. -/
theorem riemannLiouvilleIntegralLeftInf_eq_weylComplexIntegral (μ : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    riemannLiouvilleIntegralLeftInf μ u x = weylComplexIntegral (-((μ : ℂ))) u x := by
  rw [riemannLiouvilleIntegralLeftInf_eq_integral_Ioi_zero, weylComplexIntegral_def, neg_neg,
    Complex.Gamma_ofReal, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_cpow ht.le, Complex.ofReal_sub,
    Complex.ofReal_one]
  ring

/-- Integrability predicate for `riemannLiouvilleIntegralLeftInf`. -/
def RiemannLiouvilleIntegrableLeftInf (μ : ℝ) (u : ℝ → E) (x : ℝ) : Prop :=
  IntegrableOn (fun y ↦ ((x - y) ^ (μ - 1) / Real.Gamma μ) • u y) (Iio x)

/-- Equivalence unfolding `RiemannLiouvilleIntegrableLeftInf`. -/
@[simp, grind =]
theorem riemannLiouvilleIntegrableLeftInf_iff {μ : ℝ} {u : ℝ → E} {x : ℝ} :
    RiemannLiouvilleIntegrableLeftInf μ u x ↔
      IntegrableOn (fun y ↦ ((x - y) ^ (μ - 1) / Real.Gamma μ) • u y) (Iio x) := Iff.rfl

/-- `riemannLiouvilleIntegralLeftInf` of zero is zero. -/
@[simp, grind =]
theorem riemannLiouvilleIntegralLeftInf_zero (μ x : ℝ) :
    riemannLiouvilleIntegralLeftInf μ (0 : ℝ → E) x = 0 := by
  simp [riemannLiouvilleIntegralLeftInf_def]

/-- `riemannLiouvilleIntegralLeftInf` commutes with negation. -/
@[simp, grind =]
theorem riemannLiouvilleIntegralLeftInf_neg (μ : ℝ) (u : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegralLeftInf μ (-u) x = -riemannLiouvilleIntegralLeftInf μ u x := by
  simp [riemannLiouvilleIntegralLeftInf_def, integral_neg]

/-- `riemannLiouvilleIntegralLeftInf` commutes with scalar multiplication. -/
@[simp, grind =]
theorem riemannLiouvilleIntegralLeftInf_const_smul (μ c : ℝ) (u : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegralLeftInf μ (c • u) x =
      c • riemannLiouvilleIntegralLeftInf μ u x := by
  rw [riemannLiouvilleIntegralLeftInf_def, riemannLiouvilleIntegralLeftInf_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Iio fun _ _ ↦ smul_comm _ c _

/-- Additivity of `riemannLiouvilleIntegralLeftInf`. -/
theorem riemannLiouvilleIntegralLeftInf_add {μ x : ℝ} {u v : ℝ → E}
    (hu : RiemannLiouvilleIntegrableLeftInf μ u x)
    (hv : RiemannLiouvilleIntegrableLeftInf μ v x) :
    riemannLiouvilleIntegralLeftInf μ (u + v) x =
      riemannLiouvilleIntegralLeftInf μ u x + riemannLiouvilleIntegralLeftInf μ v x := by
  simp only [riemannLiouvilleIntegralLeftInf_def, Pi.add_apply, smul_add]
  exact integral_add hu hv

/-- Reflection duality between left- and right-sided whole-line Riemann–Liouville integrals. -/
theorem riemannLiouvilleIntegralLeftInf_eq_rightInf_comp_neg (μ : ℝ) (u : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegralLeftInf μ u x =
      riemannLiouvilleIntegralRightInf μ (fun t ↦ u (-t)) (-x) := by
  rw [riemannLiouvilleIntegralLeftInf_eq_integral_Ioi_zero,
    riemannLiouvilleIntegralRightInf_eq_integral_Ioi_zero]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [show -(-x + t) = x - t by ring]

/-- **Definition 2.1 (Riemann–Liouville fractional derivatives, Eq. (2.3),
`final_submitted.tex:210–223`)**: left-sided improper Riemann–Liouville fractional derivative of
order $s$ on $(-\infty, x)$,
$\frac{d^k}{dx^k} ({}_{-\infty}\mathrm{I}_x^{k - s} u)(x)$. -/
def riemannLiouvilleDerivLeftInfOrder (k : ℕ) (s : ℝ) (u : ℝ → E) (x : ℝ) : E :=
  iteratedDeriv k (riemannLiouvilleIntegralLeftInf ((k : ℝ) - s) u) x

/-- Definitional unfolding of `riemannLiouvilleDerivLeftInfOrder`. -/
lemma riemannLiouvilleDerivLeftInfOrder_def (k : ℕ) (s : ℝ) (u : ℝ → E) (x : ℝ) :
    riemannLiouvilleDerivLeftInfOrder k s u x =
      iteratedDeriv k (riemannLiouvilleIntegralLeftInf ((k : ℝ) - s) u) x := by rfl

/-- Bridge to `MeasureTheory.weylComplexDifferintegral` for $s \ge 0$ and
$k = \lfloor s \rfloor_+ + 1$. -/
theorem riemannLiouvilleDerivLeftInfOrder_eq_weylComplexDifferintegral {s : ℝ} (hs : 0 ≤ s)
    (u : ℝ → ℂ) (x : ℝ) :
    riemannLiouvilleDerivLeftInfOrder (⌊s⌋₊ + 1) s u x =
      weylComplexDifferintegral (s : ℂ) u x := by
  have hre : 0 ≤ (s : ℂ).re := by simpa using hs
  rw [riemannLiouvilleDerivLeftInfOrder_def, weylComplexDifferintegral_of_re_nonneg hre]
  congr 1; ext y
  rw [riemannLiouvilleIntegralLeftInf_eq_weylComplexIntegral]
  congr 2; simp [Complex.ofReal_re]

/-- Finite-interval left-sided Riemann–Liouville integral affine scaling ($\lambda > 0$):
${}_a\mathrm{I}_t^\rho [v(\lambda \cdot)](t) =
\lambda^{-\rho} {}_{\lambda a}\mathrm{I}_{\lambda t}^\rho v(\lambda t)$. -/
theorem riemannLiouvilleIntegral_comp_mul {ρ a t lam : ℝ} (hlam : 0 < lam) (v : ℝ → E) :
    riemannLiouvilleIntegral ρ a (fun s ↦ v (lam * s)) t =
      lam ^ (-ρ) • riemannLiouvilleIntegral ρ (lam * a) v (lam * t) := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
    ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  let g : ℝ → E := (Ioo (lam * a) (lam * t)).indicator
    (fun y ↦ ((lam * t - y) ^ (ρ - 1) / Real.Gamma ρ) • v y)
  have hcomp : ∫ s : ℝ, g (lam * s) = |lam⁻¹| • ∫ y : ℝ, g y :=
    Measure.integral_comp_mul_left g lam
  have hfg : (fun s : ℝ ↦ g (lam * s)) = fun s ↦ lam ^ (ρ - 1) •
      ((Ioo a t).indicator (fun s ↦ ((t - s) ^ (ρ - 1) / Real.Gamma ρ) • v (lam * s)) s) := by
    ext s
    by_cases hs : s ∈ Ioo a t
    · have hys : lam * s ∈ Ioo (lam * a) (lam * t) :=
        ⟨mul_lt_mul_of_pos_left hs.1 hlam, mul_lt_mul_of_pos_left hs.2 hlam⟩
      simp only [g, indicator_of_mem hys, indicator_of_mem hs, smul_smul]
      congr 1
      rw [← mul_sub, Real.mul_rpow hlam.le (sub_pos.mpr hs.2).le]
      ring
    · have hys : ¬ lam * s ∈ Ioo (lam * a) (lam * t) := fun h ↦
        hs ⟨lt_of_mul_lt_mul_left h.1 hlam.le, lt_of_mul_lt_mul_left h.2 hlam.le⟩
      simp [g, indicator_of_notMem hs, indicator_of_notMem hys]
  rw [hfg, integral_smul, abs_of_pos (inv_pos.mpr hlam)] at hcomp
  have hmul := congrArg (fun z : E ↦ lam ^ (1 - ρ) • z) hcomp
  rw [smul_smul, smul_smul, ← Real.rpow_add hlam, show 1 - ρ + (ρ - 1) = 0 by ring,
    Real.rpow_zero, one_smul, ← Real.rpow_neg_one lam, ← Real.rpow_add hlam,
    show 1 - ρ + -1 = -ρ by ring] at hmul
  exact hmul

/-- Finite-interval left-sided Riemann–Liouville derivative affine scaling ($\lambda > 0$). -/
theorem riemannLiouvilleDerivOrder_comp_mul {k : ℕ} {s a t lam : ℝ} (hlam : 0 < lam)
    (v : ℝ → E) :
    riemannLiouvilleDerivOrder k s a (fun τ ↦ v (lam * τ)) t =
      lam ^ s • riemannLiouvilleDerivOrder k s (lam * a) v (lam * t) := by
  rw [riemannLiouvilleDerivOrder_def, riemannLiouvilleDerivOrder_def]
  have heq : riemannLiouvilleIntegral ((k : ℝ) - s) a (fun τ ↦ v (lam * τ)) =
      (lam ^ (-((k : ℝ) - s))) •
        fun y ↦ riemannLiouvilleIntegral ((k : ℝ) - s) (lam * a) v (lam * y) := by
    ext y; exact riemannLiouvilleIntegral_comp_mul hlam v
  rw [heq, iteratedDeriv_const_smul_field, iteratedDeriv_comp_mul_left, smul_smul]
  congr 1
  rw [mul_comm, ← Real.rpow_natCast lam k, ← Real.rpow_add hlam,
    show (k : ℝ) + -((k : ℝ) - s) = s by ring]

/-- Finite-interval right-sided Riemann–Liouville integral affine scaling ($\lambda > 0$, repaired
with lower endpoint $\lambda t$). -/
theorem riemannLiouvilleIntegralRight_comp_mul {ρ b t lam : ℝ} (hlam : 0 < lam) (v : ℝ → E) :
    riemannLiouvilleIntegralRight ρ b (fun s ↦ v (lam * s)) t =
      lam ^ (-ρ) • riemannLiouvilleIntegralRight ρ (lam * b) v (lam * t) := by
  rw [riemannLiouvilleIntegralRight_def, riemannLiouvilleIntegralRight_def,
    ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  let g : ℝ → E := (Ioo (lam * t) (lam * b)).indicator
    (fun y ↦ ((y - lam * t) ^ (ρ - 1) / Real.Gamma ρ) • v y)
  have hcomp : ∫ s : ℝ, g (lam * s) = |lam⁻¹| • ∫ y : ℝ, g y :=
    Measure.integral_comp_mul_left g lam
  have hfg : (fun s : ℝ ↦ g (lam * s)) = fun s ↦ lam ^ (ρ - 1) •
      ((Ioo t b).indicator (fun s ↦ ((s - t) ^ (ρ - 1) / Real.Gamma ρ) • v (lam * s)) s) := by
    ext s
    by_cases hs : s ∈ Ioo t b
    · have hys : lam * s ∈ Ioo (lam * t) (lam * b) :=
        ⟨mul_lt_mul_of_pos_left hs.1 hlam, mul_lt_mul_of_pos_left hs.2 hlam⟩
      simp only [g, indicator_of_mem hys, indicator_of_mem hs, smul_smul]
      congr 1
      rw [← mul_sub, Real.mul_rpow hlam.le (sub_pos.mpr hs.1).le]
      ring
    · have hys : ¬ lam * s ∈ Ioo (lam * t) (lam * b) := fun h ↦
        hs ⟨lt_of_mul_lt_mul_left h.1 hlam.le, lt_of_mul_lt_mul_left h.2 hlam.le⟩
      simp [g, indicator_of_notMem hs, indicator_of_notMem hys]
  rw [hfg, integral_smul, abs_of_pos (inv_pos.mpr hlam)] at hcomp
  have hmul := congrArg (fun z : E ↦ lam ^ (1 - ρ) • z) hcomp
  rw [smul_smul, smul_smul, ← Real.rpow_add hlam, show 1 - ρ + (ρ - 1) = 0 by ring,
    Real.rpow_zero, one_smul, ← Real.rpow_neg_one lam, ← Real.rpow_add hlam,
    show 1 - ρ + -1 = -ρ by ring] at hmul
  exact hmul

/-- Finite-interval right-sided Riemann–Liouville derivative affine scaling ($\lambda > 0$). -/
theorem riemannLiouvilleDerivRightOrder_comp_mul {k : ℕ} {s b t lam : ℝ} (hlam : 0 < lam)
    (v : ℝ → E) :
    riemannLiouvilleDerivRightOrder k s b (fun τ ↦ v (lam * τ)) t =
      lam ^ s • riemannLiouvilleDerivRightOrder k s (lam * b) v (lam * t) := by
  rw [riemannLiouvilleDerivRightOrder_def, riemannLiouvilleDerivRightOrder_def]
  have heq : riemannLiouvilleIntegralRight ((k : ℝ) - s) b (fun τ ↦ v (lam * τ)) =
      (lam ^ (-((k : ℝ) - s))) •
        fun y ↦ riemannLiouvilleIntegralRight ((k : ℝ) - s) (lam * b) v (lam * y) := by
    ext y; exact riemannLiouvilleIntegralRight_comp_mul hlam v
  rw [heq, iteratedDeriv_const_smul_field, iteratedDeriv_comp_mul_left, smul_smul, smul_smul,
    smul_smul]
  congr 1
  rw [mul_assoc, mul_comm (lam ^ (-((k : ℝ) - s))), ← Real.rpow_natCast lam k,
    ← Real.rpow_add hlam, show (k : ℝ) + -((k : ℝ) - s) = s by ring, mul_comm]

/-- Affine scaling for `riemannLiouvilleIntegralLeftInf` ($\lambda > 0$). -/
theorem riemannLiouvilleIntegralLeftInf_comp_mul {μ x lam : ℝ} (hlam : 0 < lam) (u : ℝ → E) :
    riemannLiouvilleIntegralLeftInf μ (fun t ↦ u (lam * t)) x =
      lam ^ (-μ) • riemannLiouvilleIntegralLeftInf μ u (lam * x) := by
  rw [riemannLiouvilleIntegralLeftInf_eq_rightInf_comp_neg,
    riemannLiouvilleIntegralLeftInf_eq_rightInf_comp_neg]
  have heq : (fun t : ℝ ↦ u (lam * -t)) = fun t ↦ (fun s ↦ u (-s)) (lam * t) := by
    ext t; congr 1; ring
  rw [heq]
  have h := riemannLiouvilleIntegralRightInf_comp_mul (α := μ) (x := -x) hlam (fun s ↦ u (-s))
  simpa [mul_neg] using h

/-- Affine scaling for `riemannLiouvilleDerivLeftInfOrder` ($\lambda > 0$). -/
theorem riemannLiouvilleDerivLeftInfOrder_comp_mul {k : ℕ} {s x lam : ℝ} (hlam : 0 < lam)
    (u : ℝ → E) :
    riemannLiouvilleDerivLeftInfOrder k s (fun t ↦ u (lam * t)) x =
      lam ^ s • riemannLiouvilleDerivLeftInfOrder k s u (lam * x) := by
  rw [riemannLiouvilleDerivLeftInfOrder_def, riemannLiouvilleDerivLeftInfOrder_def]
  have heq : riemannLiouvilleIntegralLeftInf ((k : ℝ) - s) (fun t ↦ u (lam * t)) =
      (lam ^ (-((k : ℝ) - s))) •
        fun y ↦ riemannLiouvilleIntegralLeftInf ((k : ℝ) - s) u (lam * y) := by
    ext y; exact riemannLiouvilleIntegralLeftInf_comp_mul hlam u
  rw [heq, iteratedDeriv_const_smul_field, iteratedDeriv_comp_mul_left, smul_smul]
  congr 1
  rw [mul_comm, ← Real.rpow_natCast lam k, ← Real.rpow_add hlam,
    show (k : ℝ) + -((k : ℝ) - s) = s by ring]

section IntegerAndInversion

private lemma riemannLiouvilleIntegral_one_eq_intervalIntegral {a x : ℝ} (hax : a ≤ x)
    (f : ℝ → E) :
    riemannLiouvilleIntegral 1 a f x = ∫ t in a..x, f t := by
  rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hax]

variable [CompleteSpace E]

private lemma continuousOn_riemannLiouvilleIntegral_nat {a b : ℝ} (hab : a ≤ b) {f : ℝ → E}
    (hf : IntegrableOn f (Ioo a b) volume) :
    ∀ k : ℕ, 1 ≤ k → ContinuousOn (riemannLiouvilleIntegral k a f) (Icc a b) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hm
    · simp only [zero_add, Nat.cast_one]
      have hf_uicc : IntegrableOn f (uIcc a b) volume := by
        rw [uIcc_of_le hab, integrableOn_Icc_iff_integrableOn_Ioo]; exact hf
      have hprim : ContinuousOn (fun x ↦ ∫ t in a..x, f t) (Icc a b) := by
        rw [← uIcc_of_le hab]; exact intervalIntegral.continuousOn_primitive_interval hf_uicc
      exact hprim.congr fun x hx ↦ riemannLiouvilleIntegral_one_eq_intervalIntegral hx.1 f
    · have hc_m : ContinuousOn (riemannLiouvilleIntegral m a f) (Icc a b) := ih hm
      have hint_m : IntegrableOn (riemannLiouvilleIntegral m a f) (uIcc a b) volume := by
        rw [uIcc_of_le hab]; exact hc_m.integrableOn_Icc
      have hprim : ContinuousOn (fun x ↦ ∫ t in a..x, riemannLiouvilleIntegral m a f t)
          (Icc a b) := by
        rw [← uIcc_of_le hab]; exact intervalIntegral.continuousOn_primitive_interval hint_m
      have hint_f : IntervalIntegrable f volume a b :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hf
      refine hprim.congr fun x hx ↦ ?_
      rw [Nat.cast_succ, add_comm (m : ℝ) 1]
      have hsemi := prabhakarIntegral_prabhakarIntegral_of_intervalIntegrable
        (ρ := 1) (μ := (1 : ℝ)) (ν := (m : ℝ)) («ω» := 0) (γ := 0) (σ := 0)
        one_pos one_pos (by exact_mod_cast hm) (by linarith [show (0 : ℝ) ≤ m by positivity])
        hint_f hx
      have hp : ∀ ν : ℝ, prabhakarIntegral 1 ν 0 0 a f = riemannLiouvilleIntegral ν a f :=
        fun ν ↦ funext (prabhakarIntegral_zero_gamma 1 ν 0 a f)
      simp_rw [add_zero, hp, prabhakarIntegral_zero_gamma] at hsemi
      rw [← hsemi, riemannLiouvilleIntegral_one_eq_intervalIntegral hx.1]

private lemma deriv_riemannLiouvilleIntegral_nat_succ {a b x : ℝ} (hx : x ∈ Ioo a b) {f : ℝ → E}
    (hf : IntegrableOn f (Ioo a b) volume) {m : ℕ} (hm : 1 ≤ m) :
    HasDerivAt (riemannLiouvilleIntegral (m + 1 : ℕ) a f)
      (riemannLiouvilleIntegral m a f x) x := by
  have hab : a ≤ b := (hx.1.trans hx.2).le
  have hc_m := continuousOn_riemannLiouvilleIntegral_nat hab hf m hm
  have hint_m : IntervalIntegrable (riemannLiouvilleIntegral m a f) volume a b :=
    hc_m.intervalIntegrable_of_Icc hab
  have hint_f : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hf
  have hx_u : x ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hx
  have hderiv : HasDerivAt (fun y ↦ ∫ t in a..y, riemannLiouvilleIntegral m a f t)
      (riemannLiouvilleIntegral m a f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hint_m.mono_set (uIcc_subset_uIcc_left hx_u))
      ((hc_m.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hc_m.continuousAt (Icc_mem_nhds hx.1 hx.2))
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  have hsemi := prabhakarIntegral_prabhakarIntegral_of_intervalIntegrable
    (ρ := 1) (μ := (1 : ℝ)) (ν := (m : ℝ)) («ω» := 0) (γ := 0) (σ := 0)
    one_pos one_pos (by exact_mod_cast hm) (by linarith [show (0 : ℝ) ≤ m by positivity])
    hint_f (Ioo_subset_Icc_self hy)
  have hp : ∀ ν : ℝ, prabhakarIntegral 1 ν 0 0 a f = riemannLiouvilleIntegral ν a f :=
    fun ν ↦ funext (prabhakarIntegral_zero_gamma 1 ν 0 a f)
  simp_rw [add_zero, hp, prabhakarIntegral_zero_gamma] at hsemi
  rw [Nat.cast_succ, add_comm (m : ℝ) 1, ← hsemi,
    riemannLiouvilleIntegral_one_eq_intervalIntegral hy.1.le]

/-- Integer-order reduction for left-sided Riemann–Liouville derivatives:
for $k \in \mathbb{N}_0$, $f$ continuous on $[a, b]$, and $x \in (a, b)$,
$D_{a^+}^{k+1, k} f(x) = D^k f(x)$. -/
theorem riemannLiouvilleDerivOrder_natCast_add_one {k : ℕ} {a b x : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    riemannLiouvilleDerivOrder (k + 1) (k : ℝ) a f x = iteratedDeriv k f x := by
  rw [riemannLiouvilleDerivOrder_def, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
  have hab : a ≤ b := (hx.1.trans hx.2).le
  have hint : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have hev : deriv (riemannLiouvilleIntegral 1 a f) =ᶠ[𝓝 x] f := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hy_u : y ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hy
    have hd : HasDerivAt (fun z ↦ ∫ t in a..z, f t) (f y) y :=
      intervalIntegral.integral_hasDerivAt_right (hint.mono_set (uIcc_subset_uIcc_left hy_u))
        ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy)
        (hf.continuousAt (Icc_mem_nhds hy.1 hy.2))
    have hcongr : riemannLiouvilleIntegral 1 a f =ᶠ[𝓝 y] fun z ↦ ∫ t in a..z, f t :=
      Filter.Eventually.mono (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦
        riemannLiouvilleIntegral_one_eq_intervalIntegral hz.1.le f
    exact (hd.congr_of_eventuallyEq hcongr).deriv
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq k]

/-- Integer-order reduction for right-sided Riemann–Liouville derivatives:
for $k \in \mathbb{N}_0$, $f$ continuous on $[a, b]$, and $x \in (a, b)$,
$D_{b^-}^{k+1, k} f(x) = (-1)^k D^k f(x)$. -/
theorem riemannLiouvilleDerivRightOrder_natCast_add_one {k : ℕ} {a b x : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    riemannLiouvilleDerivRightOrder (k + 1) (k : ℝ) b f x = (-1 : ℝ) ^ k • iteratedDeriv k f x := by
  rw [riemannLiouvilleDerivRightOrder_eq_left_comp_sub (k + 1) (k : ℝ) a b f x]
  have hg : ContinuousOn (fun s ↦ f (a + b - s)) (Icc a b) :=
    hf.comp (continuous_const.sub continuous_id).continuousOn fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hpt : a + b - x ∈ Ioo a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [riemannLiouvilleDerivOrder_natCast_add_one hg hpt]
  simpa [sub_sub_cancel_left] using congrFun (iteratedDeriv_comp_const_sub k f (a + b)) (a + b - x)

/-- Left-inversion theorem for general $L^1$ data:
for $a < b$, $0 < s < k$, and $v \in L^1((a, b), E)$,
$D_{a^+}^{k, s} (I_{a^+}^s v)(x) = v(x)$ for a.e. $x \in (a, b)$. -/
theorem ae_riemannLiouvilleDerivOrder_riemannLiouvilleIntegral_of_integrableOn
    {k : ℕ} {s a b : ℝ} {v : ℝ → E} (hs0 : 0 < s) (hsk : s < (k : ℝ))
    (hab : a < b) (hv : IntegrableOn v (Ioo a b) volume) :
    ∀ᵐ x ∂(volume.restrict (Ioo a b)),
      riemannLiouvilleDerivOrder k s a (riemannLiouvilleIntegral s a v) x = v x := by
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0, Nat.cast_zero] at hsk; linarith
  have hint_v : IntervalIntegrable v volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hv
  have hI_eq : ∀ y ∈ Ioo a b,
      riemannLiouvilleIntegral ((k : ℝ) - s) a (riemannLiouvilleIntegral s a v) y =
        riemannLiouvilleIntegral k a v y := by
    intro y hy
    have hsemi := prabhakarIntegral_prabhakarIntegral_of_intervalIntegrable
      (ρ := 1) (μ := (k : ℝ) - s) (ν := s) («ω» := 0) (γ := 0) (σ := 0)
      one_pos (sub_pos.mpr hsk) hs0
      (by rw [sub_add_cancel]; exact_mod_cast hk1) hint_v (Ioo_subset_Icc_self hy)
    have hp : ∀ ν : ℝ, prabhakarIntegral 1 ν 0 0 a v = riemannLiouvilleIntegral ν a v :=
      fun ν ↦ funext (prabhakarIntegral_zero_gamma 1 ν 0 a v)
    simp_rw [add_zero, sub_add_cancel, hp, prabhakarIntegral_zero_gamma] at hsemi
    exact hsemi
  have hreduce : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ Ioo a b,
      iteratedDeriv m (riemannLiouvilleIntegral m a v) x =
        deriv (riemannLiouvilleIntegral 1 a v) x := by
    intro m hm
    induction m with
    | zero => omega
    | succ n ih =>
      intro x hx
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | hn
      · simp
      · have hev : deriv (riemannLiouvilleIntegral (n + 1 : ℕ) a v) =ᶠ[𝓝 x]
            riemannLiouvilleIntegral n a v :=
          Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
            (deriv_riemannLiouvilleIntegral_nat_succ hy hv hn).deriv
        rw [iteratedDeriv_succ', hev.iteratedDeriv_eq n]
        exact ih hn x hx
  have hldt := hint_v.ae_hasDerivAt_integral
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hldt] with x hldtx hx
  have hx_icc : x ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hx
  have ha_icc : a ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact left_mem_Icc.mpr hab.le
  have hd_int : HasDerivAt (fun y ↦ ∫ t in a..y, v t) (v x) x := hldtx hx_icc a ha_icc
  have hev1 : riemannLiouvilleIntegral 1 a v =ᶠ[𝓝 x] fun y ↦ ∫ t in a..y, v t :=
    Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
      riemannLiouvilleIntegral_one_eq_intervalIntegral hy.1.le v
  have hd1 : deriv (riemannLiouvilleIntegral 1 a v) x = v x :=
    (hd_int.congr_of_eventuallyEq hev1).deriv
  have hev_k : riemannLiouvilleIntegral ((k : ℝ) - s) a (riemannLiouvilleIntegral s a v) =ᶠ[𝓝 x]
      riemannLiouvilleIntegral k a v :=
    Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ hI_eq y hy
  rw [riemannLiouvilleDerivOrder_def, hev_k.iteratedDeriv_eq k, hreduce k hk1 x hx, hd1]

end IntegerAndInversion

end ClassicalRL

/-! ### Section 2.2: Whole-Line Tempered Calculus, Fourier/Parseval, and $L^1$ Multipliers -/

section WholeLineTemperedPointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Definition 2.2 (Tempered fractional integrals, Eq. (2.11),
`final_submitted.tex:276–287`)**: left-sided whole-line tempered fractional integral on
$(-\infty, x)$,
$\frac{1}{\Gamma(\mu)} \int_{-\infty}^x \frac{e^{-\lambda(x - y)}}{(x - y)^{1 - \mu}} u(y)\,dy$. -/
def temperedIntegralLeftInf (μ lam : ℝ) (u : ℝ → E) (x : ℝ) : E :=
  ∫ y in Iio x, (((x - y) ^ (μ - 1) * Real.exp (-(lam * (x - y)))) / Real.Gamma μ) • u y

/-- Definitional unfolding of `temperedIntegralLeftInf`. -/
lemma temperedIntegralLeftInf_def (μ lam : ℝ) (u : ℝ → E) (x : ℝ) :
    temperedIntegralLeftInf μ lam u x =
      ∫ y in Iio x, (((x - y) ^ (μ - 1) * Real.exp (-(lam * (x - y)))) / Real.Gamma μ) • u y := by
  rfl

/-- Reduction at zero tempering: `temperedIntegralLeftInf μ 0` equals
`riemannLiouvilleIntegralLeftInf μ`. -/
@[simp, grind =]
theorem temperedIntegralLeftInf_zero_lam (μ : ℝ) (u : ℝ → E) (x : ℝ) :
    temperedIntegralLeftInf μ 0 u x = riemannLiouvilleIntegralLeftInf μ u x := by
  simp [temperedIntegralLeftInf_def, riemannLiouvilleIntegralLeftInf_def]

/-- Exponential conjugation for `temperedIntegralLeftInf`:
$({}_{-\infty}\mathrm{I}_x^{\mu, \lambda} u)(x) =
e^{-\lambda x} ({}_{-\infty}\mathrm{I}_x^{\mu} (e^{\lambda \cdot} u))(x)$. -/
theorem temperedIntegralLeftInf_eq_exp_neg_mul_riemannLiouville (μ lam : ℝ) (u : ℝ → E)
    (x : ℝ) :
    temperedIntegralLeftInf μ lam u x =
      Real.exp (-(lam * x)) •
        riemannLiouvilleIntegralLeftInf μ (fun y ↦ Real.exp (lam * y) • u y) x := by
  rw [temperedIntegralLeftInf_def, riemannLiouvilleIntegralLeftInf_def, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Iio fun y _ ↦ ?_
  rw [smul_smul, smul_smul, mul_sub, neg_sub, Real.exp_sub, div_eq_mul_inv, Real.exp_neg]
  congr 1; ring

/-- Shifted $(0, \infty)$ representation of `temperedIntegralLeftInf`. -/
theorem temperedIntegralLeftInf_eq_integral_Ioi_zero (μ lam : ℝ) (u : ℝ → E) (x : ℝ) :
    temperedIntegralLeftInf μ lam u x =
      ∫ t in Ioi (0 : ℝ), ((t ^ (μ - 1) * Real.exp (-(lam * t))) / Real.Gamma μ) • u (x - t) := by
  rw [temperedIntegralLeftInf_eq_exp_neg_mul_riemannLiouville,
    riemannLiouvilleIntegralLeftInf_eq_integral_Ioi_zero, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [smul_smul, smul_smul, mul_sub, Real.exp_sub]
  congr 1; rw [Real.exp_neg, Real.exp_neg]; field_simp [Real.exp_ne_zero]

/-- Bridge between complex `temperedIntegralLeftInf` and `MeasureTheory.weylTemperedIntegral`. -/
theorem temperedIntegralLeftInf_eq_weylTemperedIntegral (μ lam : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    temperedIntegralLeftInf μ lam u x = weylTemperedIntegral μ lam u x := by
  rw [temperedIntegralLeftInf_eq_integral_Ioi_zero, weylTemperedIntegral_def,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_mul]
  ring

/-- Reflection duality between left- and right-sided whole-line tempered integrals:
$({}_{-\infty}\mathrm{I}_y^{\mu, \lambda} (t \mapsto u(-t)))(-x) =
({}_x\mathrm{I}_\infty^{\mu, \lambda} u)(x)$. -/
theorem temperedIntegralLeftInf_comp_neg (μ lam : ℝ) (u : ℝ → E) (x : ℝ) :
    temperedIntegralLeftInf μ lam (fun t ↦ u (-t)) (-x) =
      temperedIntegralRightInf μ lam u x := by
  rw [temperedIntegralLeftInf_eq_integral_Ioi_zero, temperedIntegralRightInf_eq_integral,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have heq : (fun t : ℝ ↦ (Ioi x).indicator
      (fun y ↦ (((y - x) ^ (μ - 1) / Real.Gamma μ) * Real.exp (-(lam * (y - x)))) • u y) t) =
      fun t ↦ (Ioi (0 : ℝ)).indicator
        (fun s ↦ ((s ^ (μ - 1) * Real.exp (-(lam * s))) / Real.Gamma μ) •
          u (-(-x - s))) (t - x) := by
    ext t
    by_cases ht : x < t
    · have ht0 : 0 < t - x := sub_pos.mpr ht
      rw [indicator_of_mem (Set.mem_Ioi.mpr ht), indicator_of_mem (Set.mem_Ioi.mpr ht0)]
      congr 1
      · ring
      · congr 1; ring
    · have ht0 : ¬ 0 < t - x := by linarith
      rw [indicator_of_notMem (by simpa [Set.mem_Ioi] using ht),
        indicator_of_notMem (by simpa [Set.mem_Ioi] using ht0)]
  rw [heq, integral_sub_right_eq_self _ x]

/-- Convolution kernel on $\mathbb{R}$ for whole-line left tempered fractional integration:
$K_{\mu, \lambda}(t) = \mathbf{1}_{t > 0} \Gamma(\mu)^{-1} t^{\mu - 1} e^{-\lambda t}$. -/
def temperedKernelReal (μ lam t : ℝ) : ℝ :=
  (Ioi (0 : ℝ)).indicator (fun s : ℝ ↦ (s ^ (μ - 1) * Real.exp (-(lam * s))) / Real.Gamma μ) t

/-- Definitional unfolding of `temperedKernelReal`. -/
lemma temperedKernelReal_def (μ lam t : ℝ) :
    temperedKernelReal μ lam t =
      (Ioi (0 : ℝ)).indicator
        (fun s : ℝ ↦ (s ^ (μ - 1) * Real.exp (-(lam * s))) / Real.Gamma μ) t := by rfl

/-- Nonnegativity of `temperedKernelReal` for $\mu > 0$. -/
lemma temperedKernelReal_nonneg {μ : ℝ} (hμ : 0 < μ) (lam t : ℝ) :
    0 ≤ temperedKernelReal μ lam t := by
  rw [temperedKernelReal_def]
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · simp only [indicator_of_mem ht]
    have hG : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
    have hrp : 0 < t ^ (μ - 1) := Real.rpow_pos_of_pos ht _
    positivity
  · simp [indicator_of_notMem ht]

/-- `temperedKernelReal` is integrable on $\mathbb{R}$ with integral $\lambda^{-\mu}$ for
$\mu, \lambda > 0$. -/
theorem integrable_temperedKernelReal {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    Integrable (temperedKernelReal μ lam) volume ∧
      ∫ t : ℝ, temperedKernelReal μ lam t = lam ^ (-μ) := by
  have hint_Ioi : IntegrableOn
      (fun s : ℝ ↦ (s ^ (μ - 1) * Real.exp (-(lam * s))) / Real.Gamma μ) (Ioi (0 : ℝ)) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hμ hlam).div_const _
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).mpr hint_Ioi, ?_⟩
  simp_rw [temperedKernelReal_def]
  rw [integral_indicator measurableSet_Ioi, integral_div,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hμ hlam, one_div, Real.inv_rpow hlam.le,
    ← Real.rpow_neg hlam.le]
  field_simp [(Real.Gamma_pos_of_pos hμ).ne']

/-- Iterated shifted differential operator $(D + \lambda)^k u$ defined via
$e^{-\lambda x} D^k (e^{\lambda x} u(x))$. -/
def shiftedDerivLeft (k : ℕ) (lam : ℝ) (u : ℝ → E) (x : ℝ) : E :=
  Real.exp (-(lam * x)) • iteratedDeriv k (fun t ↦ Real.exp (lam * t) • u t) x

/-- Definitional unfolding of `shiftedDerivLeft`. -/
lemma shiftedDerivLeft_def (k : ℕ) (lam : ℝ) (u : ℝ → E) (x : ℝ) :
    shiftedDerivLeft k lam u x =
      Real.exp (-(lam * x)) • iteratedDeriv k (fun t ↦ Real.exp (lam * t) • u t) x := by rfl

/-- Iterated shifted differential operator $(-1)^k (D - \lambda)^k u = (\lambda - D)^k u$
defined via $(-1)^k e^{\lambda x} D^k (e^{-\lambda x} u(x))$. -/
def shiftedDerivRight (k : ℕ) (lam : ℝ) (u : ℝ → E) (x : ℝ) : E :=
  (-1 : ℝ) ^ k • Real.exp (lam * x) • iteratedDeriv k (fun t ↦ Real.exp (-(lam * t)) • u t) x

/-- Definitional unfolding of `shiftedDerivRight`. -/
lemma shiftedDerivRight_def (k : ℕ) (lam : ℝ) (u : ℝ → E) (x : ℝ) :
    shiftedDerivRight k lam u x =
      (-1 : ℝ) ^ k • Real.exp (lam * x) •
        iteratedDeriv k (fun t ↦ Real.exp (-(lam * t)) • u t) x := by rfl

/-- First-order reduction of `shiftedDerivLeft`: `(D + λ) u = D u + λ • u`. -/
theorem shiftedDerivLeft_one (lam : ℝ) {u : ℝ → E} {x : ℝ} (hu : DifferentiableAt ℝ u x) :
    shiftedDerivLeft 1 lam u x = deriv u x + lam • u x := by
  rw [shiftedDerivLeft_def, iteratedDeriv_one]
  have hd : HasDerivAt (fun t ↦ Real.exp (lam * t) • u t)
      ((lam * Real.exp (lam * x)) • u x + Real.exp (lam * x) • deriv u x) x := by
    have he : HasDerivAt (fun t ↦ Real.exp (lam * t)) (Real.exp (lam * x) * lam) x := by
      simpa using ((hasDerivAt_id x).const_mul lam).exp
    exact (he.smul hu.hasDerivAt).congr_deriv (by rw [add_comm, mul_comm (Real.exp (lam * x))])
  rw [hd.deriv, smul_add, smul_smul, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_smul, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, add_comm]

/-- First-order reduction of `shiftedDerivRight`: `(λ - D) u = λ • u - D u`. -/
theorem shiftedDerivRight_one (lam : ℝ) {u : ℝ → E} {x : ℝ} (hu : DifferentiableAt ℝ u x) :
    shiftedDerivRight 1 lam u x = lam • u x - deriv u x := by
  rw [shiftedDerivRight_def, pow_one, iteratedDeriv_one]
  have hd : HasDerivAt (fun t ↦ Real.exp (-(lam * t)) • u t)
      ((-lam * Real.exp (-(lam * x))) • u x + Real.exp (-(lam * x)) • deriv u x) x := by
    have he : HasDerivAt (fun t ↦ Real.exp (-(lam * t)))
        (Real.exp (-(lam * x)) * (-lam)) x := by
      simpa using (((hasDerivAt_id x).const_mul lam).neg).exp
    exact (he.smul hu.hasDerivAt).congr_deriv (by rw [add_comm, mul_comm (Real.exp _)])
  rw [hd.deriv, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  have he1 : Real.exp (lam * x) * (-lam * Real.exp (-(lam * x))) = -lam := by
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have he2 : Real.exp (lam * x) * Real.exp (-(lam * x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [mul_assoc (-1 : ℝ), he1, mul_assoc (-1 : ℝ), he2, show (-1 : ℝ) * -lam = lam by ring,
    mul_one, neg_one_smul, sub_eq_add_neg]

/-- Binomial expansion of `shiftedDerivLeft`. -/
theorem shiftedDerivLeft_eq_sum (k : ℕ) (lam : ℝ) {u : ℝ → E} {x : ℝ} (hu : ContDiffAt ℝ k u x) :
    shiftedDerivLeft k lam u x =
      ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) * lam ^ (k - j)) • iteratedDeriv j u x := by
  rw [shiftedDerivLeft_def, iteratedDeriv_exp_mul_smul k lam hu, smul_smul, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_smul]

/-- Binomial expansion of `shiftedDerivRight`. -/
theorem shiftedDerivRight_eq_sum (k : ℕ) (lam : ℝ) {u : ℝ → E} {x : ℝ}
    (hu : ContDiffAt ℝ k u x) :
    shiftedDerivRight k lam u x =
      ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ j * (k.choose j : ℝ) * lam ^ (k - j)) • iteratedDeriv j u x := by
  have heq : (fun t : ℝ ↦ Real.exp (-(lam * t)) • u t) = fun t ↦ Real.exp (-lam * t) • u t := by
    ext t; simp [neg_mul]
  rw [shiftedDerivRight_def, heq, iteratedDeriv_exp_mul_smul k (-lam) hu, smul_smul, smul_smul]
  have hexp : (-1 : ℝ) ^ k * Real.exp (lam * x) * Real.exp (-lam * x) = (-1 : ℝ) ^ k := by
    rw [mul_assoc, ← Real.exp_add, show lam * x + -lam * x = 0 by ring, Real.exp_zero, mul_one]
  rw [hexp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [smul_smul, neg_pow lam (k - j)]
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hpow : (-1 : ℝ) ^ (k - j) * (-1 : ℝ) ^ k = (-1 : ℝ) ^ j := by
    have hk1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ j = (-1 : ℝ) ^ (k - j) := by
      calc (-1 : ℝ) ^ k * (-1 : ℝ) ^ j
          = (-1 : ℝ) ^ (k - j + j) * (-1 : ℝ) ^ j := by rw [Nat.sub_add_cancel hjk]
        _ = (-1 : ℝ) ^ (k - j) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) := by rw [pow_add]; ring
        _ = (-1 : ℝ) ^ (k - j) := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [← hk1, mul_right_comm, hsq, one_mul]
  congr 1; linear_combination ((k.choose j : ℝ) * lam ^ (k - j)) * hpow

/-- One-step recurrence for `shiftedDerivLeft`: `(D + λ)^{k+1} u = (D + λ)((D + λ)^k u)`. -/
theorem shiftedDerivLeft_succ (k : ℕ) (lam : ℝ) (u : ℝ → E) (x : ℝ) :
    shiftedDerivLeft (k + 1) lam u x =
      shiftedDerivLeft 1 lam (shiftedDerivLeft k lam u) x := by
  rw [shiftedDerivLeft_def, shiftedDerivLeft_def, iteratedDeriv_succ]
  have heq : (fun t : ℝ ↦ Real.exp (lam * t) • shiftedDerivLeft k lam u t) =
      iteratedDeriv k (fun t ↦ Real.exp (lam * t) • u t) := by
    ext t
    rw [shiftedDerivLeft_def, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  rw [heq, iteratedDeriv_one]

/-- One-step recurrence for `shiftedDerivRight`: `(λ - D)^{k+1} u = (λ - D)((λ - D)^k u)`. -/
theorem shiftedDerivRight_succ (k : ℕ) (lam : ℝ) (u : ℝ → E) (x : ℝ) :
    shiftedDerivRight (k + 1) lam u x =
      shiftedDerivRight 1 lam (shiftedDerivRight k lam u) x := by
  rw [shiftedDerivRight_def, shiftedDerivRight_def, iteratedDeriv_succ]
  have heq : (fun t : ℝ ↦ Real.exp (-(lam * t)) • shiftedDerivRight k lam u t) =
      (-1 : ℝ) ^ k • iteratedDeriv k (fun t ↦ Real.exp (-(lam * t)) • u t) := by
    ext t
    rw [shiftedDerivRight_def, smul_smul, smul_smul]
    have hmul : Real.exp (-(lam * t)) * (-1 : ℝ) ^ k * Real.exp (lam * t) = (-1 : ℝ) ^ k := by
      rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hmul]; rfl
  rw [heq, iteratedDeriv_one, deriv_const_smul_field, smul_smul, smul_smul, smul_smul]
  congr 1; simp only [pow_one]; rw [pow_succ']; ring

end WholeLineTemperedPointwise

/-! ### Section 2.2 (cont.): Angular Fourier Transform on $L^2(\mathbb{R})$ & Parseval -/

section AngularFourierL2

private lemma sqrt_two_pi_pos : 0 < Real.sqrt (2 * Real.pi) :=
  Real.sqrt_pos.mpr (by positivity)

private lemma sqrt_two_pi_sq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi :=
  Real.sq_sqrt (by positivity)

/-- The angular-frequency $L^2(\mathbb{R}, \mathbb{C})$ Fourier transform
$\mathscr{F}[u](\omega) = \int_{-\infty}^\infty e^{-i \omega x} u(x)\,dx$, scaled by $\sqrt{2\pi}$
from the unitary Bochner–Plancherel operator `Lp.bochnerPlancherelEquivReal ℂ`. -/
def angularFourierLp : Lp ℂ 2 (volume : Measure ℝ) ≃L[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun u := (Real.sqrt (2 * Real.pi) : ℂ) • Lp.bochnerPlancherelEquivReal ℂ u
  invFun v := (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ • (Lp.bochnerPlancherelEquivReal ℂ).symm v
  left_inv u := by
    dsimp only
    have hs : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr sqrt_two_pi_pos.ne'
    rw [map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ hs, one_smul]
  right_inv v := by
    dsimp only
    have hs : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr sqrt_two_pi_pos.ne'
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hs, one_smul]
  map_add' u₁ u₂ := by rw [map_add, smul_add]
  map_smul' c u := by rw [map_smul, RingHom.id_apply, smul_comm]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Definitional unfolding of `angularFourierLp`. -/
lemma angularFourierLp_def (u : Lp ℂ 2 (volume : Measure ℝ)) :
    angularFourierLp u = (Real.sqrt (2 * Real.pi) : ℂ) • Lp.bochnerPlancherelEquivReal ℂ u := by
  rfl

/-- Plancherel norm identity for `angularFourierLp`:
$\|\mathscr{F}[u]\|_{L^2} = \sqrt{2\pi} \|u\|_{L^2}$. -/
@[simp]
theorem norm_angularFourierLp (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖angularFourierLp u‖ = Real.sqrt (2 * Real.pi) * ‖u‖ := by
  rw [angularFourierLp_def, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg sqrt_two_pi_pos.le, Lp.norm_bochnerPlancherelEquiv]

/-- Plancherel squared-norm identity: $\|\mathscr{F}[u]\|_{L^2}^2 = 2\pi \|u\|_{L^2}^2$. -/
theorem norm_sq_angularFourierLp (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖angularFourierLp u‖ ^ 2 = (2 * Real.pi) * ‖u‖ ^ 2 := by
  rw [norm_angularFourierLp, mul_pow, sqrt_two_pi_sq]

/-- Inverse `angularFourierLp` formula:
$\mathscr{F}^{-1}[v] = (2\pi)^{-1} D_{-1} \mathscr{F}[v]$. -/
theorem angularFourierLp_symm_apply (v : Lp ℂ 2 (volume : Measure ℝ)) :
    angularFourierLp.symm v =
      (2 * Real.pi : ℂ)⁻¹ •
        Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) (angularFourierLp v) := by
  have hs : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr sqrt_two_pi_pos.ne'
  have hsymm : angularFourierLp.symm v =
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ • (Lp.bochnerPlancherelEquivReal ℂ).symm v := rfl
  rw [hsymm, Lp.bochnerPlancherelEquivReal_def, Lp.bochnerPlancherelEquiv_symm_eq,
    LinearIsometryEquiv.trans_apply, angularFourierLp_def,
    ← Lp.bochnerPlancherelEquivReal_def, map_smul, smul_smul]
  congr 1
  have h2pi : (2 * Real.pi : ℂ) =
      (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, sqrt_two_pi_sq]; push_cast; rfl
  rw [h2pi]; field_simp [hs]

/-- Almost-everywhere agreement of `angularFourierLp` with `MeasureTheory.angularFourier`
on $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$. -/
theorem coeFn_angularFourierLp_toLp {u : ℝ → ℂ} (hu : Integrable u volume)
    (hu₂ : MemLp u 2 volume) :
    (⇑(angularFourierLp (hu₂.toLp u)) : ℝ → ℂ) =ᵐ[volume] angularFourier u := by
  have h1 := Lp.coeFn_smul ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
    (Lp.bochnerPlancherelEquivReal ℂ (hu₂.toLp u))
  have h2 := hu.coeFn_bochnerPlancherelEquiv_toLp hu₂
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [angularFourierLp_def, hω1, Pi.smul_apply, hω2, bochnerFourier_def, Module.finrank_self,
    Nat.cast_one, neg_div, smul_eq_mul, Complex.real_smul]
  have heq : (Real.sqrt (2 * Real.pi) : ℂ) * ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) = 1 := by
    rw [← Complex.ofReal_mul, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]; norm_num
  have hint : angularFourier u ω =
      ∫ x : ℝ, Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) • u x := by
    rw [angularFourier_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2; push_cast; ring
  rw [← hint, ← mul_assoc, heq, one_mul]

/-- Direct bridge between `angularFourierLp` and Mathlib's `Lp.fourierTransformₗᵢ` via
dilation by $(2\pi)^{-1}$: $\mathscr{F}[u](\omega) = (\mathcal{F} u)(\omega / (2\pi))$ a.e. -/
theorem coeFn_angularFourierLp_eq_fourier (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(angularFourierLp u) : ℝ → ℂ) =ᵐ[volume]
      fun ω : ℝ ↦ (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) (ω / (2 * Real.pi)) := by
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have h1 := Lp.coeFn_smul ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
    (Lp.bochnerPlancherelEquivReal ℂ u)
  have h2 := Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc (𝓕 u)
  rw [angularFourierLp_def]
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [hω1, Pi.smul_apply]
  have h3 : Lp.bochnerPlancherelEquivReal ℂ u =
      Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ hc (𝓕 u) := by
    rw [Lp.bochnerPlancherelEquivReal_def, Lp.bochnerPlancherelEquiv_def,
      LinearIsometryEquiv.trans_apply]; rfl
  rw [h3, hω2]
  change (Real.sqrt (2 * Real.pi) : ℂ) *
      ((|(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
        (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) ((2 * Real.pi)⁻¹ • ω)) = _
  rw [Module.finrank_self, Nat.cast_one, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    abs_of_pos (by positivity), Real.sqrt_eq_rpow, Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity), add_neg_cancel,
    Real.rpow_zero, Complex.ofReal_one, one_mul, smul_eq_mul, div_eq_inv_mul]

/-- Parseval inner-product identity on $L^2(\mathbb{R}, \mathbb{C})$:
$\int u(x) \overline{v(x)}\,dx = \frac{1}{2\pi} \int \mathscr{F}[u](\omega)
\overline{\mathscr{F}[v](\omega)}\,d\omega$. -/
theorem integral_mul_conj_eq_angularFourierLp (u v : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, u x * star (v x) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ ω : ℝ, angularFourierLp u ω * star (angularFourierLp v ω) := by
  have hinner : ⟪Lp.bochnerPlancherelEquivReal ℂ v, Lp.bochnerPlancherelEquivReal ℂ u⟫_ℂ =
      ⟪v, u⟫_ℂ := Lp.inner_bochnerPlancherelEquiv v u
  have hL : ⟪v, u⟫_ℂ = ∫ x : ℝ, u x * star (v x) := by
    rw [L2.inner_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, RCLike.star_def, mul_comm]
  have hR : ⟪Lp.bochnerPlancherelEquivReal ℂ v, Lp.bochnerPlancherelEquivReal ℂ u⟫_ℂ =
      (2 * Real.pi : ℂ)⁻¹ * ∫ ω : ℝ, angularFourierLp u ω * star (angularFourierLp v ω) := by
    have hmul : ∫ ω : ℝ, angularFourierLp u ω * star (angularFourierLp v ω) =
        (2 * Real.pi : ℂ) *
          ⟪Lp.bochnerPlancherelEquivReal ℂ v, Lp.bochnerPlancherelEquivReal ℂ u⟫_ℂ := by
      rw [L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
          (Lp.bochnerPlancherelEquivReal ℂ u),
        Lp.coeFn_smul ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
          (Lp.bochnerPlancherelEquivReal ℂ v)] with ω h1 h2
      have hs2 : ((Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ)) =
          (2 * Real.pi : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, sqrt_two_pi_sq]; push_cast; rfl
      rw [angularFourierLp_def, angularFourierLp_def, h1, h2, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, RCLike.inner_apply, RCLike.star_def, map_mul,
        Complex.conj_ofReal]
      linear_combination
        (Lp.bochnerPlancherelEquivReal ℂ u ω *
          starRingEnd ℂ (Lp.bochnerPlancherelEquivReal ℂ v ω)) * hs2
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    rw [hmul, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  rw [← hL, ← hR, hinner]

/-- Real-valued Parseval inner-product identity on $L^2(\mathbb{R}, \mathbb{R})$. -/
theorem integral_mul_eq_angularFourierLp_real (u v : Lp ℝ 2 (volume : Measure ℝ)) :
    ((∫ x : ℝ, u x * v x : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ ω : ℝ,
          angularFourierLp (Complex.ofRealCLM.compLp u) ω *
            star (angularFourierLp (Complex.ofRealCLM.compLp v) ω) := by
  have hint : ((∫ x : ℝ, u x * v x : ℝ) : ℂ) =
      ∫ x : ℝ, (Complex.ofRealCLM.compLp u) x * star ((Complex.ofRealCLM.compLp v) x) := by
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm]
    · refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp u,
        Complex.ofRealCLM.coeFn_compLp v] with x h1 h2
      simp only [Complex.ofRealCLM_apply, h1, h2, RCLike.star_def,
        Complex.conj_ofReal, Complex.ofReal_mul]
    · exact (Lp.memLp u).integrable_mul (Lp.memLp v)
  rw [hint, integral_mul_conj_eq_angularFourierLp]

/-- Left tempered integral angular-Fourier multiplier identity on $L^1(\mathbb{R})$:
for $\mu, \lambda > 0$ and $u \in L^1(\mathbb{R})$,
$\mathscr{F}[{}_{-\infty}\mathrm{I}_x^{\mu, \lambda} u](\omega) =
(\lambda + i\omega)^{-\mu} \mathscr{F}[u](\omega)$. -/
theorem angularFourier_temperedIntegralLeftInf {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    {u : ℝ → ℂ} (hu : Integrable u volume) (ω : ℝ) :
    angularFourier (temperedIntegralLeftInf μ lam u) ω =
      ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (-(μ : ℂ)) * angularFourier u ω := by
  have heq : temperedIntegralLeftInf μ lam u = weylTemperedIntegral μ lam u :=
    funext (temperedIntegralLeftInf_eq_weylTemperedIntegral μ lam u)
  rw [heq, angularFourier_eq_fourier, angularFourier_eq_fourier,
    fourier_weylTemperedIntegral hμ hlam hu]
  congr 2
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  push_cast; field_simp [hpi]

/-- Right tempered integral angular-Fourier multiplier identity on $L^1(\mathbb{R})$:
for $\mu, \lambda > 0$ and $u \in L^1(\mathbb{R})$,
$\mathscr{F}[{}_x\mathrm{I}_\infty^{\mu, \lambda} u](\omega) =
(\lambda - i\omega)^{-\mu} \mathscr{F}[u](\omega)$. -/
theorem angularFourier_temperedIntegralRightInf {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    {u : ℝ → ℂ} (hu : Integrable u volume) (ω : ℝ) :
    angularFourier (temperedIntegralRightInf μ lam u) ω =
      ((lam : ℂ) - Complex.I * (ω : ℂ)) ^ (-(μ : ℂ)) * angularFourier u ω := by
  have hswap : temperedIntegralRightInf μ lam u =
      fun x ↦ weylTemperedIntegral μ lam (fun t ↦ u (-t)) (-x) := by
    ext x
    rw [← temperedIntegralLeftInf_comp_neg μ lam u x,
      temperedIntegralLeftInf_eq_weylTemperedIntegral]
  have href : ∀ (f : ℝ → ℂ) (ξ : ℝ), Integrable f volume →
      angularFourier (fun x : ℝ ↦ f (-x)) ξ = angularFourier f (-ξ) := by
    intro f ξ _
    rw [angularFourier_def, angularFourier_def]
    have := integral_neg_eq_self
      (fun x : ℝ ↦ Complex.exp (-(Complex.I * (ξ : ℂ) * (x : ℂ))) * f (-x)) volume
    rw [← this]
    refine integral_congr_ae (.of_forall fun x : ℝ ↦ ?_)
    simp only [neg_neg, Complex.ofReal_neg]; congr 2; ring
  have hu_neg : Integrable (fun t ↦ u (-t)) volume := hu.comp_neg
  have hwt_int : Integrable (weylTemperedIntegral μ lam (fun t ↦ u (-t))) volume :=
    integrable_weylTemperedIntegral hμ hlam hu_neg
  rw [hswap, href _ ω hwt_int]
  have hwt : angularFourier (weylTemperedIntegral μ lam (fun t ↦ u (-t))) (-ω) =
      ((lam : ℂ) + Complex.I * ((-(ω : ℝ) : ℝ) : ℂ)) ^ (-(μ : ℂ)) *
        angularFourier (fun t ↦ u (-t)) (-ω) := by
    have := angularFourier_temperedIntegralLeftInf hμ hlam hu_neg (-ω)
    rwa [show temperedIntegralLeftInf μ lam (fun t ↦ u (-t)) =
      weylTemperedIntegral μ lam (fun t ↦ u (-t)) from
      funext (temperedIntegralLeftInf_eq_weylTemperedIntegral μ lam _)] at this
  rw [hwt, href u (-ω) hu, neg_neg]
  congr 1; congr 1; push_cast; ring

end AngularFourierL2

end Papers.arxiv_1703_04942
