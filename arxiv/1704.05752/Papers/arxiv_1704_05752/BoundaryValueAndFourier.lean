module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arezoo Khatibi, Omid Khatibi, "Criteria for
   the Application of Double Exponential Transformation", arXiv:1704.05752 (v1),
   https://arxiv.org/abs/1704.05752. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1704_05752.QuadratureAndErrorBounds
public import Papers.arxiv_1704_05752.OouraMori
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue

/-!
# Double-Exponential Boundary Value Pullback and Ooura–Mori Fourier Integrals

Formalization of Sections 4 and 5 of *Criteria for the Application of Double Exponential
Transformation* (`arXiv:1704.05752v1`) by Arezoo Khatibi and Omid Khatibi, in Lean under standard
Lean axioms:

1. **Section 4 — Second-Order Two-Point Boundary Value Problem Pullback**:
   - Pullback coefficients `transformedMu`, `transformedNu`, `transformedSigma` for
     $\tilde{y}''(x) + \tilde{\mu}(x)\tilde{y}'(x) + \tilde{\nu}(x)\tilde{y}(x) = \tilde{\sigma}(x)$
     on $(a, b)$ under $x = \varphi(t)$, $y(t) = \tilde{y}(\varphi(t))$.
   - Chain-rule identities `deriv_comp_pullback` and `secondDeriv_comp_pullback`, pointwise ODE
     identity `transformed_secondOrderODE_pointwise`, and global ODE equivalence
     `transformed_secondOrderODE_iff` on $\mathbb{R}$.
   - Homogeneous Dirichlet boundary-condition equivalences `transformed_bvp_boundary_atBot_iff`
     and `transformed_bvp_boundary_atTop_iff`.
   - Instantiation on the Takahasi–Mori double-exponential transformation `deAbscissa`
     (`deAbscissa_bvp_equiv`), a concrete boundary value witness on $(-1, 1)$ for
     $\tilde{y}(x) = 1 - x^2$ (`deAbscissa_bvp_witness`), and the second-derivative ratio
     `deUnitMap_secondDeriv_ratio`.
2. **Section 5 — Evaluation of Fourier-Type Integrals**:
   - Complex Fourier transform `fourierTransform`, Euler identity `euler_exp_I_mul_eq`, and
     half-line Fourier sine and cosine integrals `fourierSinIntegral` and `fourierCosIntegral`.
   - Ooura–Mori denominator lower bounds (`denom_lower_atTop`, `denom_lower_atBot`), exponential
     difference limits (`tendsto_sub_quarter_exp_neg_atBot`,
     `tendsto_neg_sub_quarter_exp_neg_atBot`), quarter-rate double-exponential decay as
     $t \to -\infty$ (`secondTerm_doubleExp_decay`, `oouraMoriDeriv_doubleExp_decay`,
     `tendsto_oouraMoriDeriv_atBot`), and Fourier sine/cosine pullback identities
     (`fourierSinIntegral_oouraMori_eq`, `fourierCosIntegral_oouraMori_eq`,
     `fourierSinIntegral_oouraMori_eq_of_two_le`, `fourierCosIntegral_oouraMori_eq_of_two_le`).
   - Formalized counterexamples documenting four discrepancies in Section 5 of
     `arXiv:1704.05752v1`.

## Main declarations

- `Papers.arxiv_1704_05752.transformedMu`, `Papers.arxiv_1704_05752.transformedNu`,
  `Papers.arxiv_1704_05752.transformedSigma`, `Papers.arxiv_1704_05752.deriv_comp_pullback`,
  `Papers.arxiv_1704_05752.secondDeriv_comp_pullback`,
  `Papers.arxiv_1704_05752.transformed_secondOrderODE_pointwise`,
  `Papers.arxiv_1704_05752.transformed_secondOrderODE_iff`,
  `Papers.arxiv_1704_05752.transformed_bvp_boundary_atBot_iff`,
  `Papers.arxiv_1704_05752.transformed_bvp_boundary_atTop_iff`,
  `Papers.arxiv_1704_05752.deAbscissa_bvp_equiv`,
  `Papers.arxiv_1704_05752.deAbscissa_bvp_witness`,
  `Papers.arxiv_1704_05752.deUnitMap_secondDeriv_ratio`.
- `Papers.arxiv_1704_05752.fourierTransform`, `Papers.arxiv_1704_05752.euler_exp_I_mul_eq`,
  `Papers.arxiv_1704_05752.euler_minus_sign_counterexample`,
  `Papers.arxiv_1704_05752.fourierSinIntegral`, `Papers.arxiv_1704_05752.fourierCosIntegral`,
  `Papers.arxiv_1704_05752.fourierTransform_ofReal_eq`,
  `Papers.arxiv_1704_05752.denom_lower_atTop`, `Papers.arxiv_1704_05752.denom_lower_atBot`,
  `Papers.arxiv_1704_05752.tendsto_sub_quarter_exp_neg_atBot`,
  `Papers.arxiv_1704_05752.tendsto_neg_sub_quarter_exp_neg_atBot`,
  `Papers.arxiv_1704_05752.secondTerm_doubleExp_decay`,
  `Papers.arxiv_1704_05752.oouraMoriDeriv_doubleExp_decay`,
  `Papers.arxiv_1704_05752.tendsto_oouraMoriDeriv_atBot`,
  `Papers.arxiv_1704_05752.fourierSinIntegral_oouraMori_eq`,
  `Papers.arxiv_1704_05752.fourierCosIntegral_oouraMori_eq`,
  `Papers.arxiv_1704_05752.fourierSinIntegral_oouraMori_eq_of_two_le`,
  `Papers.arxiv_1704_05752.fourierCosIntegral_oouraMori_eq_of_two_le`,
  `Papers.arxiv_1704_05752.eq5_29_twoSided_counterexample`,
  `Papers.arxiv_1704_05752.line706_exp_bound_counterexample`,
  `Papers.arxiv_1704_05752.eq5_12_zeroLowerLimit_counterexample`.

## Source correspondence

- `arXiv:1704.05752v1`:
  - Section 4: Equations (4.1)–(4.15).
  - Section 5: Theorem 5.1, Lemmas 5.2–5.4, and Equations (5.1)–(5.49).

## Implementation notes

Four discrepancies in Section 5 of `arXiv:1704.05752v1` are formalized with explicit
counterexamples:
1. Equation (5.2) writes $e^{i x w} = \cos(w x) - i \sin(w x)$ with a minus sign instead of
   $+ i \sin(w x)$ (`euler_minus_sign_counterexample`).
2. Equation (5.12) writes the lower limit of integration in the transformed Fourier sine integral
   as $0$ rather than $-\infty$, omitting the integral over $(-\infty, 0]$ corresponding to
   $(0, M \varphi_k(0) / w]$ (`eq5_12_zeroLowerLimit_counterexample`).
3. Equation (5.29) asserts $|t| > t_0 \implies |A_1(t)| < D e^{-(k/4) e^{|t|}}$ two-sidedly,
   whereas the bound fails as $t \to +\infty$ where $|A_1(t)|$ grows exponentially
   (`eq5_29_twoSided_counterexample`).
4. In the proof of Theorem 5.1, the bound asserts $\lim_{t \to -\infty} 2 e^{k e^t / 2} = 1$ and
   $2 e^{k e^t / 2} < 1$ for $|t| > t_0$, whereas $2 e^{k e^t / 2} > 2$ for every
   $t \in \mathbb{R}$ (`line706_exp_bound_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_1704_05752

open Filter MeasureTheory Set
open scoped Topology Real

/-! ### Section 4: Second-Order Two-Point Boundary Value Problem Pullback -/

/-- Transformed first-derivative coefficient
$\mu(t) = \varphi'(t)\tilde{\mu}(\varphi(t)) - \frac{\varphi''(t)}{\varphi'(t)}$ under
$x = \varphi(t)$. -/
@[expose]
def transformedMu (μ_tilde φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv φ t * μ_tilde (φ t) - deriv (deriv φ) t / deriv φ t

/-- Transformed zeroth-derivative coefficient $\nu(t) = \varphi'(t)^2 \tilde{\nu}(\varphi(t))$ under
$x = \varphi(t)$. -/
@[expose]
def transformedNu (ν_tilde φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv φ t) ^ 2 * ν_tilde (φ t)

/-- Transformed right-hand side $\sigma(t) = \varphi'(t)^2 \tilde{\sigma}(\varphi(t))$ under
$x = \varphi(t)$. -/
@[expose]
def transformedSigma (σ_tilde φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv φ t) ^ 2 * σ_tilde (φ t)

/-- Defining formula for `transformedMu`. -/
theorem transformedMu_def (μ_tilde φ : ℝ → ℝ) (t : ℝ) :
    transformedMu μ_tilde φ t = deriv φ t * μ_tilde (φ t) - deriv (deriv φ) t / deriv φ t := rfl

/-- Defining formula for `transformedNu`. -/
theorem transformedNu_def (ν_tilde φ : ℝ → ℝ) (t : ℝ) :
    transformedNu ν_tilde φ t = (deriv φ t) ^ 2 * ν_tilde (φ t) := rfl

/-- Defining formula for `transformedSigma`. -/
theorem transformedSigma_def (σ_tilde φ : ℝ → ℝ) (t : ℝ) :
    transformedSigma σ_tilde φ t = (deriv φ t) ^ 2 * σ_tilde (φ t) := rfl

/-- First-derivative chain rule for the pullback $y(t) = \tilde{y}(\varphi(t))$:
$y'(t) = \varphi'(t) \tilde{y}'(\varphi(t))$. -/
theorem deriv_comp_pullback {y_tilde φ : ℝ → ℝ} {t φ' y_tilde' : ℝ}
    (hφ : HasDerivAt φ φ' t) (hy : HasDerivAt y_tilde y_tilde' (φ t)) :
    HasDerivAt (y_tilde ∘ φ) (φ' * y_tilde') t :=
  (hy.comp t hφ).congr_deriv (mul_comm _ _)

/-- Second-derivative chain rule for the pullback $y(t) = \tilde{y}(\varphi(t))$:
$y''(t) = \varphi''(t) \tilde{y}'(\varphi(t)) + \varphi'(t)^2 \tilde{y}''(\varphi(t))$. -/
theorem secondDeriv_comp_pullback {y_tilde φ : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hy : ContDiffOn ℝ 2 y_tilde s) (hφ : ContDiff ℝ 2 φ)
    {t : ℝ} (ht : φ t ∈ s) :
    deriv (deriv (y_tilde ∘ φ)) t =
      deriv (deriv φ) t * deriv y_tilde (φ t) +
        (deriv φ t) ^ 2 * deriv (deriv y_tilde) (φ t) := by
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ_cd1 : ContDiff ℝ 1 (deriv φ) := ((contDiff_succ_iff_deriv (n := 1)).mp hφ).2.2
  have hφ'_diff : Differentiable ℝ (deriv φ) := hφ_cd1.differentiable (by norm_num)
  have hy_diffOn : DifferentiableOn ℝ y_tilde s := hy.differentiableOn (by norm_num)
  have hy_cd1 : ContDiffOn ℝ 1 (deriv y_tilde) s :=
    ((contDiffOn_succ_iff_deriv_of_isOpen hs (n := 1)).mp hy).2.2
  have hy'_diffOn : DifferentiableOn ℝ (deriv y_tilde) s := hy_cd1.differentiableOn (by norm_num)
  have hpre : φ ⁻¹' s ∈ 𝓝 t := (hs.preimage hφ_diff.continuous).mem_nhds ht
  have hev : deriv (y_tilde ∘ φ) =ᶠ[𝓝 t] fun u ↦ deriv φ u * deriv y_tilde (φ u) := by
    filter_upwards [hpre] with u hu
    have hyu : HasDerivAt y_tilde (deriv y_tilde (φ u)) (φ u) :=
      (hy_diffOn.differentiableAt (hs.mem_nhds hu)).hasDerivAt
    exact (deriv_comp_pullback (hφ_diff u).hasDerivAt hyu).deriv
  have hcomp_deriv :
      HasDerivAt (fun u ↦ deriv y_tilde (φ u)) (deriv (deriv y_tilde) (φ t) * deriv φ t) t :=
    (hy'_diffOn.differentiableAt (hs.mem_nhds ht)).hasDerivAt.comp t (hφ_diff t).hasDerivAt
  have hprod : HasDerivAt (fun u ↦ deriv φ u * deriv y_tilde (φ u))
      (deriv (deriv φ) t * deriv y_tilde (φ t) +
        deriv φ t * (deriv (deriv y_tilde) (φ t) * deriv φ t)) t :=
    (hφ'_diff t).hasDerivAt.mul hcomp_deriv
  exact ((hprod.congr_of_eventuallyEq hev).congr_deriv (by ring)).deriv

/-- Pointwise differential-operator pullback identity at $t \in \mathbb{R}$ with
$\varphi'(t) \neq 0$:
$y''(t) + \mu(t) y'(t) + \nu(t) y(t) - \sigma(t) =
\varphi'(t)^2 (\tilde{y}''(\varphi(t)) + \tilde{\mu}(\varphi(t))\tilde{y}'(\varphi(t)) +
\tilde{\nu}(\varphi(t))\tilde{y}(\varphi(t)) - \tilde{\sigma}(\varphi(t)))$. -/
theorem transformed_secondOrderODE_pointwise
    {y_tilde μ_tilde ν_tilde σ_tilde φ : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hy : ContDiffOn ℝ 2 y_tilde s) (hφ : ContDiff ℝ 2 φ)
    {t : ℝ} (ht : φ t ∈ s) (hφ' : deriv φ t ≠ 0) :
    deriv (deriv (y_tilde ∘ φ)) t + transformedMu μ_tilde φ t * deriv (y_tilde ∘ φ) t +
        transformedNu ν_tilde φ t * (y_tilde ∘ φ) t - transformedSigma σ_tilde φ t =
      (deriv φ t) ^ 2 * (deriv (deriv y_tilde) (φ t) + μ_tilde (φ t) * deriv y_tilde (φ t) +
        ν_tilde (φ t) * y_tilde (φ t) - σ_tilde (φ t)) := by
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hy_diffOn : DifferentiableOn ℝ y_tilde s := hy.differentiableOn (by norm_num)
  have hy_deriv : HasDerivAt y_tilde (deriv y_tilde (φ t)) (φ t) :=
    (hy_diffOn.differentiableAt (hs.mem_nhds ht)).hasDerivAt
  have h1 : deriv (y_tilde ∘ φ) t = deriv φ t * deriv y_tilde (φ t) :=
    (deriv_comp_pullback (hφ_diff t).hasDerivAt hy_deriv).deriv
  have h2 : deriv (deriv (y_tilde ∘ φ)) t =
      deriv (deriv φ) t * deriv y_tilde (φ t) +
        (deriv φ t) ^ 2 * deriv (deriv y_tilde) (φ t) :=
    secondDeriv_comp_pullback hs hy hφ ht
  rw [h1, h2, transformedMu_def, transformedNu_def, transformedSigma_def, Function.comp_apply]
  field_simp [hφ']
  ring

/-- Global equivalence between the second-order linear ODE on $(a, b)$ and its pullback on
$\mathbb{R}$ under a $C^2$ bijection $\varphi : \mathbb{R} \to (a, b)$ with nonvanishing
derivative. -/
theorem transformed_secondOrderODE_iff
    {a b : ℝ} {y_tilde μ_tilde ν_tilde σ_tilde φ : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y_tilde (Set.Ioo a b)) (hφ : ContDiff ℝ 2 φ)
    (hφ_bij : Set.BijOn φ Set.univ (Set.Ioo a b)) (hφ_deriv : ∀ t : ℝ, deriv φ t ≠ 0) :
    (∀ x ∈ Set.Ioo a b,
      deriv (deriv y_tilde) x + μ_tilde x * deriv y_tilde x + ν_tilde x * y_tilde x = σ_tilde x) ↔
    (∀ t : ℝ,
      deriv (deriv (y_tilde ∘ φ)) t + transformedMu μ_tilde φ t * deriv (y_tilde ∘ φ) t +
        transformedNu ν_tilde φ t * (y_tilde ∘ φ) t = transformedSigma σ_tilde φ t) := by
  have hpt : ∀ t : ℝ,
      (deriv (deriv y_tilde) (φ t) + μ_tilde (φ t) * deriv y_tilde (φ t) +
        ν_tilde (φ t) * y_tilde (φ t) = σ_tilde (φ t)) ↔
      (deriv (deriv (y_tilde ∘ φ)) t + transformedMu μ_tilde φ t * deriv (y_tilde ∘ φ) t +
        transformedNu ν_tilde φ t * (y_tilde ∘ φ) t = transformedSigma σ_tilde φ t) := by
    intro t
    have hmem : φ t ∈ Set.Ioo a b := hφ_bij.mapsTo (Set.mem_univ t)
    have hid := transformed_secondOrderODE_pointwise
      (μ_tilde := μ_tilde) (ν_tilde := ν_tilde) (σ_tilde := σ_tilde)
      isOpen_Ioo hy hφ hmem (hφ_deriv t)
    rw [← sub_eq_zero, ← sub_eq_zero (b := transformedSigma σ_tilde φ t), hid, mul_eq_zero,
      sq_eq_zero_iff, or_iff_right (hφ_deriv t)]
  refine ⟨fun hx t ↦ (hpt t).mp (hx (φ t) (hφ_bij.mapsTo (Set.mem_univ t))), fun ht x hx ↦ ?_⟩
  obtain ⟨t, -, rfl⟩ := hφ_bij.surjOn hx
  exact (hpt t).mpr (ht t)

private lemma map_atBot_eq_nhdsGT {a : ℝ} {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_mono : StrictMono φ) (hφ_bot : Tendsto φ atBot (𝓝 a)) :
    Filter.map φ atBot = 𝓝[>] a := by
  have h_gt : ∀ t : ℝ, a < φ t := by
    intro t
    by_contra! hle
    have hlt : φ (t - 1) < φ t := hφ_mono (by linarith)
    obtain ⟨t₀, ht₀⟩ := eventually_atBot.mp (hφ_bot (Ioi_mem_nhds (by linarith)))
    have h1 : φ (min (t - 1) t₀) ≤ φ (t - 1) := hφ_mono.monotone (min_le_left _ _)
    have h2 : φ (t - 1) < φ (min (t - 1) t₀) := ht₀ _ (min_le_right _ _)
    linarith
  have hle1 : Filter.map φ atBot ≤ 𝓝[>] a :=
    tendsto_nhdsWithin_iff.mpr ⟨hφ_bot, Eventually.of_forall h_gt⟩
  refine le_antisymm hle1 fun S hS ↦ ?_
  obtain ⟨t₀, ht₀⟩ := eventually_atBot.mp hS
  refine mem_of_superset (Ioo_mem_nhdsGT (h_gt t₀)) fun x ⟨hax, hxb⟩ ↦ ?_
  obtain ⟨t₁, ht₁⟩ := eventually_atBot.mp (hφ_bot (Iio_mem_nhds hax))
  have hle_x : φ (min t₁ t₀) ≤ x := (ht₁ _ (min_le_left _ _)).le
  obtain ⟨t, ht_mem, hft⟩ :=
    intermediate_value_Icc (min_le_right t₁ t₀) hφ_cont.continuousOn ⟨hle_x, hxb.le⟩
  exact hft ▸ ht₀ t ht_mem.2

private lemma map_atTop_eq_nhdsLT {b : ℝ} {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_mono : StrictMono φ) (hφ_top : Tendsto φ atTop (𝓝 b)) :
    Filter.map φ atTop = 𝓝[<] b := by
  have h_lt : ∀ t : ℝ, φ t < b := by
    intro t
    by_contra! hle
    have hlt : φ t < φ (t + 1) := hφ_mono (by linarith)
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hφ_top (Iio_mem_nhds (by linarith)))
    have h1 : φ (t + 1) ≤ φ (max (t + 1) t₀) := hφ_mono.monotone (le_max_left _ _)
    have h2 : φ (max (t + 1) t₀) < φ (t + 1) := ht₀ _ (le_max_right _ _)
    linarith
  have hle1 : Filter.map φ atTop ≤ 𝓝[<] b :=
    tendsto_nhdsWithin_iff.mpr ⟨hφ_top, Eventually.of_forall h_lt⟩
  refine le_antisymm hle1 fun S hS ↦ ?_
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hS
  refine mem_of_superset (Ioo_mem_nhdsLT (h_lt t₀)) fun x ⟨hax, hxb⟩ ↦ ?_
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp (hφ_top (Ioi_mem_nhds hxb))
  have hx_le : x ≤ φ (max t₀ t₁) := (ht₁ _ (le_max_right _ _)).le
  obtain ⟨t, ht_mem, hft⟩ :=
    intermediate_value_Icc (le_max_left t₀ t₁) hφ_cont.continuousOn ⟨hax.le, hx_le⟩
  exact hft ▸ ht₀ t ht_mem.1

/-- Left-endpoint homogeneous Dirichlet boundary-condition equivalence
$\tilde{y}(a^+) = 0 \iff (\tilde{y} \circ \varphi)(-\infty) = 0$ for a continuous strictly
increasing transformation $\varphi$ with $\varphi(-\infty) = a$. -/
theorem transformed_bvp_boundary_atBot_iff {a : ℝ} {y_tilde φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_mono : StrictMono φ) (hφ_bot : Tendsto φ atBot (𝓝 a)) :
    Tendsto y_tilde (𝓝[>] a) (𝓝 0) ↔ Tendsto (y_tilde ∘ φ) atBot (𝓝 0) := by
  rw [← map_atBot_eq_nhdsGT hφ_cont hφ_mono hφ_bot, Filter.tendsto_map'_iff]

/-- Right-endpoint homogeneous Dirichlet boundary-condition equivalence
$\tilde{y}(b^-) = 0 \iff (\tilde{y} \circ \varphi)(+\infty) = 0$ for a continuous strictly
increasing transformation $\varphi$ with $\varphi(+\infty) = b$. -/
theorem transformed_bvp_boundary_atTop_iff {b : ℝ} {y_tilde φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_mono : StrictMono φ) (hφ_top : Tendsto φ atTop (𝓝 b)) :
    Tendsto y_tilde (𝓝[<] b) (𝓝 0) ↔ Tendsto (y_tilde ∘ φ) atTop (𝓝 0) := by
  rw [← map_atTop_eq_nhdsLT hφ_cont hφ_mono hφ_top, Filter.tendsto_map'_iff]

private lemma tendsto_deAbscissa_atBot (a b : ℝ) :
    Tendsto (deAbscissa a b) atBot (𝓝 a) := by
  have h := (tendsto_deUnitMap_atBot.const_mul ((b - a) / 2)).const_add ((a + b) / 2)
  have heq : (a + b) / 2 + (b - a) / 2 * (-1 : ℝ) = a := by ring
  rw [heq] at h
  exact h.congr fun t ↦ (deAbscissa_def a b t).symm

private lemma tendsto_deAbscissa_atTop (a b : ℝ) :
    Tendsto (deAbscissa a b) atTop (𝓝 b) := by
  have h := (tendsto_deUnitMap_atTop.const_mul ((b - a) / 2)).const_add ((a + b) / 2)
  have heq : (a + b) / 2 + (b - a) / 2 * (1 : ℝ) = b := by ring
  rw [heq] at h
  exact h.congr fun t ↦ (deAbscissa_def a b t).symm

/-- Instantiation of the second-order ODE pullback equivalence on the Takahasi–Mori
double-exponential map `deAbscissa a b` for $a < b$. -/
theorem deAbscissa_bvp_equiv {a b : ℝ} (hab : a < b)
    {y_tilde μ_tilde ν_tilde σ_tilde : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y_tilde (Set.Ioo a b)) :
    (∀ x ∈ Set.Ioo a b,
      deriv (deriv y_tilde) x + μ_tilde x * deriv y_tilde x + ν_tilde x * y_tilde x = σ_tilde x) ↔
    (∀ t : ℝ,
      deriv (deriv (y_tilde ∘ deAbscissa a b)) t +
        transformedMu μ_tilde (deAbscissa a b) t *
          deriv (y_tilde ∘ deAbscissa a b) t +
        transformedNu ν_tilde (deAbscissa a b) t *
          (y_tilde ∘ deAbscissa a b) t =
        transformedSigma σ_tilde (deAbscissa a b) t) := by
  have hbij : Set.BijOn (deAbscissa a b) Set.univ (Set.Ioo a b) := by
    refine ⟨fun t _ ↦ deAbscissa_mem_Ioo hab t,
      (strictMono_deAbscissa hab).injective.injOn, ?_⟩
    rw [Set.SurjOn, Set.image_univ, range_deAbscissa hab]
  have hderiv_ne : ∀ t : ℝ, deriv (deAbscissa a b) t ≠ 0 := fun t ↦ by
    rw [(hasDerivAt_deAbscissa a b t).deriv]
    exact (deWeight_pos hab t).ne'
  exact transformed_secondOrderODE_iff hy (contDiff_deAbscissa a b) hbij hderiv_ne

/-- Concrete boundary-value problem witness on $(-1, 1)$ for $\tilde{y}(x) = 1 - x^2$ satisfying
$\tilde{y}''(x) + \tilde{y}(x) = -1 - x^2$ with $\tilde{y}(-1^+) = \tilde{y}(1^-) = 0$, pulled
back via `deAbscissa (-1) 1` to $\mathbb{R}$. -/
theorem deAbscissa_bvp_witness :
    let y_tilde : ℝ → ℝ := fun x ↦ 1 - x ^ 2
    let μ_tilde : ℝ → ℝ := fun _ ↦ 0
    let ν_tilde : ℝ → ℝ := fun _ ↦ 1
    let σ_tilde : ℝ → ℝ := fun x ↦ -1 - x ^ 2
    let φ : ℝ → ℝ := deAbscissa (-1) 1
    (∀ t : ℝ,
      deriv (deriv (y_tilde ∘ φ)) t + transformedMu μ_tilde φ t * deriv (y_tilde ∘ φ) t +
        transformedNu ν_tilde φ t * (y_tilde ∘ φ) t = transformedSigma σ_tilde φ t) ∧
      Tendsto (y_tilde ∘ φ) atBot (𝓝 0) ∧ Tendsto (y_tilde ∘ φ) atTop (𝓝 0) := by
  intro y_tilde μ_tilde ν_tilde σ_tilde φ
  have hy_cd : ContDiff ℝ 2 y_tilde := contDiff_const.sub (contDiff_id.pow 2)
  have hy1 : ∀ x : ℝ, HasDerivAt y_tilde (-2 * x) x := fun x ↦
    ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)).congr_deriv
      (by simp only [id_eq]; ring)
  have hy2 : ∀ x : ℝ, HasDerivAt (deriv y_tilde) (-2) x := fun x ↦ by
    rw [show deriv y_tilde = fun u ↦ -2 * u from funext fun u ↦ (hy1 u).deriv]
    exact ((hasDerivAt_id x).const_mul (-2 : ℝ)).congr_deriv (by ring)
  have hode_x : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      deriv (deriv y_tilde) x + μ_tilde x * deriv y_tilde x +
        ν_tilde x * y_tilde x = σ_tilde x := by
    intro x _
    rw [(hy1 x).deriv, (hy2 x).deriv]
    dsimp [y_tilde, μ_tilde, ν_tilde, σ_tilde]
    ring
  have hode_t := (deAbscissa_bvp_equiv (by norm_num : (-1 : ℝ) < 1) hy_cd.contDiffOn).mp hode_x
  have hcont_φ : Continuous φ := (contDiff_deAbscissa (n := 1) (-1) 1).continuous
  have hmono_φ : StrictMono φ := strictMono_deAbscissa (by norm_num)
  have hbot_y : Tendsto y_tilde (𝓝[>] (-1)) (𝓝 0) := by
    have h0 : y_tilde (-1) = 0 := by norm_num [y_tilde]
    exact h0 ▸ (hy_cd.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have htop_y : Tendsto y_tilde (𝓝[<] 1) (𝓝 0) := by
    have h0 : y_tilde 1 = 0 := by norm_num [y_tilde]
    exact h0 ▸ (hy_cd.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hbot_comp :=
    (transformed_bvp_boundary_atBot_iff hcont_φ hmono_φ (tendsto_deAbscissa_atBot (-1) 1)).mp
      hbot_y
  have htop_comp :=
    (transformed_bvp_boundary_atTop_iff hcont_φ hmono_φ (tendsto_deAbscissa_atTop (-1) 1)).mp
      htop_y
  refine ⟨?_, hbot_comp, htop_comp⟩
  simpa only [φ] using hode_t

/-- Logarithmic second-derivative ratio of `deUnitMap`:
$\frac{\psi''(t)}{\psi'(t)} = \frac{\sinh t}{\cosh t} -
\pi \cosh t \, \tanh\!\left(\frac{\pi}{2}\sinh t\right)$. -/
theorem deUnitMap_secondDeriv_ratio (t : ℝ) :
    deriv (deriv deUnitMap) t / deriv deUnitMap t =
      Real.sinh t / Real.cosh t -
        Real.pi * Real.cosh t * Real.tanh (Real.pi / 2 * Real.sinh t) := by
  have hderiv_eq : deriv deUnitMap = deUnitDeriv :=
    funext fun u ↦ (hasDerivAt_deUnitMap u).deriv
  rw [hderiv_eq]
  let w : ℝ → ℝ := fun u ↦ Real.pi / 2 * Real.sinh u
  have hw : ∀ u : ℝ, HasDerivAt w (Real.pi / 2 * Real.cosh u) u := fun u ↦
    (Real.hasDerivAt_sinh u).const_mul (Real.pi / 2)
  have hnum : HasDerivAt (fun u ↦ Real.pi / 2 * Real.cosh u) (Real.pi / 2 * Real.sinh t) t :=
    (Real.hasDerivAt_cosh t).const_mul (Real.pi / 2)
  have hcosh_w :
      HasDerivAt (fun u ↦ Real.cosh (w u)) (Real.sinh (w t) * (Real.pi / 2 * Real.cosh t)) t :=
    (Real.hasDerivAt_cosh (w t)).comp t (hw t)
  have hden : HasDerivAt (fun u ↦ (Real.cosh (w u)) ^ 2)
      (2 * (Real.cosh (w t)) ^ (2 - 1) * (Real.sinh (w t) * (Real.pi / 2 * Real.cosh t))) t :=
    hcosh_w.pow 2
  have hden_ne : (Real.cosh (w t)) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos (w t)).ne'
  have hquot : HasDerivAt deUnitDeriv
      (((Real.pi / 2 * Real.sinh t) * (Real.cosh (w t)) ^ 2 -
        (Real.pi / 2 * Real.cosh t) * (2 * (Real.cosh (w t)) ^ (2 - 1) *
          (Real.sinh (w t) * (Real.pi / 2 * Real.cosh t)))) /
        ((Real.cosh (w t)) ^ 2) ^ 2) t :=
    hnum.div hden hden_ne
  rw [hquot.deriv, deUnitDeriv_def, Real.tanh_eq_sinh_div_cosh]
  simp only [w, Nat.add_one_sub_one, pow_one]
  have hcw_ne : Real.cosh (Real.pi / 2 * Real.sinh t) ≠ 0 := (Real.cosh_pos _).ne'
  have hct_ne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  field_simp [Real.pi_ne_zero, hcw_ne, hct_ne]

/-! ### Section 5: Evaluation of Fourier-Type Integrals -/

/-- Complex Fourier transform
$\hat{f}(w) = \int_{-\infty}^{+\infty} f(x) e^{i w x}\,\mathrm{d}x$. -/
@[expose]
def fourierTransform (f : ℝ → ℂ) (w : ℝ) : ℂ :=
  ∫ x : ℝ, f x * Complex.exp (Complex.I * ((w * x : ℝ) : ℂ))

/-- Defining formula for `fourierTransform`. -/
theorem fourierTransform_def (f : ℝ → ℂ) (w : ℝ) :
    fourierTransform f w = ∫ x : ℝ, f x * Complex.exp (Complex.I * ((w * x : ℝ) : ℂ)) := rfl

/-- Euler's formula $e^{i w x} = \cos(w x) + i \sin(w x)$ for real $w, x$. -/
theorem euler_exp_I_mul_eq (w x : ℝ) :
    Complex.exp (Complex.I * ((w * x : ℝ) : ℂ)) =
      (Real.cos (w * x) : ℂ) + Complex.I * (Real.sin (w * x) : ℂ) := by
  rw [mul_comm Complex.I ((w * x : ℝ) : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, mul_comm Complex.I]

/-- Counterexample showing that the minus sign in $e^{i w x} = \cos(w x) - i \sin(w x)$ is false:
at $w = 1, x = 1$, $\mathrm{Im}(e^i) = \sin 1 > 0 \neq -\sin 1$. -/
theorem euler_minus_sign_counterexample :
    Complex.exp (Complex.I * ((1 * 1 : ℝ) : ℂ)) ≠
      (Real.cos (1 * 1) : ℂ) - Complex.I * (Real.sin (1 * 1) : ℂ) := by
  intro h
  rw [euler_exp_I_mul_eq] at h
  have him := congr_arg Complex.im h
  simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add] at him
  have hsin_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  linarith

/-- Half-line Fourier sine integral $I_s = \int_0^\infty f_1(x) \sin(w x)\,\mathrm{d}x$. -/
@[expose]
def fourierSinIntegral (f₁ : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∫ x in Set.Ioi 0, f₁ x * Real.sin (w * x)

/-- Half-line Fourier cosine integral $I_c = \int_0^\infty f_1(x) \cos(w x)\,\mathrm{d}x$. -/
@[expose]
def fourierCosIntegral (f₁ : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∫ x in Set.Ioi 0, f₁ x * Real.cos (w * x)

/-- Defining formula for `fourierSinIntegral`. -/
theorem fourierSinIntegral_def (f₁ : ℝ → ℝ) (w : ℝ) :
    fourierSinIntegral f₁ w = ∫ x in Set.Ioi 0, f₁ x * Real.sin (w * x) := rfl

/-- Defining formula for `fourierCosIntegral`. -/
theorem fourierCosIntegral_def (f₁ : ℝ → ℝ) (w : ℝ) :
    fourierCosIntegral f₁ w = ∫ x in Set.Ioi 0, f₁ x * Real.cos (w * x) := rfl

/-- Decomposition of `fourierTransform` for a real-valued function into full-line cosine and sine
integrals. -/
theorem fourierTransform_ofReal_eq {f : ℝ → ℝ} {w : ℝ}
    (hc : Integrable (fun x : ℝ ↦ f x * Real.cos (w * x)))
    (hs : Integrable (fun x : ℝ ↦ f x * Real.sin (w * x))) :
    fourierTransform (fun x ↦ (f x : ℂ)) w =
      ((∫ x : ℝ, f x * Real.cos (w * x) : ℝ) : ℂ) +
        Complex.I * ((∫ x : ℝ, f x * Real.sin (w * x) : ℝ) : ℂ) := by
  have heq : (fun x : ℝ ↦ (f x : ℂ) * Complex.exp (Complex.I * ((w * x : ℝ) : ℂ))) =
      fun x : ℝ ↦ Complex.ofRealCLM (f x * Real.cos (w * x)) +
        Complex.I * Complex.ofRealCLM (f x * Real.sin (w * x)) := by
    ext x
    rw [euler_exp_I_mul_eq]
    change (f x : ℂ) * ((Real.cos (w * x) : ℂ) + Complex.I * (Real.sin (w * x) : ℂ)) =
      ((f x * Real.cos (w * x) : ℝ) : ℂ) + Complex.I * ((f x * Real.sin (w * x) : ℝ) : ℂ)
    push_cast
    ring
  have h1 : Integrable (fun x : ℝ ↦ Complex.ofRealCLM (f x * Real.cos (w * x))) := hc.ofReal
  have h2 : Integrable (fun x : ℝ ↦ Complex.I * Complex.ofRealCLM (f x * Real.sin (w * x))) :=
    hs.ofReal.const_mul Complex.I
  rw [fourierTransform_def, heq, integral_add h1 h2, integral_const_mul,
    Complex.ofRealCLM.integral_comp_comm hc, Complex.ofRealCLM.integral_comp_comm hs]
  rfl

/-- For $k > 0$, there exists $t_0 \in \mathbb{R}$ such that for all $t > t_0$,
$\frac{1}{2} \exp(-k \sinh t) < |1 - \exp(-k \sinh t)|$. -/
theorem denom_lower_atTop {k : ℝ} (hk : 0 < k) :
    ∃ t₀ : ℝ, ∀ t > t₀,
      (1 / 2 : ℝ) * Real.exp (-k * Real.sinh t) < |1 - Real.exp (-k * Real.sinh t)| :=
  exists_abs_one_sub_exp_gt_half_atTop hk

/-- For $k > 0$, there exists $t_0 \in \mathbb{R}$ such that for all $t < t_0$,
$\frac{1}{2} \exp(-k \sinh t) < |1 - \exp(-k \sinh t)|$. -/
theorem denom_lower_atBot {k : ℝ} (hk : 0 < k) :
    ∃ t₀ : ℝ, ∀ t < t₀,
      (1 / 2 : ℝ) * Real.exp (-k * Real.sinh t) < |1 - Real.exp (-k * Real.sinh t)| :=
  exists_abs_one_sub_exp_gt_half_atBot hk

/-- For $k > 0$, $t - \frac{k}{4} e^{-t} \to -\infty$ as $t \to -\infty$. -/
theorem tendsto_sub_quarter_exp_neg_atBot {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t : ℝ ↦ t - (k / 4) * Real.exp (-t)) atBot atBot :=
  tendsto_sub_mul_exp_neg_atBot (by linarith)

/-- For $k > 0$, $-t - \frac{k}{4} e^{-t} \to -\infty$ as $t \to -\infty$. -/
theorem tendsto_neg_sub_quarter_exp_neg_atBot {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t : ℝ ↦ -t - (k / 4) * Real.exp (-t)) atBot atBot :=
  tendsto_neg_sub_mul_exp_neg_atBot (by linarith)

/-- Quarter-rate double-exponential decay of `oouraMoriSecondTerm k t` as
$t \to -\infty$ for $k > 0$. -/
theorem secondTerm_doubleExp_decay {k : ℝ} (hk : 0 < k) :
    ∃ D > 0, ∃ t₀ : ℝ, ∀ t < t₀,
      |oouraMoriSecondTerm k t| ≤ D * Real.exp (-(k / 4) * Real.exp (-t)) :=
  exists_abs_oouraMoriSecondTerm_le_doubleExp hk (by linarith)

/-- Quarter-rate double-exponential decay of `oouraMoriDeriv k t` as $t \to -\infty$ for
$k > 0$. -/
theorem oouraMoriDeriv_doubleExp_decay {k : ℝ} (hk : 0 < k) :
    ∃ D > 0, ∃ t₀ : ℝ, ∀ t < t₀,
      |oouraMoriDeriv k t| ≤ D * Real.exp (-(k / 4) * Real.exp (-t)) :=
  exists_abs_oouraMoriDeriv_le_quarter hk

/-- Ooura–Mori Fourier sine integral pullback identity for $k > 0$:
$\int_0^\infty f_1(x) \sin(w x)\,\mathrm{d}x =
\int_{-\infty}^\infty \mathrm{oouraMoriSinPullback}(f_1, k, M, w, t)\,\mathrm{d}t$. -/
theorem fourierSinIntegral_oouraMori_eq {f₁ : ℝ → ℝ} {k M w : ℝ}
    (hk : 0 < k) (hM : 0 < M) (hw : 0 < w)
    (hf_cont : ContinuousOn f₁ (Set.Ioi 0))
    (hf_int : IntegrableOn (fun x ↦ f₁ x * Real.sin (w * x)) (Set.Ioi 0))
    (hpull_int : Integrable (oouraMoriSinPullback f₁ k M w)) :
    fourierSinIntegral f₁ w = ∫ t : ℝ, oouraMoriSinPullback f₁ k M w t :=
  integral_oouraMori_sin_eq hk hM hw hf_cont hf_int hpull_int

/-- Ooura–Mori shifted Fourier cosine integral pullback identity for $k > 0$:
$\int_0^\infty f_1(x) \cos(w x)\,\mathrm{d}x =
\int_{-\infty}^\infty \mathrm{oouraMoriCosPullback}(f_1, k, M, w, t)\,\mathrm{d}t$. -/
theorem fourierCosIntegral_oouraMori_eq {f₁ : ℝ → ℝ} {k M w : ℝ}
    (hk : 0 < k) (hM : 0 < M) (hw : 0 < w)
    (hf_cont : ContinuousOn f₁ (Set.Ioi 0))
    (hf_int : IntegrableOn (fun x ↦ f₁ x * Real.cos (w * x)) (Set.Ioi 0))
    (hpull_int : Integrable (oouraMoriCosPullback f₁ k M w)) :
    fourierCosIntegral f₁ w = ∫ t : ℝ, oouraMoriCosPullback f₁ k M w t :=
  integral_oouraMori_cos_eq hk hM hw hf_cont hf_int hpull_int

/-- Monotone ($k \ge 2$) Ooura–Mori Fourier sine integral pullback identity without continuity or
separate pullback-integrability hypotheses. -/
theorem fourierSinIntegral_oouraMori_eq_of_two_le {f₁ : ℝ → ℝ} {k M w : ℝ}
    (hk : 2 ≤ k) (hM : 0 < M) (hw : 0 < w) :
    fourierSinIntegral f₁ w = ∫ t : ℝ, oouraMoriSinPullback f₁ k M w t :=
  integral_oouraMori_sin_eq_of_two_le hk hM hw

/-- Monotone ($k \ge 2$) Ooura–Mori shifted Fourier cosine integral pullback identity without
continuity or separate pullback-integrability hypotheses. -/
theorem fourierCosIntegral_oouraMori_eq_of_two_le {f₁ : ℝ → ℝ} {k M w : ℝ}
    (hk : 2 ≤ k) (hM : 0 < M) (hw : 0 < w) :
    fourierCosIntegral f₁ w = ∫ t : ℝ, oouraMoriCosPullback f₁ k M w t :=
  integral_oouraMori_cos_eq_of_two_le hk hM hw

/-- Counterexample showing that the two-sided $|t| > t_0$ double-exponential upper bound in
Equation (5.29) fails as $t \to +\infty$ for every $k > 0$, $D \in \mathbb{R}$, and
$t_0 \in \mathbb{R}$ on $A_1(t) = \frac{k t \cosh t}{1 - e^{-k \sinh t}}$. -/
theorem eq5_29_twoSided_counterexample {k : ℝ} (hk : 0 < k) (D t₀ : ℝ) :
    ∃ t : ℝ, |t| > t₀ ∧
      D * Real.exp (-(k / 4) * Real.exp |t|) ≤
        |k * t * Real.cosh t / (1 - Real.exp (-k * Real.sinh t))| := by
  let t : ℝ := max 1 (max (t₀ + 1) (D / k + 1))
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := by linarith
  have ht_abs : |t| = t := abs_of_pos ht_pos
  have ht0 : t₀ < |t| := by
    rw [ht_abs]
    have h1 : t₀ + 1 ≤ max (t₀ + 1) (D / k + 1) := le_max_left _ _
    have h2 : max (t₀ + 1) (D / k + 1) ≤ t := le_max_right _ _
    linarith
  have hD_le : D ≤ k * t := by
    have h1 : D / k + 1 ≤ max (t₀ + 1) (D / k + 1) := le_max_right _ _
    have h2 : max (t₀ + 1) (D / k + 1) ≤ t := le_max_right _ _
    have hdiv : D / k ≤ t := by linarith
    calc D = k * (D / k) := by field_simp [hk.ne']
      _ ≤ k * t := mul_le_mul_of_nonneg_left hdiv hk.le
  have hsinh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht_pos
  have hksinh_pos : 0 < k * Real.sinh t := mul_pos hk hsinh_pos
  have hexp_lt : Real.exp (-k * Real.sinh t) < 1 := by
    rw [neg_mul]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hksinh_pos)
  have hexp_pos : 0 < Real.exp (-k * Real.sinh t) := Real.exp_pos _
  have hden_pos : 0 < 1 - Real.exp (-k * Real.sinh t) := sub_pos.mpr hexp_lt
  have hden_lt : 1 - Real.exp (-k * Real.sinh t) < 1 := sub_lt_self 1 hexp_pos
  have hcosh_ge : 1 ≤ Real.cosh t := Real.one_le_cosh t
  have hnum_ge : k * t ≤ k * t * Real.cosh t :=
    le_mul_of_one_le_right (by positivity) hcosh_ge
  have hrhs_pos : 0 < k * t * Real.cosh t / (1 - Real.exp (-k * Real.sinh t)) := by
    positivity
  have hrhs_abs :
      |k * t * Real.cosh t / (1 - Real.exp (-k * Real.sinh t))| =
        k * t * Real.cosh t / (1 - Real.exp (-k * Real.sinh t)) :=
    abs_of_pos hrhs_pos
  have hrhs_ge :
      k * t ≤ |k * t * Real.cosh t / (1 - Real.exp (-k * Real.sinh t))| := by
    rw [hrhs_abs]
    have hle :
        k * t * Real.cosh t ≤ k * t * Real.cosh t / (1 - Real.exp (-k * Real.sinh t)) :=
      le_div_self (by positivity) hden_pos hden_lt.le
    exact hnum_ge.trans hle
  have hexp_le : Real.exp (-(k / 4) * Real.exp |t|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le)
  have hlhs_le : D * Real.exp (-(k / 4) * Real.exp |t|) ≤ k * t := by
    rcases le_total D 0 with hD0 | hD0
    · exact (mul_nonpos_of_nonpos_of_nonneg hD0 (Real.exp_pos _).le).trans (by positivity)
    · have hmul : D * Real.exp (-(k / 4) * Real.exp |t|) ≤ D * 1 :=
        mul_le_mul_of_nonneg_left hexp_le hD0
      linarith
  exact ⟨t, ht0, hlhs_le.trans hrhs_ge⟩

/-- Counterexample showing that $2 \exp(k e^t / 2) < 1$ fails for all $k > 0$ and
$t \in \mathbb{R}$, since $2 \exp(k e^t / 2) > 2$. -/
theorem line706_exp_bound_counterexample {k : ℝ} (hk : 0 < k) (t : ℝ) :
    ¬ (2 * Real.exp (k * (Real.exp t / 2)) < 1) := by
  have hpos : 0 < k * (Real.exp t / 2) := mul_pos hk (half_pos (Real.exp_pos t))
  have hexp : 1 < Real.exp (k * (Real.exp t / 2)) := Real.one_lt_exp_iff.mpr hpos
  linarith

/-- Counterexample showing that integrating `oouraMoriSinPullback` over $(0, \infty)$ instead of
$\mathbb{R}$ (Equation (5.12)) fails to equal `fourierSinIntegral`: for $f_1(x) = e^{-x}$ and
$(k, M, w) = (2, 1, 1)$, $\varphi_2(0) = 1/2 > 0$, so the omitted interval $(-\infty, 0]$ has
strictly positive integral. -/
theorem eq5_12_zeroLowerLimit_counterexample :
    fourierSinIntegral (fun x ↦ Real.exp (-x)) 1 ≠
      ∫ t in Set.Ioi (0 : ℝ),
        oouraMoriSinPullback (fun x ↦ Real.exp (-x)) 2 1 1 t := by
  let g : ℝ → ℝ := oouraMoriSinPullback (fun x ↦ Real.exp (-x)) 2 1 1
  have hfull : fourierSinIntegral (fun x ↦ Real.exp (-x)) 1 = ∫ t : ℝ, g t := by
    simpa only [fourierSinIntegral_def, one_mul] using oouraMori_exp_sin_pullback_eq
  have hg_int : Integrable g := by
    rw [integrable_oouraMori_sin_pullback_iff (le_refl 2) zero_lt_one zero_lt_one]
    refine (integrableOn_exp_neg_Ioi 0).mono' ?_ ?_
    · exact ((Real.continuous_exp.comp continuous_neg).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-x))]
      exact mul_le_of_le_one_right (Real.exp_pos (-x)).le (Real.abs_sin_le_one _)
  have hsplit : (∫ t in Set.Iic (0 : ℝ), g t) + (∫ t in Set.Ioi (0 : ℝ), g t) = ∫ t : ℝ, g t := by
    simpa only [Set.compl_Iic] using integral_add_compl measurableSet_Iic hg_int
  have hg_pos : ∀ t ∈ Set.Iic (0 : ℝ), 0 < g t := by
    intro t ht
    have hmap_pos : 0 < oouraMoriMap 2 t := oouraMoriMap_pos zero_lt_two t
    have hmap_le : oouraMoriMap 2 t ≤ 1 / 2 := by
      simpa using (strictMono_oouraMoriMap_of_two_le (le_refl 2)).monotone ht
    have hmap_lt_pi : oouraMoriMap 2 t < Real.pi := by
      linarith [Real.two_le_pi]
    have hsin_pos : 0 < Real.sin (1 * oouraMoriMap 2 t) := by
      simpa using Real.sin_pos_of_pos_of_lt_pi hmap_pos hmap_lt_pi
    have hderiv_pos : 0 < oouraMoriDeriv 2 t :=
      oouraMoriDeriv_pos_of_two_le (le_refl 2) t
    have hexp_pos : 0 < Real.exp (-(1 * oouraMoriMap 2 t / 1)) := Real.exp_pos _
    dsimp [g]
    rw [oouraMoriSinPullback_def]
    positivity
  have hiic_pos : 0 < ∫ t in Set.Iic (0 : ℝ), g t := by
    refine (integral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Iic fun t ht ↦ (hg_pos t ht).le)
      hg_int.integrableOn).mpr ?_
    have hsub : Set.Iic (0 : ℝ) ⊆ Function.support g := fun t ht ↦ (hg_pos t ht).ne'
    rw [Measure.restrict_apply' measurableSet_Iic, Set.inter_eq_right.mpr hsub, Real.volume_Iic]
    exact by simp
  linarith

end Papers.arxiv_1704_05752

end
