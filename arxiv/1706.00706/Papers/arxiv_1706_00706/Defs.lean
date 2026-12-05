module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wanwan Wang, "Existence and nonexistence of
solutions to Choquard equations", arXiv:1706.00706v1, https://arxiv.org/abs/1706.00706v1.
Original paper copyright (c) 2017 Wanwan Wang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import PaperLib.Analysis.SemilinearEllipticSplitting.LionsVanishing
import PaperLib.MeasureTheory.Integral.RieszPositivity
import TauCeti.Analysis.Sobolev.W1p.Density

/-!
# Nonlocal Choquard Functionals, Admissible HLS–Sobolev Exponents, and Ground States

This module develops the variational framework on $H^1(\mathbb{R}^N)$ for the two-exponent
nonlinear Choquard equation
$$
  -\Delta u + u = q (I_\alpha * |u|^p) |u|^{q - 2} u + p (I_\alpha * |u|^q) |u|^{p - 2} u
  \quad \text{in } \mathbb{R}^N,
$$
formalizing the Riesz potential $I_\alpha$, the asymmetric nonlocal Choquard functional,
Hardy–Littlewood–Sobolev and Fubini pairings, strict positivity on nonzero profiles, the sharp
Fourier–Motzkin $H^1(\mathbb{R}^N)$ HLS–Sobolev exponent regime, the constrained minimization
problem $M_p$, weak solutions, and ground state solutions.

## Main declarations

* `Papers.arxiv_1706_00706.ChoquardH1`: whole-space Sobolev space $H^1(\mathbb{R}^N)$ on
  `EuclideanSpace ℝ (Fin N)`.
* `Papers.arxiv_1706_00706.rieszNormConst`, `Papers.arxiv_1706_00706.rieszNormConst_pos`,
  `Papers.arxiv_1706_00706.choquardRieszKernel`,
  `Papers.arxiv_1706_00706.choquardRieszKernel_nonneg`,
  `Papers.arxiv_1706_00706.choquardRieszKernel_pos`: Riesz normalization constant
  $\Gamma((N - \alpha)/2) / (\pi^{N/2} 2^\alpha \Gamma(\alpha/2))$ and kernel
  $I_\alpha(x) = C_{N,\alpha} \|x\|^{\alpha - N}$.
* `Papers.arxiv_1706_00706.choquardRieszConv`,
  `Papers.arxiv_1706_00706.choquardBilinearPairing`,
  `Papers.arxiv_1706_00706.choquardNonlocalTerm`: Riesz convolution $I_\alpha * f$, bilinear Riesz
  pairing, and nonlocal Choquard functional $\int_{\mathbb{R}^N} (I_\alpha * |f|^p)(x) |f(x)|^q$,
  together with translation, scaling, symmetry, Fubini, HLS
  (`Papers.arxiv_1706_00706.exists_choquardBilinearPairing_hls_bound`), and strict positivity
  (`Papers.arxiv_1706_00706.choquardNonlocalTerm_pos_of_not_ae_zero`) theorems.
* `Papers.arxiv_1706_00706.IsAdmissibleChoquardExponents`,
  `Papers.arxiv_1706_00706.exists_hls_sobolev_exponents`,
  `Papers.arxiv_1706_00706.exists_choquardNonlocalTerm_h1_bound`,
  `Papers.arxiv_1706_00706.isAdmissibleChoquardExponents_three_two_two_three`: sharp
  $H^1(\mathbb{R}^N)$
  HLS–Sobolev admissibility predicate, Fourier–Motzkin exponent existence, global $H^1$ nonlocal
  bound and strict positivity equivalence, and concrete intended-domain witness $(3, 2, 2, 3)$.
* `Papers.arxiv_1706_00706.choquardH1NormSq`, `Papers.arxiv_1706_00706.choquardEnergy`,
  `Papers.arxiv_1706_00706.choquardMinSet`, `Papers.arxiv_1706_00706.choquardMinValue`,
  `Papers.arxiv_1706_00706.choquardMinSet_nonempty`,
  `Papers.arxiv_1706_00706.choquardMinValue_pos`,
  `Papers.arxiv_1706_00706.choquardMinValue_mul_rpow_le`: $H^1(\mathbb{R}^N)$ squared norm, energy
  functional $E$, unit nonlocal constraint manifold, and strictly positive infimum $M_p > 0$.
* `Papers.arxiv_1706_00706.choquardNonlinearity`, `Papers.arxiv_1706_00706.IsChoquardWeakSol`,
  `Papers.arxiv_1706_00706.IsChoquardGroundState`: Euler–Lagrange nonlinearity, distributional
  weak
  solutions on $H^1(\mathbb{R}^N)$, and ground state solutions.

## Source correspondence

From `main.tex` (`arXiv:1706.00706v1`):

* Abstract Eq. (1), Eq. (1.1): `rieszNormConst`, `choquardRieszKernel`, `choquardRieszConv`,
  `choquardNonlocalTerm`, `choquardH1NormSq`, `choquardEnergy`, `choquardNonlinearity`,
  `IsChoquardWeakSol`, `IsChoquardGroundState`.
* Abstract Eq. (2), Eq. (1.3), Theorem 1.1: `IsAdmissibleChoquardExponents`,
  `exists_hls_sobolev_exponents`, `exists_choquardNonlocalTerm_h1_bound`,
  `isAdmissibleChoquardExponents_three_two_two_three`.
* Eq. (1.4) / Eq. (3.1), Proposition 3.1: `choquardMinSet`, `choquardMinValue`,
  `choquardMinSet_nonempty`, `choquardMinValue_pos`, `choquardMinValue_mul_rpow_le`.

## Formalization Notes

Statement discrepancy / formalization note on Abstract Eq. (2) and Eq. (1.3): in the variational
formulation on $H^1(\mathbb{R}^N)$ ($N \ge 3$, $0 < \alpha < N$), controlling
$\int_{\mathbb{R}^N} (I_\alpha * |u|^p) |u|^q\,dx$ via the Hardy–Littlewood–Sobolev inequality
($1 < a, b$ with $1 / a + 1 / b + (N - \alpha) / N = 2$) and the subcritical Sobolev embeddings
$H^1(\mathbb{R}^N) \hookrightarrow L^{p a}(\mathbb{R}^N) \cap L^{q b}(\mathbb{R}^N)$
($2 < p a, q b < 2 N / (N - 2)$) requires the individual exponent bounds
$2 \alpha / N < p < 2 N / (N - 2)$ and $2 \alpha / N < q < 2 N / (N - 2)$ alongside the sum bounds
$2 (N + \alpha) / N < p + q < 2 (N + \alpha) / (N - 2)$. By Fourier–Motzkin elimination
(`exists_hls_sobolev_exponents`), this combined system (`IsAdmissibleChoquardExponents`) is both
necessary and sufficient for such HLS–Sobolev pairs $(a, b)$ to exist.
-/

public section

noncomputable section

namespace Papers.arxiv_1706_00706

open TauCeti Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- The whole-space Sobolev space $H^1(\mathbb{R}^N) = W^{1,2}(\mathbb{R}^N)$ on
`EuclideanSpace ℝ (Fin N)`. -/
abbrev ChoquardH1 (N : ℕ) : Type :=
  W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) 2

/-! ### 1. Riesz potential, convolution, and nonlocal Choquard functional -/

section RieszAndNonlocal

/-- Normalization constant
$\Gamma((N - \alpha) / 2) / (\pi^{N / 2} 2^\alpha \Gamma(\alpha / 2))$ of the Riesz potential
$I_\alpha$ on $\mathbb{R}^N$. -/
def rieszNormConst (N : ℕ) (α : ℝ) : ℝ :=
  Real.Gamma (((N : ℝ) - α) / 2) /
    (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2))

/-- Definitional formula for `Papers.arxiv_1706_00706.rieszNormConst`. -/
theorem rieszNormConst_def (N : ℕ) (α : ℝ) :
    rieszNormConst N α =
      Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2)) := by
  rfl

/-- For $0 < \alpha < N$, the Riesz normalization constant `rieszNormConst N α` is strictly
positive. -/
theorem rieszNormConst_pos {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) :
    0 < rieszNormConst N α := by
  rw [rieszNormConst_def]
  have h1 : 0 < Real.Gamma (((N : ℝ) - α) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hpi : 0 < Real.pi ^ ((N : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  positivity

/-- For $0 < \alpha < N$, the Riesz normalization constant `rieszNormConst N α` is nonnegative. -/
theorem rieszNormConst_nonneg {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) :
    0 ≤ rieszNormConst N α :=
  (rieszNormConst_pos hα₀ hαN).le

/-- The Riesz potential kernel $I_\alpha(x) = C_{N,\alpha} \|x\|^{\alpha - N}$ on
$\mathbb{R}^N$. -/
def choquardRieszKernel (N : ℕ) (α : ℝ) (x : ℝ^[N]) : ℝ :=
  rieszNormConst N α * ‖x‖ ^ (α - (N : ℝ))

/-- Definitional formula for `Papers.arxiv_1706_00706.choquardRieszKernel`. -/
theorem choquardRieszKernel_def (N : ℕ) (α : ℝ) (x : ℝ^[N]) :
    choquardRieszKernel N α x = rieszNormConst N α * ‖x‖ ^ (α - (N : ℝ)) := by
  rfl

/-- Evenness $I_\alpha(-x) = I_\alpha(x)$ of the Riesz potential kernel. -/
@[simp, grind =]
theorem choquardRieszKernel_neg (N : ℕ) (α : ℝ) (x : ℝ^[N]) :
    choquardRieszKernel N α (-x) = choquardRieszKernel N α x := by
  simp [choquardRieszKernel_def, norm_neg]

/-- Symmetry $I_\alpha(x - y) = I_\alpha(y - x)$ of the Riesz potential kernel. -/
theorem choquardRieszKernel_sub_comm (N : ℕ) (α : ℝ) (x y : ℝ^[N]) :
    choquardRieszKernel N α (x - y) = choquardRieszKernel N α (y - x) := by
  rw [← choquardRieszKernel_neg, neg_sub]

/-- At $x = 0$, `choquardRieszKernel N α 0 = 0` for every $(N, \alpha)$. -/
@[simp, grind =]
theorem choquardRieszKernel_zero (N : ℕ) (α : ℝ) :
    choquardRieszKernel N α 0 = 0 := by
  rw [choquardRieszKernel_def, norm_zero]
  by_cases hα : α - (N : ℝ) = 0
  · have hNα : ((N : ℝ) - α) / 2 = 0 := by linarith
    rw [rieszNormConst_def, hNα, Real.Gamma_zero, zero_div, zero_mul]
  · rw [Real.zero_rpow hα, mul_zero]

/-- Pointwise nonnegativity of `choquardRieszKernel N α` for $0 < \alpha < N$. -/
theorem choquardRieszKernel_nonneg {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (x : ℝ^[N]) : 0 ≤ choquardRieszKernel N α x := by
  rw [choquardRieszKernel_def]
  exact mul_nonneg (rieszNormConst_nonneg hα₀ hαN) (Real.rpow_nonneg (norm_nonneg x) _)

/-- Strict positivity of `choquardRieszKernel N α x` for $0 < \alpha < N$ and $x \neq 0$. -/
theorem choquardRieszKernel_pos {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    {x : ℝ^[N]} (hx : x ≠ 0) : 0 < choquardRieszKernel N α x := by
  rw [choquardRieszKernel_def]
  exact mul_pos (rieszNormConst_pos hα₀ hαN) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _)

/-- Riesz potential convolution $(I_\alpha * f)(x) = \int_{\mathbb{R}^N} I_\alpha(x - y) f(y)\,dy$
on $\mathbb{R}^N$. -/
def choquardRieszConv {N : ℕ} (α : ℝ) (f : ℝ^[N] → ℝ) (x : ℝ^[N]) : ℝ :=
  ∫ y : ℝ^[N], choquardRieszKernel N α (x - y) * f y

/-- Definitional formula for `Papers.arxiv_1706_00706.choquardRieszConv`. -/
theorem choquardRieszConv_def {N : ℕ} (α : ℝ) (f : ℝ^[N] → ℝ) (x : ℝ^[N]) :
    choquardRieszConv α f x = ∫ y : ℝ^[N], choquardRieszKernel N α (x - y) * f y := by
  rfl

/-- Convolution of `choquardRieszKernel` with the zero function vanishes identically. -/
@[simp, grind =]
theorem choquardRieszConv_zero {N : ℕ} (α : ℝ) (x : ℝ^[N]) :
    choquardRieszConv α (0 : ℝ^[N] → ℝ) x = 0 := by
  simp [choquardRieszConv_def]

/-- Almost-everywhere congruence for `choquardRieszConv`. -/
theorem choquardRieszConv_congr_ae {N : ℕ} (α : ℝ) {f g : ℝ^[N] → ℝ}
    (hfg : f =ᵐ[volume] g) (x : ℝ^[N]) :
    choquardRieszConv α f x = choquardRieszConv α g x := by
  rw [choquardRieszConv_def, choquardRieszConv_def]
  exact integral_congr_ae (hfg.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Nonnegativity of `choquardRieszConv α f x` for $0 < \alpha < N$ and
$0 \le_{\mathrm{a.e.}} f$. -/
theorem choquardRieszConv_nonneg {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    {f : ℝ^[N] → ℝ} (hf : 0 ≤ᵐ[volume] f) (x : ℝ^[N]) :
    0 ≤ choquardRieszConv α f x := by
  rw [choquardRieszConv_def]
  exact integral_nonneg_of_ae
    (hf.mono fun y hy ↦ mul_nonneg (choquardRieszKernel_nonneg hα₀ hαN _) hy)

/-- Scalar multiplication law $(I_\alpha * (c f))(x) = c (I_\alpha * f)(x)$. -/
theorem choquardRieszConv_const_mul {N : ℕ} (α : ℝ) (c : ℝ) (f : ℝ^[N] → ℝ) (x : ℝ^[N]) :
    choquardRieszConv α (fun y ↦ c * f y) x = c * choquardRieszConv α f x := by
  rw [choquardRieszConv_def, choquardRieszConv_def, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; ring)

/-- Negation law $(I_\alpha * (-f))(x) = -(I_\alpha * f)(x)$. -/
@[simp, grind =]
theorem choquardRieszConv_neg {N : ℕ} (α : ℝ) (f : ℝ^[N] → ℝ) (x : ℝ^[N]) :
    choquardRieszConv α (-f) x = -choquardRieszConv α f x := by
  simpa only [Pi.neg_def, neg_one_mul] using choquardRieszConv_const_mul α (-1) f x

/-- Addition law for `choquardRieszConv` at a point $x$ where both kernel products are
integrable. -/
theorem choquardRieszConv_add {N : ℕ} (α : ℝ) {f g : ℝ^[N] → ℝ} {x : ℝ^[N]}
    (hf : Integrable (fun y ↦ choquardRieszKernel N α (x - y) * f y) volume)
    (hg : Integrable (fun y ↦ choquardRieszKernel N α (x - y) * g y) volume) :
    choquardRieszConv α (fun y ↦ f y + g y) x =
      choquardRieszConv α f x + choquardRieszConv α g x := by
  rw [choquardRieszConv_def, choquardRieszConv_def, choquardRieszConv_def, ← integral_add hf hg]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; ring)

/-- Subtraction law for `choquardRieszConv` at a point $x$ where both kernel products are
integrable. -/
theorem choquardRieszConv_sub {N : ℕ} (α : ℝ) {f g : ℝ^[N] → ℝ} {x : ℝ^[N]}
    (hf : Integrable (fun y ↦ choquardRieszKernel N α (x - y) * f y) volume)
    (hg : Integrable (fun y ↦ choquardRieszKernel N α (x - y) * g y) volume) :
    choquardRieszConv α (fun y ↦ f y - g y) x =
      choquardRieszConv α f x - choquardRieszConv α g x := by
  rw [choquardRieszConv_def, choquardRieszConv_def, choquardRieszConv_def, ← integral_sub hf hg]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; ring)

/-- Spatial translation covariance $(I_\alpha * f(\cdot - z))(x) = (I_\alpha * f)(x - z)$. -/
theorem choquardRieszConv_translate {N : ℕ} (α : ℝ) (f : ℝ^[N] → ℝ) (z x : ℝ^[N]) :
    choquardRieszConv α (fun y ↦ f (y - z)) x = choquardRieszConv α f (x - z) := by
  rw [choquardRieszConv_def, choquardRieszConv_def]
  have hsub : ∀ y : ℝ^[N], choquardRieszKernel N α (x - y) * f (y - z) =
      choquardRieszKernel N α (x - z - (y - z)) * f (y - z) := fun y ↦ by
    congr 2; abel
  simp_rw [hsub]
  exact integral_sub_right_eq_self (fun y ↦ choquardRieszKernel N α (x - z - y) * f y) z

/-- Asymmetric bilinear Riesz pairing $\int_{\mathbb{R}^N} (I_\alpha * u)(x) v(x)\,dx$. -/
def choquardBilinearPairing {N : ℕ} (α : ℝ) (u v : ℝ^[N] → ℝ) : ℝ :=
  ∫ x : ℝ^[N], choquardRieszConv α u x * v x

/-- Definitional formula for `Papers.arxiv_1706_00706.choquardBilinearPairing`. -/
theorem choquardBilinearPairing_def {N : ℕ} (α : ℝ) (u v : ℝ^[N] → ℝ) :
    choquardBilinearPairing α u v = ∫ x : ℝ^[N], choquardRieszConv α u x * v x := by
  rfl

/-- `choquardBilinearPairing` vanishes when its left argument is zero. -/
@[simp, grind =]
theorem choquardBilinearPairing_zero_left {N : ℕ} (α : ℝ) (v : ℝ^[N] → ℝ) :
    choquardBilinearPairing α (0 : ℝ^[N] → ℝ) v = 0 := by
  simp [choquardBilinearPairing_def]

/-- `choquardBilinearPairing` vanishes when its right argument is zero. -/
@[simp, grind =]
theorem choquardBilinearPairing_zero_right {N : ℕ} (α : ℝ) (u : ℝ^[N] → ℝ) :
    choquardBilinearPairing α u (0 : ℝ^[N] → ℝ) = 0 := by
  simp [choquardBilinearPairing_def]

/-- Almost-everywhere congruence for `choquardBilinearPairing`. -/
theorem choquardBilinearPairing_congr_ae {N : ℕ} (α : ℝ) {u₁ u₂ v₁ v₂ : ℝ^[N] → ℝ}
    (hu : u₁ =ᵐ[volume] u₂) (hv : v₁ =ᵐ[volume] v₂) :
    choquardBilinearPairing α u₁ v₁ = choquardBilinearPairing α u₂ v₂ := by
  rw [choquardBilinearPairing_def, choquardBilinearPairing_def]
  refine integral_congr_ae (hv.mono fun x hx ↦ ?_)
  dsimp only
  rw [choquardRieszConv_congr_ae α hu x, hx]

/-- Fubini representation of `choquardBilinearPairing` as a product integral when the two-point
kernel integrand is `(volume.prod volume)`-integrable. -/
theorem choquardBilinearPairing_eq_integral_prod {N : ℕ} {α : ℝ} {u v : ℝ^[N] → ℝ}
    (hint : Integrable (fun z : ℝ^[N] × ℝ^[N] ↦
      choquardRieszKernel N α (z.1 - z.2) * u z.2 * v z.1) (volume.prod volume)) :
    choquardBilinearPairing α u v =
      ∫ z : ℝ^[N] × ℝ^[N],
        choquardRieszKernel N α (z.1 - z.2) * u z.2 * v z.1 ∂(volume.prod volume) := by
  rw [choquardBilinearPairing_def, integral_prod _ hint]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [choquardRieszConv_def, ← integral_mul_const]

/-- Symmetry `choquardBilinearPairing α u v = choquardBilinearPairing α v u` under product
integrability. -/
theorem choquardBilinearPairing_comm {N : ℕ} {α : ℝ} {u v : ℝ^[N] → ℝ}
    (hint : Integrable (fun z : ℝ^[N] × ℝ^[N] ↦
      choquardRieszKernel N α (z.1 - z.2) * u z.2 * v z.1) (volume.prod volume)) :
    choquardBilinearPairing α u v = choquardBilinearPairing α v u := by
  have hswap : Integrable (fun z : ℝ^[N] × ℝ^[N] ↦
      choquardRieszKernel N α (z.1 - z.2) * v z.2 * u z.1) (volume.prod volume) := by
    refine hint.swap.congr (.of_forall fun z ↦ ?_)
    dsimp only [Function.comp_def, Prod.swap]
    rw [choquardRieszKernel_sub_comm]
    ring
  rw [choquardBilinearPairing_eq_integral_prod hint,
    choquardBilinearPairing_eq_integral_prod hswap, ← integral_prod_swap]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only [Prod.swap]
  rw [choquardRieszKernel_sub_comm]
  ring

/-- **Asymmetric Hardy–Littlewood–Sobolev inequality and Fubini theorem for
`choquardBilinearPairing`.** For $0 < \alpha < N$ and $1 < a, b$ with
$1 / a + 1 / b + (N - \alpha) / N = 2$, there exists $C > 0$ such that for all
$u \in L^a(\mathbb{R}^N)$ and $v \in L^b(\mathbb{R}^N)$, the product integrand is
`(volume.prod volume)`-integrable, the convolution integral converges for a.e. $x \in \mathbb{R}^N$,
`choquardBilinearPairing α u v` equals the product integral, is symmetric in $(u, v)$, and satisfies
$|\text{choquardBilinearPairing } \alpha\, u\, v| \le C \|u\|_{L^a} \|v\|_{L^b}$. -/
theorem exists_choquardBilinearPairing_hls_bound {N : ℕ} {α a b : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (ha : 1 < a) (hb : 1 < b)
    (hsum : 1 / a + 1 / b + ((N : ℝ) - α) / (N : ℝ) = 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u v : ℝ^[N] → ℝ),
      MemLp u (ENNReal.ofReal a) volume → MemLp v (ENNReal.ofReal b) volume →
      Integrable (fun z : ℝ^[N] × ℝ^[N] ↦
        choquardRieszKernel N α (z.1 - z.2) * u z.2 * v z.1) (volume.prod volume) ∧
      (∀ᵐ x : ℝ^[N], Integrable (fun y ↦ choquardRieszKernel N α (x - y) * u y) volume) ∧
      choquardBilinearPairing α u v =
        (∫ z : ℝ^[N] × ℝ^[N],
          choquardRieszKernel N α (z.1 - z.2) * u z.2 * v z.1 ∂(volume.prod volume)) ∧
      choquardBilinearPairing α u v = choquardBilinearPairing α v u ∧
      |choquardBilinearPairing α u v| ≤
        C * (eLpNorm u (ENNReal.ofReal a) volume).toReal *
          (eLpNorm v (ENNReal.ofReal b) volume).toReal := by
  have hfin : (finrank ℝ ℝ^[N] : ℝ) = (N : ℝ) := by rw [finrank_euclideanSpace_fin]
  have hμ₀ : 0 < (N : ℝ) - α := sub_pos.mpr hαN
  have hμN : (N : ℝ) - α < (finrank ℝ ℝ^[N] : ℝ) := by rw [hfin]; linarith
  have hsum' : 1 / b + 1 / a + ((N : ℝ) - α) / (finrank ℝ ℝ^[N] : ℝ) = 2 := by
    rw [hfin]; linarith
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    _root_.MeasureTheory.exists_asymmetric_riesz_const (E := ℝ^[N]) volume hμ₀ hμN hb ha hsum'
  have hc_pos : 0 < rieszNormConst N α := rieszNormConst_pos hα₀ hαN
  have hprod_int : ∀ (u v : ℝ^[N] → ℝ),
      MemLp u (ENNReal.ofReal a) volume → MemLp v (ENNReal.ofReal b) volume →
      Integrable (fun z : ℝ^[N] × ℝ^[N] ↦
        choquardRieszKernel N α (z.1 - z.2) * u z.2 * v z.1) (volume.prod volume) := by
    intro u v hu hv
    refine ((hC₀ v u hv hu).1.const_mul (rieszNormConst N α)).congr (.of_forall fun z ↦ ?_)
    dsimp only
    rw [choquardRieszKernel_def, show -((N : ℝ) - α) = α - (N : ℝ) by ring]
    ring
  refine ⟨rieszNormConst N α * C₀, mul_pos hc_pos hC₀_pos, fun u v hu hv ↦ ?_⟩
  have hint := hprod_int u v hu hv
  have hae_int : ∀ᵐ x : ℝ^[N],
      Integrable (fun y ↦ choquardRieszKernel N α (x - y) * u y) volume := by
    have hall : ∀ k : ℕ, ∀ᵐ x : ℝ^[N],
        Integrable (fun y ↦ choquardRieszKernel N α (x - y) * u y *
          (ball (0 : ℝ^[N]) ((k : ℝ) + 1)).indicator 1 x) volume := by
      intro k
      have hwk : MemLp ((ball (0 : ℝ^[N]) ((k : ℝ) + 1)).indicator (1 : ℝ^[N] → ℝ))
          (ENNReal.ofReal b) volume :=
        memLp_indicator_const _ measurableSet_ball.nullMeasurableSet 1
          (Or.inr measure_ball_lt_top.ne)
      exact (hprod_int u _ hu hwk).prod_right_ae
    filter_upwards [ae_all_iff.mpr hall] with x hx
    let k : ℕ := ⌊‖x‖⌋₊
    have hxk : x ∈ ball (0 : ℝ^[N]) ((k : ℝ) + 1) := by
      rw [mem_ball_zero_iff]
      exact Nat.lt_floor_add_one ‖x‖
    refine (hx k).congr (.of_forall fun y ↦ ?_)
    dsimp only
    rw [indicator_of_mem hxk, Pi.one_apply, mul_one]
  have hfub := choquardBilinearPairing_eq_integral_prod hint
  have hcomm := choquardBilinearPairing_comm hint
  refine ⟨hint, hae_int, hfub, hcomm, ?_⟩
  have heq_int : (∫ z : ℝ^[N] × ℝ^[N],
      choquardRieszKernel N α (z.1 - z.2) * u z.2 * v z.1 ∂(volume.prod volume)) =
      rieszNormConst N α *
        ∫ z : ℝ^[N] × ℝ^[N], v z.1 * u z.2 * ‖z.1 - z.2‖ ^ (-((N : ℝ) - α))
          ∂(volume.prod volume) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [choquardRieszKernel_def, show -((N : ℝ) - α) = α - (N : ℝ) by ring]
    ring
  rw [hfub, heq_int, abs_mul, abs_of_pos hc_pos]
  calc rieszNormConst N α *
        |∫ z : ℝ^[N] × ℝ^[N], v z.1 * u z.2 * ‖z.1 - z.2‖ ^ (-((N : ℝ) - α))
          ∂(volume.prod volume)|
      ≤ rieszNormConst N α *
          (C₀ * (eLpNorm v (ENNReal.ofReal b) volume).toReal *
            (eLpNorm u (ENNReal.ofReal a) volume).toReal) :=
        mul_le_mul_of_nonneg_left (hC₀ v u hv hu).2 hc_pos.le
    _ = rieszNormConst N α * C₀ * (eLpNorm u (ENNReal.ofReal a) volume).toReal *
          (eLpNorm v (ENNReal.ofReal b) volume).toReal := by ring

/-- Nonlocal Choquard functional
$\int_{\mathbb{R}^N} (I_\alpha * |f|^p)(x) |f(x)|^q\,dx$. -/
def choquardNonlocalTerm {N : ℕ} (α p q : ℝ) (f : ℝ^[N] → ℝ) : ℝ :=
  ∫ x : ℝ^[N], choquardRieszConv α (fun y ↦ |f y| ^ p) x * |f x| ^ q

/-- Definitional formula for `Papers.arxiv_1706_00706.choquardNonlocalTerm`. -/
theorem choquardNonlocalTerm_def {N : ℕ} (α p q : ℝ) (f : ℝ^[N] → ℝ) :
    choquardNonlocalTerm α p q f =
      ∫ x : ℝ^[N], choquardRieszConv α (fun y ↦ |f y| ^ p) x * |f x| ^ q := by
  rfl

/-- Representation of `choquardNonlocalTerm` via `choquardBilinearPairing`. -/
theorem choquardNonlocalTerm_eq_bilinearPairing {N : ℕ} (α p q : ℝ) (f : ℝ^[N] → ℝ) :
    choquardNonlocalTerm α p q f =
      choquardBilinearPairing α (fun y ↦ |f y| ^ p) (fun x ↦ |f x| ^ q) := by
  rfl

/-- `choquardNonlocalTerm` vanishes on the zero function for all $(N, \alpha, p, q)$. -/
@[simp, grind =]
theorem choquardNonlocalTerm_zero {N : ℕ} (α p q : ℝ) :
    choquardNonlocalTerm α p q (0 : ℝ^[N] → ℝ) = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [choquardNonlocalTerm_def]
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    dsimp only [Pi.zero_apply]
    have hconv : choquardRieszConv α (fun _ : ℝ^[0] ↦ |(0 : ℝ)| ^ p) x = 0 := by
      rw [choquardRieszConv_def]
      refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
      dsimp only [Pi.zero_apply]
      rw [Subsingleton.elim (x - y) 0, choquardRieszKernel_zero, zero_mul]
    rw [hconv, zero_mul]
  · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have : Nontrivial ℝ^[N] := inferInstance
    rw [choquardNonlocalTerm_def]
    have hconst : ∀ x : ℝ^[N],
        choquardRieszConv α (fun y : ℝ^[N] ↦ |(0 : ℝ^[N] → ℝ) y| ^ p) x =
          choquardRieszConv α (fun _ : ℝ^[N] ↦ (0 : ℝ) ^ p) 0 := by
      intro x
      simpa only [Pi.zero_apply, abs_zero, sub_self] using
        choquardRieszConv_translate α (fun _ : ℝ^[N] ↦ (0 : ℝ) ^ p) x x
    simp_rw [hconst, Pi.zero_apply, abs_zero]
    rw [integral_const, Measure.real, measure_univ_of_isAddLeftInvariant, ENNReal.toReal_top,
      zero_smul]

/-- Invariance of `choquardNonlocalTerm` under replacing $f$ by $|f|$. -/
@[simp, grind =]
theorem choquardNonlocalTerm_abs {N : ℕ} (α p q : ℝ) (f : ℝ^[N] → ℝ) :
    choquardNonlocalTerm α p q |f| = choquardNonlocalTerm α p q f := by
  simp [choquardNonlocalTerm_def]

/-- Invariance of `choquardNonlocalTerm` under pointwise absolute value `fun x ↦ |f x|`. -/
@[simp]
theorem choquardNonlocalTerm_fun_abs {N : ℕ} (α p q : ℝ) (f : ℝ^[N] → ℝ) :
    choquardNonlocalTerm α p q (fun x ↦ |f x|) = choquardNonlocalTerm α p q f := by
  simp [choquardNonlocalTerm_def]

/-- Evenness `choquardNonlocalTerm α p q (-f) = choquardNonlocalTerm α p q f`. -/
@[simp, grind =]
theorem choquardNonlocalTerm_neg {N : ℕ} (α p q : ℝ) (f : ℝ^[N] → ℝ) :
    choquardNonlocalTerm α p q (-f) = choquardNonlocalTerm α p q f := by
  simp [choquardNonlocalTerm_def]

/-- Almost-everywhere congruence for `choquardNonlocalTerm`. -/
theorem choquardNonlocalTerm_congr_ae {N : ℕ} (α p q : ℝ) {f g : ℝ^[N] → ℝ}
    (hfg : f =ᵐ[volume] g) :
    choquardNonlocalTerm α p q f = choquardNonlocalTerm α p q g :=
  choquardBilinearPairing_congr_ae α
    (hfg.mono fun _ hx ↦ by dsimp only; rw [hx])
    (hfg.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Homogeneous scaling of `choquardNonlocalTerm` under pointwise multiplication by
$c \in \mathbb{R}$ for $p > 0$ and $q > 0$. -/
theorem choquardNonlocalTerm_const_mul {N : ℕ} (α : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (c : ℝ) (f : ℝ^[N] → ℝ) :
    choquardNonlocalTerm α p q (fun x ↦ c * f x) =
      |c| ^ (p + q) * choquardNonlocalTerm α p q f := by
  rw [choquardNonlocalTerm_def, choquardNonlocalTerm_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hconv : choquardRieszConv α (fun y ↦ |c * f y| ^ p) x =
      |c| ^ p * choquardRieszConv α (fun y ↦ |f y| ^ p) x := by
    have hpow : (fun y ↦ |c * f y| ^ p) = fun y ↦ |c| ^ p * |f y| ^ p := by
      funext y
      rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (f y))]
    rw [hpow, choquardRieszConv_const_mul]
  rw [hconv, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (f x)),
    Real.rpow_add' (abs_nonneg c) (add_pos hp hq).ne']
  ring

/-- Spatial translation invariance of `choquardNonlocalTerm`. -/
theorem choquardNonlocalTerm_translate {N : ℕ} (α p q : ℝ) (f : ℝ^[N] → ℝ) (z : ℝ^[N]) :
    choquardNonlocalTerm α p q (fun x ↦ f (x - z)) = choquardNonlocalTerm α p q f := by
  rw [choquardNonlocalTerm_def, choquardNonlocalTerm_def]
  have hconv : ∀ x : ℝ^[N],
      choquardRieszConv α (fun y ↦ |f (y - z)| ^ p) x =
        choquardRieszConv α (fun y ↦ |f y| ^ p) (x - z) :=
    fun x ↦ choquardRieszConv_translate α (fun y ↦ |f y| ^ p) z x
  simp_rw [hconv]
  exact integral_sub_right_eq_self
    (fun x ↦ choquardRieszConv α (fun y ↦ |f y| ^ p) x * |f x| ^ q) z

/-- Nonnegativity of `choquardNonlocalTerm` for $0 < \alpha < N$. -/
theorem choquardNonlocalTerm_nonneg {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (p q : ℝ) (f : ℝ^[N] → ℝ) :
    0 ≤ choquardNonlocalTerm α p q f := by
  rw [choquardNonlocalTerm_def]
  refine integral_nonneg fun x ↦ mul_nonneg ?_ (Real.rpow_nonneg (abs_nonneg _) _)
  exact choquardRieszConv_nonneg hα₀ hαN (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) x

/-- Exponent symmetry `choquardNonlocalTerm α p q f = choquardNonlocalTerm α q p f` when the
two-point kernel integrand is `(volume.prod volume)`-integrable. -/
theorem choquardNonlocalTerm_symm {N : ℕ} {α p q : ℝ} {f : ℝ^[N] → ℝ}
    (hint : Integrable (fun z : ℝ^[N] × ℝ^[N] ↦
      choquardRieszKernel N α (z.1 - z.2) * |f z.2| ^ p * |f z.1| ^ q) (volume.prod volume)) :
    choquardNonlocalTerm α p q f = choquardNonlocalTerm α q p f :=
  choquardBilinearPairing_comm hint

private lemma exists_bounded_pos_measure_slice {N : ℕ} {g : ℝ^[N] → ℝ}
    (hg_meas : Measurable g) (hg_ne : ¬ (g =ᵐ[volume] 0)) :
    ∃ (R c : ℝ) (S : Set ℝ^[N]), 0 < R ∧ 0 < c ∧ MeasurableSet S ∧
      S ⊆ ball 0 R ∧ (∀ x ∈ S, c ≤ |g x|) ∧ 0 < volume S ∧ volume S < ∞ := by
  let Sseq : ℕ → Set ℝ^[N] :=
    fun k ↦ ball (0 : ℝ^[N]) ((k : ℝ) + 1) ∩ {x | ((k : ℝ) + 1)⁻¹ ≤ |g x|}
  have hsub : {x : ℝ^[N] | g x ≠ 0} ⊆ ⋃ k : ℕ, Sseq k := by
    intro x hx
    have hpos : 0 < |g x| := abs_pos.mpr hx
    obtain ⟨m, hm⟩ := exists_nat_gt |g x|⁻¹
    let k : ℕ := max ⌊‖x‖⌋₊ m
    refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have h1 : ‖x‖ < (⌊‖x‖⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one ‖x‖
      have h2 : (⌊‖x‖⌋₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left ⌊‖x‖⌋₊ m
      linarith
    · change ((k : ℝ) + 1)⁻¹ ≤ |g x|
      have hmk : (m : ℝ) < (k : ℝ) + 1 := by
        have : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right ⌊‖x‖⌋₊ m
        linarith
      have hinv : |g x|⁻¹ < (k : ℝ) + 1 := hm.trans hmk
      exact (inv_le_comm₀ hpos (by positivity)).mp hinv.le
  have hne_zero : volume {x : ℝ^[N] | g x ≠ 0} ≠ 0 := by
    intro hnull
    exact hg_ne (ae_iff.mpr (by simpa only [Pi.zero_apply, not_not] using hnull))
  have hex : ∃ k : ℕ, volume (Sseq k) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne_zero (measure_mono_null hsub (measure_iUnion_null_iff.mpr hall))
  obtain ⟨k, hk⟩ := hex
  have hg_abs_meas : Measurable fun x ↦ |g x| := continuous_abs.measurable.comp hg_meas
  refine ⟨(k : ℝ) + 1, ((k : ℝ) + 1)⁻¹, Sseq k, by positivity, by positivity,
    measurableSet_ball.inter (measurableSet_Ici.preimage hg_abs_meas),
    inter_subset_left, fun x hx ↦ hx.2, pos_iff_ne_zero.mpr hk,
    (measure_mono inter_subset_left).trans_lt measure_ball_lt_top⟩

/-- **Strict positivity of `choquardNonlocalTerm` for nonzero profiles.**
When the two-point kernel integrand is `(volume.prod volume)`-integrable, $0 < \alpha < N$,
$p > 0$, $q > 0$, $f$ is `AEStronglyMeasurable`, and $\neg (f =_{\mathrm{a.e.}} 0)$, one has
`0 < choquardNonlocalTerm α p q f`. -/
theorem choquardNonlocalTerm_pos_of_not_ae_zero {N : ℕ} {α p q : ℝ} {f : ℝ^[N] → ℝ}
    (hint : Integrable (fun z : ℝ^[N] × ℝ^[N] ↦
      choquardRieszKernel N α (z.1 - z.2) * |f z.2| ^ p * |f z.1| ^ q) (volume.prod volume))
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp : 0 < p) (hq : 0 < q)
    (hf_meas : AEStronglyMeasurable f volume) (hf_ne : ¬ (f =ᵐ[volume] 0)) :
    0 < choquardNonlocalTerm α p q f := by
  have hNpos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := hα₀.trans hαN
    exact_mod_cast this
  have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  have : Nontrivial ℝ^[N] := inferInstance
  let g : ℝ^[N] → ℝ := hf_meas.aemeasurable.mk f
  have hfg : f =ᵐ[volume] g := hf_meas.aemeasurable.ae_eq_mk
  have hg_ne : ¬ (g =ᵐ[volume] 0) := fun hg0 ↦ hf_ne (hfg.trans hg0)
  have hprod_eq : (fun z : ℝ^[N] × ℝ^[N] ↦
      choquardRieszKernel N α (z.1 - z.2) * |f z.2| ^ p * |f z.1| ^ q) =ᵐ[volume.prod volume]
      (fun z : ℝ^[N] × ℝ^[N] ↦
        choquardRieszKernel N α (z.1 - z.2) * |g z.2| ^ p * |g z.1| ^ q) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hfg,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hfg] with z hz1 hz2
    dsimp only [Function.comp_def] at hz1 hz2 ⊢
    rw [hz1, hz2]
  have hint_g := hint.congr hprod_eq
  rw [choquardNonlocalTerm_congr_ae α p q hfg, choquardNonlocalTerm_eq_bilinearPairing,
    choquardBilinearPairing_eq_integral_prod hint_g]
  obtain ⟨R, c, S, hR, hc, hS_meas, hS_ball, hS_lb, hS_pos, hS_fin⟩ :=
    exists_bounded_pos_measure_slice hf_meas.aemeasurable.measurable_mk hg_ne
  let T : Set (ℝ^[N] × ℝ^[N]) := (S ×ˢ S) \ {z : ℝ^[N] × ℝ^[N] | z.1 = z.2}
  have hdiag_meas : MeasurableSet {z : ℝ^[N] × ℝ^[N] | z.1 = z.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hdiag_null : (volume.prod volume) {z : ℝ^[N] × ℝ^[N] | z.1 = z.2} = 0 := by
    simpa only [ae_iff, not_not] using
      (_root_.MeasureTheory.ae_fst_ne_snd_prod (E := ℝ^[N]) volume)
  have hT_meas : MeasurableSet T := (hS_meas.prod hS_meas).diff hdiag_meas
  have hSS_meas : (volume.prod volume) (S ×ˢ S) = volume S * volume S := Measure.prod_prod S S
  have hT_vol : (volume.prod volume) T = volume S * volume S :=
    (measure_sdiff_null hdiag_null).trans hSS_meas
  have hT_pos : 0 < (volume.prod volume) T := by
    rw [hT_vol]
    exact ENNReal.mul_pos hS_pos.ne' hS_pos.ne'
  have hT_fin : (volume.prod volume) T < ∞ := by
    rw [hT_vol]
    exact ENNReal.mul_lt_top hS_fin hS_fin
  let δ : ℝ := rieszNormConst N α * (2 * R) ^ (α - (N : ℝ)) * c ^ p * c ^ q
  have hδ_pos : 0 < δ := by
    have hk : 0 < rieszNormConst N α := rieszNormConst_pos hα₀ hαN
    have h2R : 0 < (2 * R) ^ (α - (N : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    have hcp : 0 < c ^ p := Real.rpow_pos_of_pos hc _
    have hcq : 0 < c ^ q := Real.rpow_pos_of_pos hc _
    positivity
  have hF_nn : ∀ z : ℝ^[N] × ℝ^[N],
      0 ≤ choquardRieszKernel N α (z.1 - z.2) * |g z.2| ^ p * |g z.1| ^ q :=
    fun z ↦ mul_nonneg (mul_nonneg (choquardRieszKernel_nonneg hα₀ hαN _)
      (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _)
  have hF_lb : ∀ z ∈ T,
      δ ≤ choquardRieszKernel N α (z.1 - z.2) * |g z.2| ^ p * |g z.1| ^ q := by
    intro z ⟨⟨hz1, hz2⟩, hne⟩
    have hdist_pos : 0 < ‖z.1 - z.2‖ := norm_sub_pos_iff.mpr hne
    have hdist_le : ‖z.1 - z.2‖ ≤ 2 * R := by
      have h1 : ‖z.1‖ < R := mem_ball_zero_iff.mp (hS_ball hz1)
      have h2 : ‖z.2‖ < R := mem_ball_zero_iff.mp (hS_ball hz2)
      linarith [norm_sub_le z.1 z.2]
    have hrpow : (2 * R) ^ (α - (N : ℝ)) ≤ ‖z.1 - z.2‖ ^ (α - (N : ℝ)) := by
      have hpos_exp : 0 ≤ (N : ℝ) - α := (sub_pos.mpr hαN).le
      have hle_pos : ‖z.1 - z.2‖ ^ ((N : ℝ) - α) ≤ (2 * R) ^ ((N : ℝ) - α) :=
        Real.rpow_le_rpow hdist_pos.le hdist_le hpos_exp
      rw [show α - (N : ℝ) = -((N : ℝ) - α) by ring,
        Real.rpow_neg hdist_pos.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hdist_pos _) hle_pos
    have hk_le : rieszNormConst N α * (2 * R) ^ (α - (N : ℝ)) ≤
        choquardRieszKernel N α (z.1 - z.2) := by
      rw [choquardRieszKernel_def]
      exact mul_le_mul_of_nonneg_left hrpow (rieszNormConst_nonneg hα₀ hαN)
    have hp_le : c ^ p ≤ |g z.2| ^ p := Real.rpow_le_rpow hc.le (hS_lb z.2 hz2) hp.le
    have hq_le : c ^ q ≤ |g z.1| ^ q := Real.rpow_le_rpow hc.le (hS_lb z.1 hz1) hq.le
    exact mul_le_mul (mul_le_mul hk_le hp_le (by positivity)
      (choquardRieszKernel_nonneg hα₀ hαN _)) hq_le (by positivity)
      (mul_nonneg (choquardRieszKernel_nonneg hα₀ hαN _) (Real.rpow_nonneg (abs_nonneg _) _))
  calc 0 < ((volume.prod volume).real T) * δ :=
        mul_pos (ENNReal.toReal_pos hT_pos.ne' hT_fin.ne) hδ_pos
    _ = ∫ _ in T, δ ∂(volume.prod volume) := by simp [smul_eq_mul]
    _ ≤ ∫ z in T, choquardRieszKernel N α (z.1 - z.2) * |g z.2| ^ p * |g z.1| ^ q
          ∂(volume.prod volume) :=
        setIntegral_mono_on (integrableOn_const hT_fin.ne) hint_g.integrableOn hT_meas hF_lb
    _ ≤ ∫ z : ℝ^[N] × ℝ^[N], choquardRieszKernel N α (z.1 - z.2) * |g z.2| ^ p * |g z.1| ^ q
          ∂(volume.prod volume) :=
        setIntegral_le_integral hint_g (.of_forall hF_nn)

end RieszAndNonlocal

/-! ### 2. Sharp Fourier–Motzkin $H^1(\mathbb{R}^N)$ HLS–Sobolev regime -/

section AdmissibleExponents

/-- Sharp $H^1(\mathbb{R}^N)$ Hardy–Littlewood–Sobolev admissibility predicate for the two-exponent
Choquard equation: $N \ge 3$, $0 < \alpha < N$,
$2 (N + \alpha) / N < p + q < 2 (N + \alpha) / (N - 2)$,
$2 \alpha / N < p < 2 N / (N - 2)$, and $2 \alpha / N < q < 2 N / (N - 2)$. -/
def IsAdmissibleChoquardExponents (N : ℕ) (α p q : ℝ) : Prop :=
  3 ≤ N ∧ 0 < α ∧ α < (N : ℝ) ∧
    2 * ((N : ℝ) + α) / (N : ℝ) < p + q ∧
    p + q < 2 * ((N : ℝ) + α) / ((N : ℝ) - 2) ∧
    2 * α / (N : ℝ) < p ∧ p < 2 * (N : ℝ) / ((N : ℝ) - 2) ∧
    2 * α / (N : ℝ) < q ∧ q < 2 * (N : ℝ) / ((N : ℝ) - 2)

/-- Definitional equality for `Papers.arxiv_1706_00706.IsAdmissibleChoquardExponents`. -/
theorem isAdmissibleChoquardExponents_def (N : ℕ) (α p q : ℝ) :
    IsAdmissibleChoquardExponents N α p q =
      (3 ≤ N ∧ 0 < α ∧ α < (N : ℝ) ∧
        2 * ((N : ℝ) + α) / (N : ℝ) < p + q ∧
        p + q < 2 * ((N : ℝ) + α) / ((N : ℝ) - 2) ∧
        2 * α / (N : ℝ) < p ∧ p < 2 * (N : ℝ) / ((N : ℝ) - 2) ∧
        2 * α / (N : ℝ) < q ∧ q < 2 * (N : ℝ) / ((N : ℝ) - 2)) := by
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_1706_00706.IsAdmissibleChoquardExponents`. -/
@[simp, grind =]
theorem isAdmissibleChoquardExponents_iff {N : ℕ} {α p q : ℝ} :
    IsAdmissibleChoquardExponents N α p q ↔
      3 ≤ N ∧ 0 < α ∧ α < (N : ℝ) ∧
        2 * ((N : ℝ) + α) / (N : ℝ) < p + q ∧
        p + q < 2 * ((N : ℝ) + α) / ((N : ℝ) - 2) ∧
        2 * α / (N : ℝ) < p ∧ p < 2 * (N : ℝ) / ((N : ℝ) - 2) ∧
        2 * α / (N : ℝ) < q ∧ q < 2 * (N : ℝ) / ((N : ℝ) - 2) := by
  rfl

/-- Symmetry of `IsAdmissibleChoquardExponents` under swapping $p$ and $q$. -/
theorem IsAdmissibleChoquardExponents.symm {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) :
    IsAdmissibleChoquardExponents N α q p := by
  rcases isAdmissibleChoquardExponents_iff.mp h with
    ⟨hN, hα₀, hαN, hsum1, hsum2, hp1, hp2, hq1, hq2⟩
  exact isAdmissibleChoquardExponents_iff.mpr
    ⟨hN, hα₀, hαN, by linarith, by linarith, hq1, hq2, hp1, hp2⟩

/-- Equivalence of `IsAdmissibleChoquardExponents` under swapping $(p, q)$. -/
theorem isAdmissibleChoquardExponents_comm {N : ℕ} {α p q : ℝ} :
    IsAdmissibleChoquardExponents N α p q ↔ IsAdmissibleChoquardExponents N α q p :=
  ⟨IsAdmissibleChoquardExponents.symm, IsAdmissibleChoquardExponents.symm⟩

/-- An admissible Choquard tuple has $N \ge 3$. -/
theorem IsAdmissibleChoquardExponents.three_le_dim {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) : 3 ≤ N :=
  (isAdmissibleChoquardExponents_iff.mp h).1

/-- An admissible Choquard tuple has $N \ge 1$. -/
theorem IsAdmissibleChoquardExponents.one_le_dim {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) : 1 ≤ N := by
  have := h.three_le_dim; omega

/-- An admissible Choquard tuple has $(N : \mathbb{R}) > 0$. -/
theorem IsAdmissibleChoquardExponents.dim_pos {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) : 0 < (N : ℝ) :=
  Nat.cast_pos.mpr h.one_le_dim

/-- An admissible Choquard tuple has $(N : \mathbb{R}) - 2 > 0$. -/
theorem IsAdmissibleChoquardExponents.sub_two_pos {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) : 0 < (N : ℝ) - 2 := by
  have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h.three_le_dim
  linarith

/-- An admissible Choquard tuple has $\alpha > 0$. -/
theorem IsAdmissibleChoquardExponents.alpha_pos {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) : 0 < α :=
  (isAdmissibleChoquardExponents_iff.mp h).2.1

/-- An admissible Choquard tuple has $\alpha < N$. -/
theorem IsAdmissibleChoquardExponents.alpha_lt_dim {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) : α < (N : ℝ) :=
  (isAdmissibleChoquardExponents_iff.mp h).2.2.1

/-- An admissible Choquard tuple has $p > 0$. -/
theorem IsAdmissibleChoquardExponents.p_pos {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) : 0 < p := by
  have hα := h.alpha_pos
  have hN := h.dim_pos
  have hp1 := (isAdmissibleChoquardExponents_iff.mp h).2.2.2.2.2.1
  exact (div_pos (by positivity) hN).trans hp1

/-- An admissible Choquard tuple has $q > 0$. -/
theorem IsAdmissibleChoquardExponents.q_pos {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) : 0 < q :=
  h.symm.p_pos

/-- An admissible Choquard tuple satisfies $2 < p + q$. -/
theorem IsAdmissibleChoquardExponents.two_lt_add {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) : 2 < p + q := by
  have hα := h.alpha_pos
  have hN := h.dim_pos
  have hsum1 := (isAdmissibleChoquardExponents_iff.mp h).2.2.2.1
  have hgt : 2 < 2 * ((N : ℝ) + α) / (N : ℝ) := by
    rw [lt_div_iff₀ hN]
    linarith
  exact hgt.trans hsum1

/-- Concrete intended-domain witness: $(N, \alpha, p, q) = (3, 2, 2, 3)$ is an admissible
Choquard exponent tuple. -/
theorem isAdmissibleChoquardExponents_three_two_two_three :
    IsAdmissibleChoquardExponents 3 2 2 3 := by
  rw [isAdmissibleChoquardExponents_iff]
  norm_num

/-- **Fourier–Motzkin existence of HLS–Sobolev exponents.**
Given `IsAdmissibleChoquardExponents N α p q`, there exist $a > 1$ and $b > 1$ satisfying the
Hardy–Littlewood–Sobolev relation $1 / a + 1 / b + (N - \alpha) / N = 2$ together with the strict
subcritical Sobolev bounds $2 < p a < 2 N / (N - 2)$ and $2 < q b < 2 N / (N - 2)$. -/
theorem exists_hls_sobolev_exponents {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) :
    ∃ a b : ℝ, 1 < a ∧ 1 < b ∧
      1 / a + 1 / b + ((N : ℝ) - α) / (N : ℝ) = 2 ∧
      2 < p * a ∧ p * a < 2 * (N : ℝ) / ((N : ℝ) - 2) ∧
      2 < q * b ∧ q * b < 2 * (N : ℝ) / ((N : ℝ) - 2) := by
  rcases isAdmissibleChoquardExponents_iff.mp h with
    ⟨_, hα₀, hαN, hsum1, hsum2, hp1, hp2, hq1, hq2⟩
  have hn : 0 < (N : ℝ) := h.dim_pos
  have hn2 : 0 < (N : ℝ) - 2 := h.sub_two_pos
  have hp0 : 0 < p := h.p_pos
  have hq0 : 0 < q := h.q_pos
  have h2n : 0 < 2 * (N : ℝ) := by positivity
  let L : ℝ := max (α / (N : ℝ))
    (max ((((N : ℝ) - 2) / (2 * (N : ℝ))) * p) (((N : ℝ) + α) / (N : ℝ) - q / 2))
  let U : ℝ := min 1
    (min (p / 2) (((N : ℝ) + α) / (N : ℝ) - (((N : ℝ) - 2) / (2 * (N : ℝ))) * q))
  have hp_mul : ((N : ℝ) - 2) * p < 2 * (N : ℝ) := by
    have := (lt_div_iff₀ hn2).mp hp2; linarith
  have hq_mul : ((N : ℝ) - 2) * q < 2 * (N : ℝ) := by
    have := (lt_div_iff₀ hn2).mp hq2; linarith
  have hsum_mul1 : 2 * ((N : ℝ) + α) < (p + q) * (N : ℝ) := (div_lt_iff₀ hn).mp hsum1
  have hsum_mul2 : (p + q) * ((N : ℝ) - 2) < 2 * ((N : ℝ) + α) := (lt_div_iff₀ hn2).mp hsum2
  have hp_low : 2 * α < p * (N : ℝ) := (div_lt_iff₀ hn).mp hp1
  have hq_low : 2 * α < q * (N : ℝ) := (div_lt_iff₀ hn).mp hq1
  have hLU : L < U := by
    refine max_lt ?_ (max_lt ?_ ?_)
    · refine lt_min ((div_lt_one hn).mpr hαN) (lt_min ?_ ?_)
      · rw [div_lt_div_iff₀ hn zero_lt_two]; linarith
      · have : (((N : ℝ) - 2) / (2 * (N : ℝ))) * q < 1 := by
          rw [div_mul_eq_mul_div, div_lt_one h2n]; exact hq_mul
        have hdiff : ((N : ℝ) + α) / (N : ℝ) - α / (N : ℝ) = 1 := by field_simp [hn.ne']; ring
        linarith
    · refine lt_min ?_ (lt_min ?_ ?_)
      · rw [div_mul_eq_mul_div, div_lt_one h2n]; exact hp_mul
      · rw [div_mul_eq_mul_div, div_lt_div_iff₀ h2n zero_lt_two]; nlinarith
      · have : (((N : ℝ) - 2) / (2 * (N : ℝ))) * (p + q) < ((N : ℝ) + α) / (N : ℝ) := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ h2n hn]; nlinarith
        linarith
    · refine lt_min ?_ (lt_min ?_ ?_)
      · have hdiff : ((N : ℝ) + α) / (N : ℝ) - 1 = α / (N : ℝ) := by field_simp [hn.ne']; ring
        have hlt : α / (N : ℝ) < q / 2 := by rw [div_lt_div_iff₀ hn zero_lt_two]; linarith
        linarith
      · have : ((N : ℝ) + α) / (N : ℝ) < (p + q) / 2 := by
          rw [div_lt_div_iff₀ hn zero_lt_two]; linarith
        linarith
      · have : (((N : ℝ) - 2) / (2 * (N : ℝ))) * q < q / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ h2n zero_lt_two]; nlinarith
        linarith
  let x : ℝ := (L + U) / 2
  let y : ℝ := ((N : ℝ) + α) / (N : ℝ) - x
  have hLx : L < x := by dsimp only [x]; linarith
  have hxU : x < U := by dsimp only [x]; linarith
  have hx_gt_α : α / (N : ℝ) < x := (le_max_left _ _).trans_lt hLx
  have hx_gt_p : (((N : ℝ) - 2) / (2 * (N : ℝ))) * p < x :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hLx
  have hx_gt_q : ((N : ℝ) + α) / (N : ℝ) - q / 2 < x :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hLx
  have hx_lt_1 : x < 1 := hxU.trans_le (min_le_left _ _)
  have hx_lt_p : x < p / 2 := hxU.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hx_lt_q : x < ((N : ℝ) + α) / (N : ℝ) - (((N : ℝ) - 2) / (2 * (N : ℝ))) * q :=
    hxU.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hx0 : 0 < x := (div_pos hα₀ hn).trans hx_gt_α
  have hy_gt_q : (((N : ℝ) - 2) / (2 * (N : ℝ))) * q < y := by dsimp only [y]; linarith
  have hy0 : 0 < y := (by positivity : 0 < (((N : ℝ) - 2) / (2 * (N : ℝ))) * q).trans hy_gt_q
  have hy_lt_1 : y < 1 := by
    have hdiff : ((N : ℝ) + α) / (N : ℝ) - α / (N : ℝ) = 1 := by field_simp [hn.ne']; ring
    dsimp only [y]; linarith
  have hy_lt_q : y < q / 2 := by dsimp only [y]; linarith
  refine ⟨1 / x, 1 / y, one_lt_one_div hx0 hx_lt_1, one_lt_one_div hy0 hy_lt_1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [one_div_one_div, one_div_one_div]
    dsimp only [y]
    field_simp [hn.ne']
    ring
  · rw [mul_one_div, lt_div_iff₀ hx0]
    linarith
  · rw [mul_one_div, div_lt_div_iff₀ hx0 hn2]
    have hx_mul : ((N : ℝ) - 2) * p < 2 * (N : ℝ) * x := by
      have h1 := (mul_lt_mul_of_pos_left hx_gt_p h2n)
      have h2 : 2 * (N : ℝ) * ((((N : ℝ) - 2) / (2 * (N : ℝ))) * p) = ((N : ℝ) - 2) * p := by
        field_simp [h2n.ne']
      linarith
    linarith
  · rw [mul_one_div, lt_div_iff₀ hy0]
    linarith
  · rw [mul_one_div, div_lt_div_iff₀ hy0 hn2]
    have hy_mul : ((N : ℝ) - 2) * q < 2 * (N : ℝ) * y := by
      have h1 := (mul_lt_mul_of_pos_left hy_gt_q h2n)
      have h2 : 2 * (N : ℝ) * ((((N : ℝ) - 2) / (2 * (N : ℝ))) * q) = ((N : ℝ) - 2) * q := by
        field_simp [h2n.ne']
      linarith
    linarith

private lemma eLpNorm_abs_rpow_eq {N : ℕ} {p a : ℝ} (hp : 0 < p) (ha : 0 < a)
    {f : ℝ^[N] → ℝ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x ↦ |f x| ^ p) (ENNReal.ofReal a) volume =
      eLpNorm f (ENNReal.ofReal (p * a)) volume ^ p := by
  have ha_ne0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hpa_pos : 0 < p * a := mul_pos hp ha
  have hpa_ne0 : ENNReal.ofReal (p * a) ≠ 0 := (ENNReal.ofReal_pos.mpr hpa_pos).ne'
  have hg_meas : AEStronglyMeasurable (fun x ↦ |f x| ^ p) volume :=
    (hf.norm.aemeasurable.pow_const p).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal ha_ne0 ENNReal.ofReal_ne_top hg_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hpa_ne0 ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hpa_pos.le, ← ENNReal.rpow_mul,
    show 1 / (p * a) * p = 1 / a by field_simp [hp.ne', ha.ne']]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_rpow_of_nonneg (abs_nonneg _) hp.le, ← Real.norm_eq_abs, eNorm_norm,
    ← ENNReal.rpow_mul]

private lemma memLp_and_toReal_abs_rpow_le {N : ℕ} {p a : ℝ} (hp : 0 < p) (ha : 0 < a)
    {K : ℝ≥0} {M : ℝ} (hM : 0 ≤ M) {f : ℝ^[N] → ℝ} (hf : AEStronglyMeasurable f volume)
    (hle : eLpNorm f (ENNReal.ofReal (p * a)) volume ≤ K * ENNReal.ofReal M) :
    MemLp (fun x ↦ |f x| ^ p) (ENNReal.ofReal a) volume ∧
      (eLpNorm (fun x ↦ |f x| ^ p) (ENNReal.ofReal a) volume).toReal ≤
        (K : ℝ) ^ p * M ^ p := by
  have heq := eLpNorm_abs_rpow_eq hp ha hf
  have hbound : eLpNorm (fun x ↦ |f x| ^ p) (ENNReal.ofReal a) volume ≤
      (K * ENNReal.ofReal M) ^ p :=
    heq.trans_le (ENNReal.rpow_le_rpow hle hp.le)
  have hrhs_fin : (K * ENNReal.ofReal M) ^ p < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg hp.le
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
  refine ⟨memLp_iff.mpr (hbound.trans_lt hrhs_fin), ?_⟩
  calc (eLpNorm (fun x ↦ |f x| ^ p) (ENNReal.ofReal a) volume).toReal
      ≤ ((K * ENNReal.ofReal M) ^ p).toReal := ENNReal.toReal_mono hrhs_fin.ne hbound
    _ = ((K : ℝ≥0∞) * ENNReal.ofReal M).toReal ^ p := (ENNReal.toReal_rpow _ _).symm
    _ = ((K : ℝ) * M) ^ p := by
        rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal hM]
    _ = (K : ℝ) ^ p * M ^ p := Real.mul_rpow K.coe_nonneg hM

/-- **Global $H^1(\mathbb{R}^N)$ HLS–Sobolev bound and strict positivity for
`choquardNonlocalTerm`.** Under `IsAdmissibleChoquardExponents N α p q`, there exists $C > 0$ such
that for every $u \in H^1(\mathbb{R}^N)$, the two-point Choquard integrand is
`(volume.prod volume)`-integrable,
`choquardNonlocalTerm α p q (W1p.value u) ≤ C * ‖u‖ ^ (p + q)`, and
`0 < choquardNonlocalTerm α p q (W1p.value u) ↔ u ≠ 0`. -/
theorem exists_choquardNonlocalTerm_h1_bound {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume ⊤Ω[N] 2,
      Integrable (fun z : ℝ^[N] × ℝ^[N] ↦
        choquardRieszKernel N α (z.1 - z.2) *
          |W1p.value u z.2| ^ p * |W1p.value u z.1| ^ q) (volume.prod volume) ∧
      choquardNonlocalTerm α p q (W1p.value u) ≤ C * ‖u‖ ^ (p + q) ∧
      (0 < choquardNonlocalTerm α p q (W1p.value u) ↔ u ≠ 0) := by
  obtain ⟨a, b, ha, hb, hsum, hpa1, hpa2, hqb1, hqb2⟩ := exists_hls_sobolev_exponents h
  have hsub_pa : IsEnergySubcritical N (p * a) :=
    isEnergySubcritical_iff.mpr ⟨h.one_le_dim, hpa1, fun _ ↦ by
      rwa [sobolevCriticalExp_def]⟩
  have hsub_qb : IsEnergySubcritical N (q * b) :=
    isEnergySubcritical_iff.mpr ⟨h.one_le_dim, hqb1, fun _ ↦ by
      rwa [sobolevCriticalExp_def]⟩
  obtain ⟨K₁, hK₁⟩ :=
    exists_global_subcritical_eLpNorm_le h.one_le_dim hpa1.le hsub_pa.subcritical_gain
  obtain ⟨K₂, hK₂⟩ :=
    exists_global_subcritical_eLpNorm_le h.one_le_dim hqb1.le hsub_qb.subcritical_gain
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_choquardBilinearPairing_hls_bound h.alpha_pos h.alpha_lt_dim ha hb hsum
  let C : ℝ := C₀ * (K₁ : ℝ) ^ p * (K₂ : ℝ) ^ q + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ C₀ * (K₁ : ℝ) ^ p * (K₂ : ℝ) ^ q :=
      mul_nonneg (mul_nonneg hC₀_pos.le (Real.rpow_nonneg K₁.coe_nonneg _))
        (Real.rpow_nonneg K₂.coe_nonneg _)
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  let u₀ : W1p0 volume ⊤Ω[N] 2 := ⟨u, W1p.mem_w1p0Submodule_top (by norm_num) u⟩
  have hnorm_u₀ : ‖u₀‖ = ‖u‖ := Submodule.norm_coe u₀
  have hf_meas : AEStronglyMeasurable (W1p.value u : ℝ^[N] → ℝ) volume :=
    (W1p.memLp_value u).aestronglyMeasurable
  have h1 : eLpNorm (W1p.value u) (ENNReal.ofReal (p * a)) volume ≤ K₁ * ENNReal.ofReal ‖u‖ := by
    simpa only [hnorm_u₀] using hK₁ u₀
  have h2 : eLpNorm (W1p.value u) (ENNReal.ofReal (q * b)) volume ≤ K₂ * ENNReal.ofReal ‖u‖ := by
    simpa only [hnorm_u₀] using hK₂ u₀
  obtain ⟨hmem_p, hle_p⟩ :=
    memLp_and_toReal_abs_rpow_le h.p_pos (zero_lt_one.trans ha) (norm_nonneg u) hf_meas h1
  obtain ⟨hmem_q, hle_q⟩ :=
    memLp_and_toReal_abs_rpow_le h.q_pos (zero_lt_one.trans hb) (norm_nonneg u) hf_meas h2
  obtain ⟨hint, _, _, _, hbound⟩ := hC₀ _ _ hmem_p hmem_q
  refine ⟨hint, ?_, ?_⟩
  · have hle_abs : choquardNonlocalTerm α p q (W1p.value u) ≤
        |choquardBilinearPairing α (fun y ↦ |W1p.value u y| ^ p) (fun x ↦ |W1p.value u x| ^ q)| :=
      le_abs_self _
    have hprod_le : C₀ * (eLpNorm (fun y ↦ |W1p.value u y| ^ p) (ENNReal.ofReal a) volume).toReal *
          (eLpNorm (fun x ↦ |W1p.value u x| ^ q) (ENNReal.ofReal b) volume).toReal ≤
        C₀ * ((K₁ : ℝ) ^ p * ‖u‖ ^ p) * ((K₂ : ℝ) ^ q * ‖u‖ ^ q) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hle_p hC₀_pos.le) hle_q ENNReal.toReal_nonneg
        (mul_nonneg hC₀_pos.le (mul_nonneg (Real.rpow_nonneg K₁.coe_nonneg _)
          (Real.rpow_nonneg (norm_nonneg u) _)))
    have hrpow_add : ‖u‖ ^ p * ‖u‖ ^ q = ‖u‖ ^ (p + q) :=
      (Real.rpow_add' (norm_nonneg u) (add_pos h.p_pos h.q_pos).ne').symm
    have hstep : choquardNonlocalTerm α p q (W1p.value u) ≤
        C₀ * (K₁ : ℝ) ^ p * (K₂ : ℝ) ^ q * ‖u‖ ^ (p + q) :=
      (hle_abs.trans (hbound.trans hprod_le)).trans_eq (by rw [← hrpow_add]; ring)
    have hnn : 0 ≤ ‖u‖ ^ (p + q) := Real.rpow_nonneg (norm_nonneg u) _
    dsimp only [C]
    linarith
  · refine ⟨fun hpos hu0 ↦ ?_, fun hne ↦ ?_⟩
    · subst hu0
      have hzero_ae : (W1p.value (0 : W1p volume ⊤Ω[N] 2) : ℝ^[N] → ℝ) =ᵐ[volume] 0 := by
        rw [W1p.value_zero]
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
      rw [choquardNonlocalTerm_congr_ae α p q hzero_ae, choquardNonlocalTerm_zero] at hpos
      exact lt_irrefl 0 hpos
    · refine choquardNonlocalTerm_pos_of_not_ae_zero hint h.alpha_pos h.alpha_lt_dim
        h.p_pos h.q_pos hf_meas (fun hae ↦ hne ?_)
      refine W1p.ext_value ?_
      rw [W1p.value_zero]
      apply Lp.ext
      have h0 : (0 : Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))) =ᵐ[volume] (0 : ℝ^[N] → ℝ) := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
      simpa only [Opens.coe_top, Measure.restrict_univ] using hae.trans h0.symm

end AdmissibleExponents

/-! ### 3. Variational functionals, minimization value $M_p$, weak solutions, and ground states -/

section VariationalAndSolutions

/-- Squared whole-space $H^1(\mathbb{R}^N)$ norm
$\int_{\mathbb{R}^N} \|\nabla u(x)\|^2\,dx + \int_{\mathbb{R}^N} |u(x)|^2\,dx$. -/
def choquardH1NormSq {N : ℕ} (u : W1p volume ⊤Ω[N] 2) : ℝ :=
  (∫ x : ℝ^[N], ‖W1p.gradient u x‖ ^ 2) + (∫ x : ℝ^[N], |W1p.value u x| ^ 2)

/-- Definitional formula for `Papers.arxiv_1706_00706.choquardH1NormSq`. -/
theorem choquardH1NormSq_def {N : ℕ} (u : W1p volume ⊤Ω[N] 2) :
    choquardH1NormSq u =
      (∫ x : ℝ^[N], ‖W1p.gradient u x‖ ^ 2) + (∫ x : ℝ^[N], |W1p.value u x| ^ 2) := by
  rfl

/-- Identity between `choquardH1NormSq u` and the squared Sobolev graph norm `‖u‖ ^ 2` on
$H^1(\mathbb{R}^N)$. -/
@[simp, grind =]
theorem choquardH1NormSq_eq_norm_sq {N : ℕ} (u : W1p volume ⊤Ω[N] 2) :
    choquardH1NormSq u = ‖u‖ ^ 2 := by
  let u₀ : W1p0 volume ⊤Ω[N] 2 := ⟨u, W1p.mem_w1p0Submodule_top (by norm_num) u⟩
  have hu₀_coe : (u₀ : W1p volume ⊤Ω[N] 2) = u := rfl
  have hnorm : ‖u‖ ^ 2 = ‖W1p.value u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2 := by
    rw [← hu₀_coe, Submodule.norm_coe u₀, W1p0.norm_sq_eq u₀]
  have hgrad : (∫ x : ℝ^[N], ‖W1p.gradient u x‖ ^ 2) = ‖W1p.gradient u‖ ^ 2 := by
    simpa only [Opens.coe_top, setIntegral_univ] using
      W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u
  have hval : (∫ x : ℝ^[N], |W1p.value u x| ^ 2) = ‖W1p.value u‖ ^ 2 := by
    have hsq : (∫ x : ℝ^[N], |W1p.value u x| ^ 2) = ∫ x : ℝ^[N], (W1p.value u x) ^ 2 :=
      integral_congr_ae (.of_forall fun _ ↦ sq_abs _)
    rw [hsq]
    simpa only [Opens.coe_top, setIntegral_univ] using W1p.integral_value_sq_eq_norm_value_sq u
  rw [choquardH1NormSq_def, hgrad, hval, hnorm, add_comm]

/-- Nonnegativity of `choquardH1NormSq`. -/
theorem choquardH1NormSq_nonneg {N : ℕ} (u : W1p volume ⊤Ω[N] 2) :
    0 ≤ choquardH1NormSq u := by
  rw [choquardH1NormSq_eq_norm_sq]
  exact sq_nonneg ‖u‖

/-- `choquardH1NormSq u` vanishes if and only if $u = 0$. -/
theorem choquardH1NormSq_eq_zero_iff {N : ℕ} {u : W1p volume ⊤Ω[N] 2} :
    choquardH1NormSq u = 0 ↔ u = 0 := by
  rw [choquardH1NormSq_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero]

/-- Variational energy functional
$E(u) = \frac{1}{2} \|u\|_{H^1}^2 - \int_{\mathbb{R}^N} (I_\alpha * |u|^p)(x) |u(x)|^q\,dx$ on
$H^1(\mathbb{R}^N)$. -/
def choquardEnergy {N : ℕ} (α p q : ℝ) (u : W1p volume ⊤Ω[N] 2) : ℝ :=
  (1 / 2 : ℝ) * choquardH1NormSq u - choquardNonlocalTerm α p q (W1p.value u)

/-- Definitional formula for `Papers.arxiv_1706_00706.choquardEnergy`. -/
theorem choquardEnergy_def {N : ℕ} (α p q : ℝ) (u : W1p volume ⊤Ω[N] 2) :
    choquardEnergy α p q u =
      (1 / 2 : ℝ) * choquardH1NormSq u - choquardNonlocalTerm α p q (W1p.value u) := by
  rfl

/-- `choquardEnergy` vanishes at $0 \in H^1(\mathbb{R}^N)$. -/
@[simp, grind =]
theorem choquardEnergy_zero {N : ℕ} (α p q : ℝ) :
    choquardEnergy α p q (0 : W1p volume ⊤Ω[N] 2) = 0 := by
  have hzero_ae : (W1p.value (0 : W1p volume ⊤Ω[N] 2) : ℝ^[N] → ℝ) =ᵐ[volume] 0 := by
    rw [W1p.value_zero]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
  rw [choquardEnergy_def, choquardH1NormSq_eq_norm_sq, norm_zero,
    choquardNonlocalTerm_congr_ae α p q hzero_ae, choquardNonlocalTerm_zero]
  norm_num

/-- Unit nonlocal constraint set
$\{u \in H^1(\mathbb{R}^N) : \int_{\mathbb{R}^N} (I_\alpha * |u|^p)(x) |u(x)|^q\,dx = 1\}$. -/
def choquardMinSet (N : ℕ) (α p q : ℝ) : Set (W1p volume ⊤Ω[N] 2) :=
  {u | choquardNonlocalTerm α p q (W1p.value u) = 1}

/-- Definitional formula for `Papers.arxiv_1706_00706.choquardMinSet`. -/
theorem choquardMinSet_def (N : ℕ) (α p q : ℝ) :
    choquardMinSet N α p q = {u | choquardNonlocalTerm α p q (W1p.value u) = 1} := by
  rfl

/-- Membership characterization for `Papers.arxiv_1706_00706.choquardMinSet`. -/
@[simp, grind =]
theorem mem_choquardMinSet_iff {N : ℕ} {α p q : ℝ} {u : W1p volume ⊤Ω[N] 2} :
    u ∈ choquardMinSet N α p q ↔ choquardNonlocalTerm α p q (W1p.value u) = 1 := by
  rfl

/-- Homogeneous scaling of `choquardNonlocalTerm` under scalar multiplication on
$H^1(\mathbb{R}^N)$ for $p > 0$ and $q > 0$. -/
theorem choquardNonlocalTerm_value_smul {N : ℕ} (α : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (c : ℝ) (u : W1p volume ⊤Ω[N] 2) :
    choquardNonlocalTerm α p q (W1p.value (c • u)) =
      |c| ^ (p + q) * choquardNonlocalTerm α p q (W1p.value u) := by
  have hsmul : (W1p.value (c • u) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ c * W1p.value u x := by
    have hae : (W1p.value (c • u) : ℝ^[N] → ℝ) =ᵐ[volume] c • (W1p.value u : ℝ^[N] → ℝ) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using W1p.value_smul_ae c u
    exact hae.mono fun _ hx ↦ by dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul]
  rw [choquardNonlocalTerm_congr_ae α p q hsmul, choquardNonlocalTerm_const_mul α hp hq]

/-- Under `IsAdmissibleChoquardExponents N α p q`, the unit nonlocal constraint manifold
`choquardMinSet N α p q` is nonempty. -/
theorem choquardMinSet_nonempty {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) :
    (choquardMinSet N α p q).Nonempty := by
  let φ : ContDiffBump (0 : ℝ^[N]) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨u₀, hu₀_val, _, _, _⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := volume) (p := 2)
      φ.contDiff φ.hasCompactSupport
  have hu₀_ne : u₀ ≠ 0 := by
    intro hu₀_zero
    subst hu₀_zero
    have hzero : (W1p.value (0 : W1p volume ⊤Ω[N] 2) : ℝ^[N] → ℝ) =ᵐ[volume] 0 := by
      rw [W1p.value_zero]
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
    have hφ_zero : (φ : ℝ^[N] → ℝ) =ᵐ[volume] 0 := hu₀_val.symm.trans hzero
    have hball_pos : (volume : Measure ℝ^[N]) (ball (0 : ℝ^[N]) 1) ≠ 0 :=
      (measure_ball_pos volume (0 : ℝ^[N]) one_pos).ne'
    refine hball_pos (measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hφ_zero))
    have h1 : φ x = 1 := φ.one_of_mem_closedBall (ball_subset_closedBall hx)
    simp [h1]
  obtain ⟨_, _, hbound⟩ := exists_choquardNonlocalTerm_h1_bound h
  have hI_pos : 0 < choquardNonlocalTerm α p q (W1p.value u₀) := (hbound u₀).2.2.mpr hu₀_ne
  let c : ℝ := choquardNonlocalTerm α p q (W1p.value u₀) ^ (-(1 / (p + q)))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hI_pos _
  have hpq_ne : p + q ≠ 0 := (add_pos h.p_pos h.q_pos).ne'
  refine ⟨c • u₀, ?_⟩
  rw [mem_choquardMinSet_iff, choquardNonlocalTerm_value_smul α h.p_pos h.q_pos,
    abs_of_pos hc_pos]
  dsimp only [c]
  rw [← Real.rpow_mul hI_pos.le, neg_mul, one_div_mul_cancel hpq_ne, Real.rpow_neg_one,
    inv_mul_cancel₀ hI_pos.ne']

/-- Constrained minimization value
$M_p = \inf\{\|u\|_{H^1}^2 : u \in H^1(\mathbb{R}^N),\;
\int_{\mathbb{R}^N} (I_\alpha * |u|^p)(x) |u(x)|^q\,dx = 1\}$. -/
def choquardMinValue (N : ℕ) (α p q : ℝ) : ℝ :=
  sInf (choquardH1NormSq '' choquardMinSet N α p q)

/-- Definitional formula for `Papers.arxiv_1706_00706.choquardMinValue`. -/
theorem choquardMinValue_def (N : ℕ) (α p q : ℝ) :
    choquardMinValue N α p q = sInf (choquardH1NormSq '' choquardMinSet N α p q) := by
  rfl

/-- Lower bound `choquardMinValue N α p q ≤ choquardH1NormSq u` for every feasible
$u \in \text{choquardMinSet } N\, \alpha\, p\, q$. -/
theorem choquardMinValue_le_of_mem {N : ℕ} {α p q : ℝ} {u : W1p volume ⊤Ω[N] 2}
    (hu : u ∈ choquardMinSet N α p q) :
    choquardMinValue N α p q ≤ choquardH1NormSq u := by
  rw [choquardMinValue_def]
  exact csInf_le ⟨0, by rintro _ ⟨v, _, rfl⟩; exact choquardH1NormSq_nonneg v⟩ ⟨u, hu, rfl⟩

/-- Under `IsAdmissibleChoquardExponents N α p q`, the constrained infimum
`choquardMinValue N α p q` is strictly positive. -/
theorem choquardMinValue_pos {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) :
    0 < choquardMinValue N α p q := by
  obtain ⟨C, hC_pos, hbound⟩ := exists_choquardNonlocalTerm_h1_bound h
  have hpq_pos : 0 < p + q := add_pos h.p_pos h.q_pos
  have hexp_pos : 0 < 2 / (p + q) := by positivity
  have hlb_pos : 0 < C⁻¹ ^ (2 / (p + q)) := Real.rpow_pos_of_pos (inv_pos.mpr hC_pos) _
  rw [choquardMinValue_def]
  refine hlb_pos.trans_le (le_csInf ((choquardMinSet_nonempty h).image choquardH1NormSq) ?_)
  rintro _ ⟨u, hu, rfl⟩
  have h1 : 1 ≤ C * ‖u‖ ^ (p + q) := by
    simpa only [mem_choquardMinSet_iff.mp hu] using (hbound u).2.1
  have hinv_le : C⁻¹ ≤ ‖u‖ ^ (p + q) := (inv_le_iff_one_le_mul₀' hC_pos).mpr h1
  calc C⁻¹ ^ (2 / (p + q))
      ≤ (‖u‖ ^ (p + q)) ^ (2 / (p + q)) :=
        Real.rpow_le_rpow (inv_nonneg.mpr hC_pos.le) hinv_le hexp_pos.le
    _ = ‖u‖ ^ (2 : ℝ) := by
        rw [← Real.rpow_mul (norm_nonneg u), mul_div_cancel₀ _ hpq_pos.ne']
    _ = choquardH1NormSq u := by rw [Real.rpow_two, choquardH1NormSq_eq_norm_sq]

/-- Global Sobolev–Choquard inequality
$M_p \left(\int_{\mathbb{R}^N} (I_\alpha * |u|^p) |u|^q\,dx\right)^{2 / (p + q)} \le \|u\|_{H^1}^2$
for all $u \in H^1(\mathbb{R}^N)$ under `IsAdmissibleChoquardExponents N α p q`. -/
theorem choquardMinValue_mul_rpow_le {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) (u : W1p volume ⊤Ω[N] 2) :
    choquardMinValue N α p q *
        choquardNonlocalTerm α p q (W1p.value u) ^ (2 / (p + q)) ≤
      choquardH1NormSq u := by
  have hpq_pos : 0 < p + q := add_pos h.p_pos h.q_pos
  have hexp_ne : 2 / (p + q) ≠ 0 := (div_pos zero_lt_two hpq_pos).ne'
  by_cases hu0 : u = 0
  · subst hu0
    have hzero_ae : (W1p.value (0 : W1p volume ⊤Ω[N] 2) : ℝ^[N] → ℝ) =ᵐ[volume] 0 := by
      rw [W1p.value_zero]
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
    rw [choquardNonlocalTerm_congr_ae α p q hzero_ae, choquardNonlocalTerm_zero,
      Real.zero_rpow hexp_ne, mul_zero]
    exact choquardH1NormSq_nonneg 0
  · obtain ⟨_, _, hbound⟩ := exists_choquardNonlocalTerm_h1_bound h
    set I : ℝ := choquardNonlocalTerm α p q (W1p.value u)
    have hI_pos : 0 < I := (hbound u).2.2.mpr hu0
    let c : ℝ := I ^ (-(1 / (p + q)))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hI_pos _
    have hmem : c • u ∈ choquardMinSet N α p q := by
      rw [mem_choquardMinSet_iff, choquardNonlocalTerm_value_smul α h.p_pos h.q_pos,
        abs_of_pos hc_pos]
      dsimp only [c, I]
      rw [← Real.rpow_mul hI_pos.le, neg_mul, one_div_mul_cancel hpq_pos.ne',
        Real.rpow_neg_one, inv_mul_cancel₀ hI_pos.ne']
    have hle := choquardMinValue_le_of_mem hmem
    rw [choquardH1NormSq_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, mul_pow] at hle
    have hc_sq : c ^ 2 = I ^ (-(2 / (p + q))) := by
      dsimp only [c]
      rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hI_pos.le]
      congr 1
      push_cast
      ring
    rw [hc_sq] at hle
    have hpos_pow : 0 < I ^ (2 / (p + q)) := Real.rpow_pos_of_pos hI_pos _
    calc choquardMinValue N α p q * I ^ (2 / (p + q))
        ≤ I ^ (-(2 / (p + q))) * ‖u‖ ^ 2 * I ^ (2 / (p + q)) :=
          mul_le_mul_of_nonneg_right hle hpos_pow.le
      _ = (I ^ (-(2 / (p + q))) * I ^ (2 / (p + q))) * ‖u‖ ^ 2 := by ring
      _ = ‖u‖ ^ 2 := by rw [← Real.rpow_add hI_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      _ = choquardH1NormSq u := (choquardH1NormSq_eq_norm_sq u).symm

/-- Pointwise Euler–Lagrange nonlinearity
$q (I_\alpha * |f|^p)(x) |f(x)|^{q - 2} f(x) + p (I_\alpha * |f|^q)(x) |f(x)|^{p - 2} f(x)$
of the two-exponent Choquard equation. -/
def choquardNonlinearity {N : ℕ} (α p q : ℝ) (f : ℝ^[N] → ℝ) (x : ℝ^[N]) : ℝ :=
  q * choquardRieszConv α (fun y ↦ |f y| ^ p) x * |f x| ^ (q - 2) * f x +
    p * choquardRieszConv α (fun y ↦ |f y| ^ q) x * |f x| ^ (p - 2) * f x

/-- Definitional formula for `Papers.arxiv_1706_00706.choquardNonlinearity`. -/
theorem choquardNonlinearity_def {N : ℕ} (α p q : ℝ) (f : ℝ^[N] → ℝ) (x : ℝ^[N]) :
    choquardNonlinearity α p q f x =
      q * choquardRieszConv α (fun y ↦ |f y| ^ p) x * |f x| ^ (q - 2) * f x +
        p * choquardRieszConv α (fun y ↦ |f y| ^ q) x * |f x| ^ (p - 2) * f x := by
  rfl

/-- `choquardNonlinearity` vanishes identically on the zero function. -/
@[simp, grind =]
theorem choquardNonlinearity_zero {N : ℕ} (α p q : ℝ) (x : ℝ^[N]) :
    choquardNonlinearity α p q (0 : ℝ^[N] → ℝ) x = 0 := by
  simp [choquardNonlinearity_def]

/-- Symmetry of `choquardNonlinearity` under swapping $p$ and $q$. -/
theorem choquardNonlinearity_comm {N : ℕ} (α p q : ℝ) (f : ℝ^[N] → ℝ) (x : ℝ^[N]) :
    choquardNonlinearity α p q f x = choquardNonlinearity α q p f x := by
  rw [choquardNonlinearity_def, choquardNonlinearity_def, add_comm]

/-- Almost-everywhere congruence for `choquardNonlinearity`. -/
theorem choquardNonlinearity_congr_ae {N : ℕ} (α p q : ℝ) {f g : ℝ^[N] → ℝ}
    (hfg : f =ᵐ[volume] g) :
    choquardNonlinearity α p q f =ᵐ[volume] choquardNonlinearity α p q g := by
  have hp : ∀ x, choquardRieszConv α (fun y ↦ |f y| ^ p) x =
      choquardRieszConv α (fun y ↦ |g y| ^ p) x :=
    choquardRieszConv_congr_ae α (hfg.mono fun _ hy ↦ by dsimp only; rw [hy])
  have hq : ∀ x, choquardRieszConv α (fun y ↦ |f y| ^ q) x =
      choquardRieszConv α (fun y ↦ |g y| ^ q) x :=
    choquardRieszConv_congr_ae α (hfg.mono fun _ hy ↦ by dsimp only; rw [hy])
  refine hfg.mono fun x hx ↦ ?_
  rw [choquardNonlinearity_def, choquardNonlinearity_def, hp x, hq x, hx]

/-- Distributional weak solution $u \in H^1(\mathbb{R}^N)$ of the two-exponent Choquard equation
$-\Delta u + u = q (I_\alpha * |u|^p) |u|^{q - 2} u + p (I_\alpha * |u|^q) |u|^{p - 2} u$
against smooth compactly supported test functions, with a.e. integrability of both Riesz
convolutions on $\{x : u(x) \neq 0\}$ and `volume`-integrability of the nonlinear pairing. -/
def IsChoquardWeakSol {N : ℕ} (α p q : ℝ) (u : W1p volume ⊤Ω[N] 2) : Prop :=
  (∀ᵐ x : ℝ^[N], W1p.value u x ≠ 0 →
    Integrable (fun y ↦ choquardRieszKernel N α (x - y) * |W1p.value u y| ^ p) volume ∧
    Integrable (fun y ↦ choquardRieszKernel N α (x - y) * |W1p.value u y| ^ q) volume) ∧
  ∀ φ : ℝ^[N] → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    Integrable (fun x ↦ choquardNonlinearity α p q (W1p.value u) x * φ x) volume ∧
    (∫ x, ⟪W1p.gradient u x, ∇ φ x⟫_ℝ) + (∫ x, W1p.value u x * φ x) =
      ∫ x, choquardNonlinearity α p q (W1p.value u) x * φ x

/-- Definitional equality for `Papers.arxiv_1706_00706.IsChoquardWeakSol`. -/
theorem isChoquardWeakSol_def {N : ℕ} (α p q : ℝ) (u : W1p volume ⊤Ω[N] 2) :
    IsChoquardWeakSol α p q u =
      ((∀ᵐ x : ℝ^[N], W1p.value u x ≠ 0 →
        Integrable (fun y ↦ choquardRieszKernel N α (x - y) * |W1p.value u y| ^ p) volume ∧
        Integrable (fun y ↦ choquardRieszKernel N α (x - y) * |W1p.value u y| ^ q) volume) ∧
      ∀ φ : ℝ^[N] → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        Integrable (fun x ↦ choquardNonlinearity α p q (W1p.value u) x * φ x) volume ∧
        (∫ x, ⟪W1p.gradient u x, ∇ φ x⟫_ℝ) + (∫ x, W1p.value u x * φ x) =
          ∫ x, choquardNonlinearity α p q (W1p.value u) x * φ x) := by
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_1706_00706.IsChoquardWeakSol`. -/
@[simp, grind =]
theorem isChoquardWeakSol_iff {N : ℕ} {α p q : ℝ} {u : W1p volume ⊤Ω[N] 2} :
    IsChoquardWeakSol α p q u ↔
      (∀ᵐ x : ℝ^[N], W1p.value u x ≠ 0 →
        Integrable (fun y ↦ choquardRieszKernel N α (x - y) * |W1p.value u y| ^ p) volume ∧
        Integrable (fun y ↦ choquardRieszKernel N α (x - y) * |W1p.value u y| ^ q) volume) ∧
      ∀ φ : ℝ^[N] → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        Integrable (fun x ↦ choquardNonlinearity α p q (W1p.value u) x * φ x) volume ∧
        (∫ x, ⟪W1p.gradient u x, ∇ φ x⟫_ℝ) + (∫ x, W1p.value u x * φ x) =
          ∫ x, choquardNonlinearity α p q (W1p.value u) x * φ x := by
  rfl

/-- The zero function $0 \in H^1(\mathbb{R}^N)$ is a weak solution of the Choquard equation for all
$(\alpha, p, q)$. -/
theorem isChoquardWeakSol_zero {N : ℕ} (α p q : ℝ) :
    IsChoquardWeakSol α p q (0 : W1p volume ⊤Ω[N] 2) := by
  have hval0 : ∀ᵐ x : ℝ^[N], W1p.value (0 : W1p volume ⊤Ω[N] 2) x = 0 := by
    have hae : (W1p.value (0 : W1p volume ⊤Ω[N] 2) : ℝ^[N] → ℝ) =ᵐ[volume] 0 := by
      rw [W1p.value_zero]
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
    exact hae.mono fun _ hx ↦ hx
  have hgrad0 : ∀ᵐ x : ℝ^[N], W1p.gradient (0 : W1p volume ⊤Ω[N] 2) x = 0 := by
    have hae : (W1p.gradient (0 : W1p volume ⊤Ω[N] 2) : ℝ^[N] → ℝ^[N]) =ᵐ[volume] 0 := by
      rw [W1p.gradient_zero]
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_zero ℝ^[N] 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
    exact hae.mono fun _ hx ↦ hx
  rw [isChoquardWeakSol_iff]
  refine ⟨hval0.mono fun x hx hne ↦ (hne hx).elim, fun φ _ _ ↦ ?_⟩
  have hrhs0 : (fun x ↦ choquardNonlinearity α p q (W1p.value (0 : W1p volume ⊤Ω[N] 2)) x * φ x)
      =ᵐ[volume] 0 :=
    hval0.mono fun x hx ↦ by
      dsimp only [Pi.zero_apply]
      rw [choquardNonlinearity_def, hx, mul_zero, mul_zero, add_zero, zero_mul]
  have hg_int0 : (fun x ↦ ⟪W1p.gradient (0 : W1p volume ⊤Ω[N] 2) x, ∇ φ x⟫_ℝ) =ᵐ[volume] 0 :=
    hgrad0.mono fun x hx ↦ by dsimp only [Pi.zero_apply]; rw [hx, inner_zero_left]
  have hv_int0 : (fun x ↦ W1p.value (0 : W1p volume ⊤Ω[N] 2) x * φ x) =ᵐ[volume] 0 :=
    hval0.mono fun x hx ↦ by dsimp only [Pi.zero_apply]; rw [hx, zero_mul]
  refine ⟨(integrable_zero _ _ _).congr hrhs0.symm, ?_⟩
  rw [integral_eq_zero_of_ae hg_int0, integral_eq_zero_of_ae hv_int0,
    integral_eq_zero_of_ae hrhs0, add_zero]

/-- Symmetry of `IsChoquardWeakSol` under swapping $p$ and $q$. -/
theorem isChoquardWeakSol_comm {N : ℕ} {α p q : ℝ} {u : W1p volume ⊤Ω[N] 2} :
    IsChoquardWeakSol α p q u ↔ IsChoquardWeakSol α q p u := by
  simp only [isChoquardWeakSol_iff, and_comm (a := Integrable (fun y ↦ _ * |W1p.value u y| ^ p) _),
    choquardNonlinearity_comm α p q]

/-- Ground state solution $u \in H^1(\mathbb{R}^N) \setminus \{0\}$ of the two-exponent Choquard
equation: a nontrivial weak solution minimizing `choquardEnergy α p q` among all nontrivial weak
solutions. -/
def IsChoquardGroundState {N : ℕ} (α p q : ℝ) (u : W1p volume ⊤Ω[N] 2) : Prop :=
  u ≠ 0 ∧ IsChoquardWeakSol α p q u ∧
    ∀ v : W1p volume ⊤Ω[N] 2,
      v ≠ 0 → IsChoquardWeakSol α p q v → choquardEnergy α p q u ≤ choquardEnergy α p q v

/-- Definitional equality for `Papers.arxiv_1706_00706.IsChoquardGroundState`. -/
theorem isChoquardGroundState_def {N : ℕ} (α p q : ℝ) (u : W1p volume ⊤Ω[N] 2) :
    IsChoquardGroundState α p q u =
      (u ≠ 0 ∧ IsChoquardWeakSol α p q u ∧
        ∀ v : W1p volume ⊤Ω[N] 2,
          v ≠ 0 → IsChoquardWeakSol α p q v → choquardEnergy α p q u ≤ choquardEnergy α p q v) := by
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_1706_00706.IsChoquardGroundState`. -/
@[simp, grind =]
theorem isChoquardGroundState_iff {N : ℕ} {α p q : ℝ} {u : W1p volume ⊤Ω[N] 2} :
    IsChoquardGroundState α p q u ↔
      u ≠ 0 ∧ IsChoquardWeakSol α p q u ∧
        ∀ v : W1p volume ⊤Ω[N] 2,
          v ≠ 0 → IsChoquardWeakSol α p q v → choquardEnergy α p q u ≤ choquardEnergy α p q v := by
  rfl

end VariationalAndSolutions

end Papers.arxiv_1706_00706
