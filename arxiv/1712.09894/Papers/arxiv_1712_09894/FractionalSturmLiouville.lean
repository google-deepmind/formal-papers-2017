module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Dehghan, Angelo B. Mingarelli,
   "Fractional Sturm-Liouville eigenvalue problems, II", arXiv:1712.09894 (v2),
   https://arxiv.org/abs/1712.09894, DOI: https://doi.org/10.3390/fractalfract6090487. Original
   paper copyright (c) 2017–2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1712_09894.VolterraExistence
public import PaperLib.Analysis.SpecialFunctions.MittagLefflerFractional

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Fractional Sturm-Liouville Problem and Mittag-Leffler Volterra Convolutions

Formalizes Section 1 and Section 4 (`Lemmas 4.1–4.3`) of Dehghan and Mingarelli,
*Fractional Sturm-Liouville eigenvalue problems, II* (`arXiv:1712.09894v2`):

- the three-term fractional Sturm-Liouville equation
  $-{}^c\mathcal{D}_{0^+}^\alpha \circ \mathcal{D}_{0^+}^\alpha y(t) + q(t) y(t) = \lambda y(t)$
  and fractional Dirichlet boundary conditions $\mathcal{I}_{0^+}^{1 - \alpha} y(0^+) = 0$,
  $\mathcal{I}_{0^+}^{1 - \alpha} y(1) = 0$ (Equations (1.1)–(1.2));
- direct fractional-calculus verification of the two fundamental Mittag-Leffler solutions
  (`Lemma 4.1` for $1/2 < \alpha < 1$, together with a boundary defect witness at $\alpha = 1/2$,
  and `Lemma 4.2` for all $0 < \alpha < 1$);
- triangular Fubini fractional integration, continuity, and Riemann-Liouville/Caputo
  differentiation of the Mittag-Leffler Volterra convolution (`Lemma 4.3`, Equations (4.3)–(4.5)).

## Main declarations

- `Papers.arxiv_1712_09894.fractionalSLOp`, `Papers.arxiv_1712_09894.IsFractionalSLSol`,
  `Papers.arxiv_1712_09894.SatisfiesDirichletBC`,
  `Papers.arxiv_1712_09894.IsFractionalSLAdmissible`,
  `Papers.arxiv_1712_09894.IsFractionalSLEigenvalue`
- `Papers.arxiv_1712_09894.volterraKernel`, `Papers.arxiv_1712_09894.volterraConv`,
  `Papers.arxiv_1712_09894.volterraRHS`, `Papers.arxiv_1712_09894.IsVolterraSLSol`,
  `Papers.arxiv_1712_09894.volterraConvStep1`
- `Papers.arxiv_1712_09894.leftRLDeriv_fund1`, `Papers.arxiv_1712_09894.isFractionalSLSol_fund1`,
  `Papers.arxiv_1712_09894.fractionalSLOp_fund1_half_ne`,
  `Papers.arxiv_1712_09894.leftRLDeriv_fund2`, `Papers.arxiv_1712_09894.isFractionalSLSol_fund2`
- `Papers.arxiv_1712_09894.leftRLIntegral_ml_conv`,
  `Papers.arxiv_1712_09894.leftRLIntegral_volterraConv`,
  `Papers.arxiv_1712_09894.continuousOn_volterraConv`,
  `Papers.arxiv_1712_09894.continuousOn_volterraConvStep1`,
  `Papers.arxiv_1712_09894.leftRLDeriv_volterraConv`,
  `Papers.arxiv_1712_09894.leftRLIntegral_volterraConvStep1`,
  `Papers.arxiv_1712_09894.leftRLDeriv_volterraConv_step2`,
  `Papers.arxiv_1712_09894.caputoDeriv_volterraConvStep1_of_ac`

## Source correspondence

- `main.tex` (`arXiv:1712.09894v2`):
  - Section 1 (Equations (1.1)–(1.2)): `fractionalSLOp`, `IsFractionalSLSol`,
    `SatisfiesDirichletBC`, `IsFractionalSLAdmissible`, `IsFractionalSLEigenvalue`
  - Lemma 4.1 (Equation (4.1)): `leftRLDeriv_fund1`, `isFractionalSLSol_fund1`,
    `fractionalSLOp_fund1_half_ne`
  - Lemma 4.2 (Equation (4.2)): `leftRLDeriv_fund2`, `isFractionalSLSol_fund2`
  - Lemma 4.3 (Equations (4.3)–(4.5)): `leftRLIntegral_volterraConv`, `leftRLDeriv_volterraConv`,
    `leftRLIntegral_volterraConvStep1`, `leftRLDeriv_volterraConv_step2`,
    `caputoDeriv_volterraConvStep1_of_ac`
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_1712_09894

/-! ### Fractional Sturm-Liouville Problem and Boundary Conditions (Section 1, Eqs. (1.1)–(1.2)) -/

/-- Left-hand side of the fractional Sturm-Liouville differential equation (Equation (1.1)):
$-{}^c\mathcal{D}_{0^+}^\alpha(\mathcal{D}_{0^+}^\alpha y)(t) + q(t) y(t)$. -/
noncomputable def fractionalSLOp (α : ℝ) (q y : ℝ → ℂ) (t : ℝ) : ℂ :=
  -caputoDeriv α 0 (riemannLiouvilleDeriv α 0 y) t + q t * y t

/-- Definitional unfolding of `fractionalSLOp`. -/
lemma fractionalSLOp_def (α : ℝ) (q y : ℝ → ℂ) (t : ℝ) :
    fractionalSLOp α q y t =
      -caputoDeriv α 0 (riemannLiouvilleDeriv α 0 y) t + q t * y t := by rw [fractionalSLOp]

/-- Predicate that $y : \mathbb{R} \to \mathbb{C}$ satisfies the fractional Sturm-Liouville
equation (Equation (1.1)) pointwise on $(0, 1)$. -/
def IsFractionalSLSol (α : ℝ) (lam : ℂ) (q y : ℝ → ℂ) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, fractionalSLOp α q y t = lam * y t

/-- Definitional unfolding of `IsFractionalSLSol`. -/
lemma isFractionalSLSol_iff {α : ℝ} {lam : ℂ} {q y : ℝ → ℂ} :
    IsFractionalSLSol α lam q y ↔ ∀ t ∈ Ioo (0 : ℝ) 1, fractionalSLOp α q y t = lam * y t := by
  rw [IsFractionalSLSol]

/-- Dirichlet-type fractional boundary conditions (Equation (1.2)):
$\lim_{t \to 0^+} \mathcal{I}_{0^+}^{1 - \alpha} y(t) = 0$ and
$\mathcal{I}_{0^+}^{1 - \alpha} y(1) = 0$. -/
def SatisfiesDirichletBC (α : ℝ) (y : ℝ → ℂ) : Prop :=
  Tendsto (leftRLIntegral (1 - α) 0 y) (𝓝[>] 0) (𝓝 0) ∧
    leftRLIntegral (1 - α) 0 y 1 = 0

/-- Definitional unfolding of `SatisfiesDirichletBC`. -/
lemma satisfiesDirichletBC_iff {α : ℝ} {y : ℝ → ℂ} :
    SatisfiesDirichletBC α y ↔
      Tendsto (leftRLIntegral (1 - α) 0 y) (𝓝[>] 0) (𝓝 0) ∧
        leftRLIntegral (1 - α) 0 y 1 = 0 := by
  rw [SatisfiesDirichletBC]

/-- Classical regularity domain for continuous eigenfunctions of the fractional Sturm-Liouville
operator (Sections 1, 3, 6): $y \in C[0, 1]$, $\mathcal{I}_{0^+}^{1 - \alpha} y \in AC[0, 1]$,
and $\mathcal{D}_{0^+}^\alpha y$ agrees on $(0, 1)$ with a function in $AC[0, 1]$. -/
def IsFractionalSLAdmissible (α : ℝ) (y : ℝ → ℂ) : Prop :=
  ContinuousOn y (Icc 0 1) ∧
  AbsolutelyContinuousOnInterval (leftRLIntegral (1 - α) 0 y) 0 1 ∧
  ∃ g₂ : ℝ → ℂ, AbsolutelyContinuousOnInterval g₂ 0 1 ∧ EqOn (leftRLDeriv 1 α 0 y) g₂ (Ioo 0 1)

/-- Definitional unfolding of `IsFractionalSLAdmissible`. -/
lemma isFractionalSLAdmissible_iff {α : ℝ} {y : ℝ → ℂ} :
    IsFractionalSLAdmissible α y ↔
      ContinuousOn y (Icc 0 1) ∧
      AbsolutelyContinuousOnInterval (leftRLIntegral (1 - α) 0 y) 0 1 ∧
      ∃ g₂ : ℝ → ℂ, AbsolutelyContinuousOnInterval g₂ 0 1 ∧
        EqOn (leftRLDeriv 1 α 0 y) g₂ (Ioo 0 1) := by
  rw [IsFractionalSLAdmissible]

/-- Predicate that $\lambda \in \mathbb{C}$ is an eigenvalue of the fractional Sturm-Liouville
boundary value problem (Equations (1.1)–(1.2)) with potential $q$. -/
def IsFractionalSLEigenvalue (α : ℝ) (q : ℝ → ℂ) (lam : ℂ) : Prop :=
  ∃ y : ℝ → ℂ, IsFractionalSLAdmissible α y ∧ (∃ t ∈ Ioo (0 : ℝ) 1, y t ≠ 0) ∧
    IsFractionalSLSol α lam q y ∧ SatisfiesDirichletBC α y

/-- Definitional unfolding of `IsFractionalSLEigenvalue`. -/
lemma isFractionalSLEigenvalue_iff {α : ℝ} {q : ℝ → ℂ} {lam : ℂ} :
    IsFractionalSLEigenvalue α q lam ↔
      ∃ y : ℝ → ℂ, IsFractionalSLAdmissible α y ∧ (∃ t ∈ Ioo (0 : ℝ) 1, y t ≠ 0) ∧
        IsFractionalSLSol α lam q y ∧ SatisfiesDirichletBC α y := by
  rw [IsFractionalSLEigenvalue]

/-! ### Mittag-Leffler Volterra Kernel and Equivalent Volterra Equation (Equation (4.6)) -/

/-- Volterra integral kernel $K_\alpha(u; \lambda) =
u^{2\alpha - 1} E_{2\alpha, 2\alpha}(-\lambda u^{2\alpha})$ appearing in Equation (4.6). -/
noncomputable def volterraKernel (α : ℝ) (lam : ℂ) (u : ℝ) : ℂ :=
  ((u ^ (2 * α - 1) : ℝ) : ℂ) *
    Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α : ℝ) : ℂ) (-lam * ((u ^ (2 * α) : ℝ) : ℂ))

/-- Definitional unfolding of `volterraKernel`. -/
lemma volterraKernel_def (α : ℝ) (lam : ℂ) (u : ℝ) :
    volterraKernel α lam u =
      ((u ^ (2 * α - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α : ℝ) : ℂ)
          (-lam * ((u ^ (2 * α) : ℝ) : ℂ)) := by rw [volterraKernel]

/-- Volterra convolution $\int_0^t K_\alpha(t - s; \lambda) f(s)\,ds$. -/
noncomputable def volterraConv (α : ℝ) (lam : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in Ioo 0 t, volterraKernel α lam (t - s) * f s

/-- Definitional unfolding of `volterraConv`. -/
lemma volterraConv_def (α : ℝ) (lam : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    volterraConv α lam f t = ∫ s in Ioo 0 t, volterraKernel α lam (t - s) * f s := by
  rw [volterraConv]

/-- Right-hand side of the Mittag-Leffler Volterra integral equation (Equation (4.6)). -/
noncomputable def volterraRHS (α : ℝ) (lam c₁ c₂ : ℂ) (q y : ℝ → ℂ) (t : ℝ) : ℂ :=
  c₁ * (((t ^ (α - 1) : ℝ) : ℂ) *
      Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (α : ℂ) (-lam * ((t ^ (2 * α) : ℝ) : ℂ))) +
    c₂ * (((t ^ α : ℝ) : ℂ) *
      Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
        (-lam * ((t ^ (2 * α) : ℝ) : ℂ))) +
    volterraConv α lam (fun s ↦ q s * y s) t

/-- Definitional unfolding of `volterraRHS`. -/
lemma volterraRHS_def (α : ℝ) (lam c₁ c₂ : ℂ) (q y : ℝ → ℂ) (t : ℝ) :
    volterraRHS α lam c₁ c₂ q y t =
      c₁ * (((t ^ (α - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (α : ℂ) (-lam * ((t ^ (2 * α) : ℝ) : ℂ))) +
        c₂ * (((t ^ α : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
            (-lam * ((t ^ (2 * α) : ℝ) : ℂ))) +
        volterraConv α lam (fun s ↦ q s * y s) t := by rw [volterraRHS]

/-- Predicate that $y : \mathbb{R} \to \mathbb{C}$ satisfies the Mittag-Leffler Volterra integral
equation (Equation (4.6)) pointwise on $(0, 1]$. -/
def IsVolterraSLSol (α : ℝ) (lam c₁ c₂ : ℂ) (q y : ℝ → ℂ) : Prop :=
  ∀ t ∈ Ioc (0 : ℝ) 1, y t = volterraRHS α lam c₁ c₂ q y t

/-- Definitional unfolding of `IsVolterraSLSol`. -/
lemma isVolterraSLSol_iff {α : ℝ} {lam c₁ c₂ : ℂ} {q y : ℝ → ℂ} :
    IsVolterraSLSol α lam c₁ c₂ q y ↔
      ∀ t ∈ Ioc (0 : ℝ) 1, y t = volterraRHS α lam c₁ c₂ q y t := by
  rw [IsVolterraSLSol]

/-! ### Fundamental Mittag-Leffler Solutions (`Lemma 4.1` and `Lemma 4.2`) -/

/-- Fractional integral of the first fundamental Mittag-Leffler solution: for $0 < \alpha < 1$,
$\lambda \in \mathbb{C}$, and $t > 0$,
$\mathcal{I}_{0^+}^{1 - \alpha}(s \mapsto s^{\alpha - 1} E_{2\alpha, \alpha}(-\lambda s^{2\alpha}))$
evaluated at $t$ equals $E_{2\alpha, 1}(-\lambda t^{2\alpha})$. -/
theorem leftRLIntegral_fund1 {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (lam : ℂ) (ht : 0 < t) :
    leftRLIntegral (1 - α) 0
      (fun s : ℝ ↦ ((s ^ (α - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (α : ℂ) (-lam * ((s ^ (2 * α) : ℝ) : ℂ))) t =
      Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1 (-lam * ((t ^ (2 * α) : ℝ) : ℂ)) := by
  rw [leftRLIntegral_def]
  have h := Complex.riemannLiouvilleIntegral_rpow_mul_mittagLeffler (ν := 1 - α) (α := 2 * α)
    (β := α) (x := t) (-lam) (by linarith) (by positivity) hα0 ht
  simpa [show α + (1 - α) = 1 by ring] using h

/-- Fractional integral of the second fundamental Mittag-Leffler solution: for $0 < \alpha < 1$,
$\lambda \in \mathbb{C}$, and $t > 0$,
$\mathcal{I}_{0^+}^{1 - \alpha}(s \mapsto s^\alpha E_{2\alpha, \alpha + 1}(-\lambda s^{2\alpha}))(t)
= t E_{2\alpha, 2}(-\lambda t^{2\alpha})$. -/
theorem leftRLIntegral_fund2 {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (lam : ℂ) (ht : 0 < t) :
    leftRLIntegral (1 - α) 0
      (fun s : ℝ ↦ ((s ^ α : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
          (-lam * ((s ^ (2 * α) : ℝ) : ℂ))) t =
      (t : ℂ) * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2 (-lam * ((t ^ (2 * α) : ℝ) : ℂ)) := by
  rw [leftRLIntegral_def]
  have h := Complex.riemannLiouvilleIntegral_rpow_mul_mittagLeffler (ν := 1 - α) (α := 2 * α)
    (β := α + 1) (x := t) (-lam) (by linarith) (by positivity) (by positivity) ht
  simpa [show α + 1 - 1 = α by ring, show (α + 1) + (1 - α) = 2 by ring,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using h

/-- Equation (4.1) (`Lemma 4.1`, first step): for $0 < \alpha < 1$, $\lambda \in \mathbb{C}$,
and $t > 0$,
$\mathcal{D}_{0^+}^\alpha(s \mapsto s^{\alpha - 1} E_{2\alpha, \alpha}(-\lambda s^{2\alpha}))(t)
= -\lambda t^{2\alpha - 1} E_{2\alpha, 2\alpha}(-\lambda t^{2\alpha})$. -/
theorem leftRLDeriv_fund1 {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (lam : ℂ) (ht : 0 < t) :
    leftRLDeriv 1 α 0
      (fun s : ℝ ↦ ((s ^ (α - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (α : ℂ) (-lam * ((s ^ (2 * α) : ℝ) : ℂ))) t =
      -lam * volterraKernel α lam t := by
  have hev : riemannLiouvilleIntegral (1 - α) 0
      (fun s : ℝ ↦ ((s ^ (α - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (α : ℂ) (-lam * ((s ^ (2 * α) : ℝ) : ℂ))) =ᶠ[𝓝 t]
      fun s : ℝ ↦ Complex.mittagLefflerOne ((2 * α : ℝ) : ℂ) (-lam * ((s ^ (2 * α) : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have h := leftRLIntegral_fund1 hα0 hα1 lam (mem_Ioi.mp hs)
    rw [leftRLIntegral_def] at h
    rw [Complex.mittagLefflerOne_def]
    exact h
  rw [leftRLDeriv_one_eq, riemannLiouvilleDeriv_def, hev.deriv_eq,
    (Complex.hasDerivAt_mittagLefflerOne_mul_rpow (by positivity : 0 < 2 * α) (-lam) ht).deriv,
    volterraKernel_def]
  ring

/-- `Lemma 4.1`: for $1/2 < \alpha < 1$, $\lambda \in \mathbb{C}$, and $t > 0$, the first
fundamental solution $y_1(t) = t^{\alpha - 1} E_{2\alpha, \alpha}(-\lambda t^{2\alpha})$ satisfies
$-{}^c\mathcal{D}_{0^+}^\alpha \mathcal{D}_{0^+}^\alpha y_1(t) = \lambda y_1(t)$. -/
theorem isFractionalSLSol_fund1 {α t : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (lam : ℂ)
    (ht : 0 < t) :
    fractionalSLOp α 0
      (fun s : ℝ ↦ ((s ^ (α - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (α : ℂ) (-lam * ((s ^ (2 * α) : ℝ) : ℂ))) t =
      lam * (((t ^ (α - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (α : ℂ) (-lam * ((t ^ (2 * α) : ℝ) : ℂ))) := by
  have hα0 : 0 < α := by linarith
  have hD' : ∀ s > 0, deriv (riemannLiouvilleDeriv α 0
      (fun u : ℝ ↦ ((u ^ (α - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (α : ℂ) (-lam * ((u ^ (2 * α) : ℝ) : ℂ)))) s =
      -lam * (((s ^ (2 * α - 2) : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α - 1 : ℝ) : ℂ)
          (-lam * ((s ^ (2 * α) : ℝ) : ℂ))) := fun s hs ↦ by
    have hev : riemannLiouvilleDeriv α 0
        (fun u : ℝ ↦ ((u ^ (α - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (α : ℂ) (-lam * ((u ^ (2 * α) : ℝ) : ℂ))) =ᶠ[𝓝 s]
        fun u : ℝ ↦ (-lam) * (((u ^ (2 * α - 1) : ℝ) : ℂ) *
          Complex.prabhakar ((2 * α : ℝ) : ℂ) ((2 * α : ℝ) : ℂ) (1 : ℝ)
            (-lam * ((u ^ (2 * α) : ℝ) : ℂ))) := by
      filter_upwards [Ioi_mem_nhds hs] with u hu
      have h := leftRLDeriv_fund1 hα0 hα_hi lam (mem_Ioi.mp hu)
      simpa [leftRLDeriv_one_eq, volterraKernel_def, Complex.prabhakar_one_gamma] using h
    rw [hev.deriv_eq,
      ((Complex.hasDerivAt_rpow_mul_prabhakar (by positivity : 0 < 2 * α)
        (2 * α) 1 (-lam) hs).const_mul (-lam)).deriv]
    simp [Complex.prabhakar_one_gamma]
  rw [fractionalSLOp_def, Pi.zero_apply, zero_mul, add_zero, caputoDeriv_def]
  have hcongr : riemannLiouvilleIntegral (1 - α) 0
      (deriv (riemannLiouvilleDeriv α 0
        (fun u : ℝ ↦ ((u ^ (α - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (α : ℂ) (-lam * ((u ^ (2 * α) : ℝ) : ℂ))))) t =
      (-lam) * riemannLiouvilleIntegral (1 - α) 0
        (fun s : ℝ ↦ ((s ^ ((2 * α - 1) - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α - 1 : ℝ) : ℂ)
            (-lam * ((s ^ (2 * α) : ℝ) : ℂ))) t := by
    rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [hD' s hs.1, Complex.real_smul, Complex.real_smul, show (2 * α - 1) - 1 = 2 * α - 2 by ring]
    ring
  rw [hcongr, Complex.riemannLiouvilleIntegral_rpow_mul_mittagLeffler (ν := 1 - α) (α := 2 * α)
    (β := 2 * α - 1) (-lam) (by linarith) (by positivity) (by linarith) ht,
    show (2 * α - 1) + (1 - α) = α by ring]
  ring

/-- Sharpness witness for `Lemma 4.1` at $\alpha = 1/2$: when $\lambda \neq 0$ and $t > 0$,
$\mathcal{D}_{0^+}^{1/2} y_1(0^+) = -\lambda \neq 0$, producing the nonzero Caputo defect
$-{}^c\mathcal{D}_{0^+}^{1/2} \mathcal{D}_{0^+}^{1/2} y_1(t) =
\lambda y_1(t) - \lambda t^{-1/2} / \Gamma(1/2) \neq \lambda y_1(t)$. -/
theorem fractionalSLOp_fund1_half_ne {lam : ℂ} (hlam : lam ≠ 0) {t : ℝ} (ht : 0 < t) :
    fractionalSLOp (1 / 2) 0
      (fun s : ℝ ↦ ((s ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * (1 / 2 : ℝ) : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)
          (-lam * ((s ^ (2 * (1 / 2 : ℝ)) : ℝ) : ℂ))) t ≠
      lam * (((t ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * (1 / 2 : ℝ) : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)
          (-lam * ((t ^ (2 * (1 / 2 : ℝ)) : ℝ) : ℂ))) := by
  have hD : ∀ s > 0, riemannLiouvilleDeriv (1 / 2) 0
      (fun u : ℝ ↦ ((u ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * (1 / 2 : ℝ) : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)
          (-lam * ((u ^ (2 * (1 / 2 : ℝ)) : ℝ) : ℂ))) s =
      -lam * Complex.exp (-lam * (s : ℂ)) := fun s hs ↦ by
    have h := leftRLDeriv_fund1 (α := 1 / 2) (by norm_num) (by norm_num) lam hs
    rw [leftRLDeriv_one_eq, volterraKernel_def] at h
    simpa [show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_zero, Real.rpow_one,
      Complex.mittagLeffler_one_one] using h
  have hD' : ∀ s > 0, deriv (riemannLiouvilleDeriv (1 / 2) 0
      (fun u : ℝ ↦ ((u ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * (1 / 2 : ℝ) : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)
          (-lam * ((u ^ (2 * (1 / 2 : ℝ)) : ℝ) : ℂ)))) s =
      lam ^ 2 * Complex.mittagLeffler 1 1 (-lam * ((s ^ (1 : ℝ) : ℝ) : ℂ)) := fun s hs ↦ by
    have hev : riemannLiouvilleDeriv (1 / 2) 0
        (fun u : ℝ ↦ ((u ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * (1 / 2 : ℝ) : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)
            (-lam * ((u ^ (2 * (1 / 2 : ℝ)) : ℝ) : ℂ))) =ᶠ[𝓝 s]
        fun u : ℝ ↦ (-lam) * Complex.exp (-lam * (u : ℂ)) := by
      filter_upwards [Ioi_mem_nhds hs] with u hu using hD u (mem_Ioi.mp hu)
    have hder : HasDerivAt (fun u : ℝ ↦ (-lam) * Complex.exp (-lam * (u : ℂ)))
        ((-lam) * ((-lam) * Complex.exp (-lam * (s : ℂ)))) s := by
      have hin : HasDerivAt (fun u : ℝ ↦ -lam * (u : ℂ)) (-lam) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-lam)
      exact (hin.cexp.const_mul (-lam)).congr_deriv (by ring)
    rw [hev.deriv_eq, hder.deriv, Complex.mittagLeffler_one_one, Real.rpow_one]
    ring
  have heval : fractionalSLOp (1 / 2) 0
      (fun s : ℝ ↦ ((s ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * (1 / 2 : ℝ) : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)
          (-lam * ((s ^ (2 * (1 / 2 : ℝ)) : ℝ) : ℂ))) t =
      lam * (((t ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * (1 / 2 : ℝ) : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)
          (-lam * ((t ^ (2 * (1 / 2 : ℝ)) : ℝ) : ℂ))) -
      lam * (((t ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2) : ℝ) : ℂ)) := by
    rw [fractionalSLOp_def, Pi.zero_apply, zero_mul, add_zero, caputoDeriv_def]
    have hcongr : riemannLiouvilleIntegral (1 - 1 / 2) 0
        (deriv (riemannLiouvilleDeriv (1 / 2) 0
          (fun u : ℝ ↦ ((u ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ) *
            Complex.mittagLeffler ((2 * (1 / 2 : ℝ) : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)
              (-lam * ((u ^ (2 * (1 / 2 : ℝ)) : ℝ) : ℂ))))) t =
        lam ^ 2 * riemannLiouvilleIntegral (1 / 2) 0
          (fun s : ℝ ↦ ((s ^ ((1 : ℝ) - 1) : ℝ) : ℂ) *
            Complex.mittagLeffler ((1 : ℝ) : ℂ) ((1 : ℝ) : ℂ)
              (-lam * ((s ^ (1 : ℝ) : ℝ) : ℂ))) t := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, riemannLiouvilleIntegral_def,
        riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [hD' s hs.1, sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul, Complex.real_smul,
        Complex.real_smul]
      ring
    rw [hcongr, Complex.riemannLiouvilleIntegral_rpow_mul_mittagLeffler (ν := 1 / 2) (α := 1)
      (β := 1) (-lam) (by norm_num) zero_lt_one zero_lt_one ht]
    have hshift := Complex.mittagLeffler_sub_inv_Gamma (α := 1) (by simp)
      ((1 / 2 : ℝ) : ℂ) (-lam * (t : ℂ))
    have harg : (1 : ℂ) + ((1 / 2 : ℝ) : ℂ) = ((1 + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg] at hshift
    have hpow : ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (t : ℂ) = ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add_one ht.ne',
        show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    have hG : Complex.Gamma ((1 / 2 : ℝ) : ℂ) = ((Real.Gamma (1 / 2) : ℝ) : ℂ) :=
      Complex.Gamma_ofReal (1 / 2)
    have hdiv : ((t ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2) : ℝ) : ℂ) =
        ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Complex.Gamma ((1 / 2 : ℝ) : ℂ))⁻¹ := by
      rw [Complex.ofReal_div, div_eq_mul_inv, hG]
    rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
      show (1 : ℝ) + 1 / 2 - 1 = 1 / 2 by norm_num, Real.rpow_one, Complex.ofReal_one, hdiv]
    linear_combination -lam * ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * hshift +
      lam ^ 2 * Complex.mittagLeffler 1 ((1 + 1 / 2 : ℝ) : ℂ) (-lam * (t : ℂ)) * hpow
  rw [heval]
  intro heq
  have hzero : lam * (((t ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2) : ℝ) : ℂ)) = 0 := by
    linear_combination -heq
  have hpos : (0 : ℝ) < t ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2) :=
    div_pos (Real.rpow_pos_of_pos ht _) (Real.Gamma_pos_of_pos (by norm_num))
  exact mul_ne_zero hlam (Complex.ofReal_ne_zero.mpr hpos.ne') hzero

/-- Equation (4.2) (`Lemma 4.2`, first step): for $0 < \alpha < 1$, $\lambda \in \mathbb{C}$,
and $t > 0$,
$\mathcal{D}_{0^+}^\alpha(s \mapsto s^\alpha E_{2\alpha, \alpha + 1}(-\lambda s^{2\alpha}))(t)
= E_{2\alpha, 1}(-\lambda t^{2\alpha})$. -/
theorem leftRLDeriv_fund2 {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (lam : ℂ) (ht : 0 < t) :
    leftRLDeriv 1 α 0
      (fun s : ℝ ↦ ((s ^ α : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
          (-lam * ((s ^ (2 * α) : ℝ) : ℂ))) t =
      Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1 (-lam * ((t ^ (2 * α) : ℝ) : ℂ)) := by
  have hev : riemannLiouvilleIntegral (1 - α) 0
      (fun s : ℝ ↦ ((s ^ α : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
          (-lam * ((s ^ (2 * α) : ℝ) : ℂ))) =ᶠ[𝓝 t]
      fun s : ℝ ↦ ((s ^ ((2 : ℝ) - 1) : ℝ) : ℂ) *
        Complex.prabhakar ((2 * α : ℝ) : ℂ) ((2 : ℝ) : ℂ) (1 : ℝ)
          (-lam * ((s ^ (2 * α) : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have h := leftRLIntegral_fund2 hα0 hα1 lam (mem_Ioi.mp hs)
    simpa [leftRLIntegral_def, Complex.prabhakar_one_gamma, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one] using h
  rw [leftRLDeriv_one_eq, riemannLiouvilleDeriv_def, hev.deriv_eq,
    (Complex.hasDerivAt_rpow_mul_prabhakar (by positivity : 0 < 2 * α) 2 1 (-lam) ht).deriv]
  simp [Complex.prabhakar_one_gamma, show (2 : ℝ) - 1 = 1 by norm_num]

/-- `Lemma 4.2`: for all $0 < \alpha < 1$, $\lambda \in \mathbb{C}$, and $t > 0$, the second
fundamental solution $y_2(t) = t^\alpha E_{2\alpha, \alpha + 1}(-\lambda t^{2\alpha})$ satisfies
$-{}^c\mathcal{D}_{0^+}^\alpha \mathcal{D}_{0^+}^\alpha y_2(t) = \lambda y_2(t)$. -/
theorem isFractionalSLSol_fund2 {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (lam : ℂ) (ht : 0 < t) :
    fractionalSLOp α 0
      (fun s : ℝ ↦ ((s ^ α : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
          (-lam * ((s ^ (2 * α) : ℝ) : ℂ))) t =
      lam * (((t ^ α : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
          (-lam * ((t ^ (2 * α) : ℝ) : ℂ))) := by
  have hD' : ∀ s > 0, deriv (riemannLiouvilleDeriv α 0
      (fun u : ℝ ↦ ((u ^ α : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
          (-lam * ((u ^ (2 * α) : ℝ) : ℂ)))) s =
      -lam * (((s ^ (2 * α - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α : ℝ) : ℂ)
          (-lam * ((s ^ (2 * α) : ℝ) : ℂ))) := fun s hs ↦ by
    have hev : riemannLiouvilleDeriv α 0
        (fun u : ℝ ↦ ((u ^ α : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
            (-lam * ((u ^ (2 * α) : ℝ) : ℂ))) =ᶠ[𝓝 s]
        fun u : ℝ ↦ Complex.mittagLefflerOne ((2 * α : ℝ) : ℂ)
          (-lam * ((u ^ (2 * α) : ℝ) : ℂ)) := by
      filter_upwards [Ioi_mem_nhds hs] with u hu
      have h := leftRLDeriv_fund2 hα0 hα1 lam (mem_Ioi.mp hu)
      rw [leftRLDeriv_one_eq] at h
      rw [Complex.mittagLefflerOne_def]
      exact h
    rw [hev.deriv_eq,
      (Complex.hasDerivAt_mittagLefflerOne_mul_rpow (by positivity : 0 < 2 * α) (-lam) hs).deriv]
    ring
  rw [fractionalSLOp_def, Pi.zero_apply, zero_mul, add_zero, caputoDeriv_def]
  have hcongr : riemannLiouvilleIntegral (1 - α) 0
      (deriv (riemannLiouvilleDeriv α 0
        (fun u : ℝ ↦ ((u ^ α : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
            (-lam * ((u ^ (2 * α) : ℝ) : ℂ))))) t =
      (-lam) * riemannLiouvilleIntegral (1 - α) 0
        (fun s : ℝ ↦ ((s ^ (2 * α - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α : ℝ) : ℂ)
            (-lam * ((s ^ (2 * α) : ℝ) : ℂ))) t := by
    rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [hD' s hs.1, Complex.real_smul, Complex.real_smul]
    ring
  rw [hcongr, Complex.riemannLiouvilleIntegral_rpow_mul_mittagLeffler (ν := 1 - α) (α := 2 * α)
    (β := 2 * α) (-lam) (by linarith) (by positivity) (by positivity) ht,
    show 2 * α + (1 - α) = α + 1 by ring, show α + 1 - 1 = α by ring]
  ring

/-! ### Mittag-Leffler Volterra Convolution Identities (`Lemma 4.3`, Eqs. (4.3)–(4.5)) -/

/-- Uniform bound on a two-parameter Mittag-Leffler factor on $[0, 1]$. -/
private lemma exists_norm_ml_bound_Icc {α : ℝ} (hα : 0 < α) (β lam : ℂ) :
    ∃ C > 0, ∀ u ∈ Icc (0 : ℝ) 1,
      ‖Complex.mittagLeffler ((2 * α : ℝ) : ℂ) β (-lam * ((u ^ (2 * α) : ℝ) : ℂ))‖ ≤ C := by
  have hcont : ContinuousOn (fun u : ℝ ↦
      Complex.mittagLeffler ((2 * α : ℝ) : ℂ) β (-lam * ((u ^ (2 * α) : ℝ) : ℂ))) (Icc 0 1) :=
    (Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ)) (by simpa using hα) β).continuous
      |>.comp_continuousOn (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by positivity))))
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  exact ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun u hu ↦ (hC₀ u hu).trans (le_max_left _ _)⟩

/-- General triangular Fubini identity for a Riemann-Liouville integral of a Mittag-Leffler
convolution on $(0, t)$ ($t \in (0, 1]$), yielding both `RiemannLiouvilleIntegrable` and the
exact closed-form convolution formula. -/
theorem leftRLIntegral_ml_conv {ν α β t : ℝ} (hν : 0 < ν) (hα : 0 < α) (hβ : 0 < β)
    (hνβ : 1 ≤ ν + β) (_ht0 : 0 < t) (ht1 : t ≤ 1) (lam : ℂ) {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioo 0 1)) :
    RiemannLiouvilleIntegrable ν 0
      (fun r : ℝ ↦ ∫ s in Ioo 0 r,
        (((r - s) ^ (β - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (β : ℂ)
            (-lam * (((r - s) ^ (2 * α) : ℝ) : ℂ)) * f s) t ∧
    leftRLIntegral ν 0
      (fun r : ℝ ↦ ∫ s in Ioo 0 r,
        (((r - s) ^ (β - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (β : ℂ)
            (-lam * (((r - s) ^ (2 * α) : ℝ) : ℂ)) * f s) t =
      ∫ s in Ioo 0 t,
        (((t - s) ^ (β + ν - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((β + ν : ℝ) : ℂ)
            (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ)) * f s := by
  have hGν : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hGβν : 0 < Real.Gamma (β + ν) := Real.Gamma_pos_of_pos (by linarith)
  obtain ⟨C, hC, hC_bd⟩ := exists_norm_ml_bound_Icc hα (β : ℂ) lam
  let μ : Measure ℝ := volume.restrict (Ioo 0 t)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  let ψ (r s : ℝ) : ℂ :=
    (((t - r) ^ (ν - 1) / Real.Gamma ν : ℝ) : ℂ) *
      ((((r - s) ^ (β - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (β : ℂ)
          (-lam * (((r - s) ^ (2 * α) : ℝ) : ℂ)))
  let K : ℝ × ℝ → ℂ := S.indicator fun p ↦ ψ p.1 p.2 * f p.2
  have hsub : Ioo 0 t ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right ht1
  have hres_left {s : ℝ} (hs : s ∈ Ioo 0 t) :
      μ.restrict (Ioo s t) = volume.restrict (Ioo s t) :=
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le)
  have hml_cont : Continuous (fun p : ℝ × ℝ ↦
      Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (β : ℂ)
        (-lam * ((((p.1 - p.2) ^ (2 * α) : ℝ) : ℂ)))) :=
    (Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
      (by simpa using hα) _).continuous.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_fst.sub continuous_snd).rpow_const fun _ ↦ Or.inr (by positivity))))
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
    refine AEStronglyMeasurable.indicator ?_ (isOpen_lt continuous_snd continuous_fst).measurableSet
    have hψ_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ψ p.1 p.2) (μ.prod μ) :=
      ((Complex.continuous_ofReal.measurable.comp
        (((measurable_const.sub measurable_fst).pow_const _).div_const _)).mul
        ((Complex.continuous_ofReal.measurable.comp
          ((measurable_fst.sub measurable_snd).pow_const _)).mul
          hml_cont.measurable)).aestronglyMeasurable
    exact hψ_meas.mul ((hf.mono_set hsub).1.comp_snd)
  have hK_meas_s : ∀ s : ℝ, AEStronglyMeasurable (fun r : ℝ ↦ K (r, s)) μ := fun s ↦ by
    refine AEStronglyMeasurable.indicator ?_ (isOpen_Ioi (a := s)).measurableSet
    have hm : Measurable (fun r : ℝ ↦ ψ r s * f s) :=
      (((Complex.continuous_ofReal.measurable.comp
        (((measurable_const.sub measurable_id).pow_const _).div_const _)).mul
        ((Complex.continuous_ofReal.measurable.comp
          ((measurable_id.sub measurable_const).pow_const _)).mul
          (hml_cont.measurable.comp (measurable_id.prodMk measurable_const)))).mul
        measurable_const)
    exact hm.aestronglyMeasurable
  have hinner : ∀ s ∈ Ioo 0 t,
      (∫ r in Ioo s t, ψ r s) =
        (((t - s) ^ (β + ν - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((β + ν : ℝ) : ℂ)
            (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ)) := fun s hs ↦ by
    have hshift : (∫ r in Ioo s t, ψ r s) =
        riemannLiouvilleIntegral ν 0
          (fun u : ℝ ↦ ((u ^ (β - 1) : ℝ) : ℂ) *
            Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (β : ℂ)
              (-lam * ((u ^ (2 * α) : ℝ) : ℂ))) (t - s) := by
      rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le,
        ← intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2.le)]
      have hcomp := intervalIntegral.integral_comp_add_right
        (a := 0) (b := t - s) (fun r : ℝ ↦ ψ r s) s
      simpa [ψ, zero_add, sub_add_cancel, sub_sub, add_comm s, Complex.real_smul] using hcomp.symm
    rw [hshift, Complex.riemannLiouvilleIntegral_rpow_mul_mittagLeffler (-lam) hν (by positivity)
      hβ (sub_pos.mpr hs.2)]
  have hK_s : ∀ s ∈ Ioo 0 t, ∀ r ∈ Ioo 0 t,
      K (r, s) = (Ioo s t).indicator (fun r ↦ ψ r s * f s) r := fun s _ r hr ↦ by
    by_cases hsr : s < r <;> simp [K, S, hsr, indicator_of_mem, hr.2]
  have hnorm_inner : ∀ s ∈ Ioo 0 t,
      IntegrableOn (fun r : ℝ ↦ (t - r) ^ (ν - 1) / Real.Gamma ν * (r - s) ^ (β - 1)) (Ioo s t) ∧
      (∫ r in Ioo s t, (t - r) ^ (ν - 1) / Real.Gamma ν * (r - s) ^ (β - 1)) =
        Real.Gamma β / Real.Gamma (β + ν) * (t - s) ^ (β + ν - 1) := fun s hs ↦ by
    have hbase := riemannLiouvilleIntegrable_sub_rpow hν (by linarith : -1 < β - 1) s t
    have hval := riemannLiouvilleIntegral_sub_rpow hν (by linarith : -1 < β - 1) hs.2
    rw [riemannLiouvilleIntegrable_iff] at hbase
    rw [riemannLiouvilleIntegral_def] at hval
    refine ⟨by simpa [smul_eq_mul] using hbase, ?_⟩
    simpa [smul_eq_mul, show β - 1 + 1 = β by ring, show ν + (β - 1) + 1 = β + ν by ring,
      show ν + (β - 1) = β + ν - 1 by ring] using hval
  have hK_le : ∀ s ∈ Ioo 0 t, ∀ r ∈ Ioo 0 t, ‖K (r, s)‖ ≤ (Ioo s t).indicator
      (fun r ↦ C * ‖f s‖ * ((t - r) ^ (ν - 1) / Real.Gamma ν * (r - s) ^ (β - 1))) r := by
    intro s hs r hr
    rw [hK_s s hs r hr]
    by_cases hmem : r ∈ Ioo s t
    · rw [indicator_of_mem hmem, indicator_of_mem hmem]
      have hts : r - s ∈ Icc (0 : ℝ) 1 := ⟨(sub_pos.mpr hmem.1).le, by linarith [hmem.2, hs.1]⟩
      have h1 : 0 ≤ (t - r) ^ (ν - 1) / Real.Gamma ν :=
        div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hmem.2.le) _) hGν.le
      have h2 : 0 ≤ (r - s) ^ (β - 1) := Real.rpow_nonneg (sub_nonneg.mpr hmem.1.le) _
      dsimp only [ψ]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
      have hml := hC_bd (r - s) hts
      calc (t - r) ^ (ν - 1) / Real.Gamma ν * ((r - s) ^ (β - 1) *
            ‖Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (β : ℂ)
              (-lam * (((r - s) ^ (2 * α) : ℝ) : ℂ))‖) * ‖f s‖
          ≤ (t - r) ^ (ν - 1) / Real.Gamma ν * ((r - s) ^ (β - 1) * C) * ‖f s‖ := by gcongr
        _ = C * ‖f s‖ * ((t - r) ^ (ν - 1) / Real.Gamma ν * (r - s) ^ (β - 1)) := by ring
    · simp [hmem]
  have hdom_int : ∀ s ∈ Ioo 0 t, Integrable (fun r : ℝ ↦ (Ioo s t).indicator
      (fun r ↦ C * ‖f s‖ * ((t - r) ^ (ν - 1) / Real.Gamma ν * (r - s) ^ (β - 1))) r) μ := by
    intro s hs
    rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn, hres_left hs]
    exact (hnorm_inner s hs).1.const_mul (C * ‖f s‖)
  have hK_swap : Integrable (fun p : ℝ × ℝ ↦ K p.swap) (μ.prod μ) := by
    rw [integrable_prod_iff hK_meas.prod_swap]
    refine ⟨?_, ((hf.mono_set hsub).norm.const_mul
        (C * (Real.Gamma β / Real.Gamma (β + ν)))).mono'
      hK_meas.prod_swap.norm.integral_prod_right' ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (hdom_int s hs).mono' (hK_meas_s s)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using hK_le s hs r hr)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hK_int_s : Integrable (fun r ↦ ‖K (r, s)‖) μ :=
        ((hdom_int s hs).mono' (hK_meas_s s)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using hK_le s hs r hr))
          |>.norm
      have hae : ∫ r, ‖K (r, s)‖ ∂μ ≤ ∫ r, (Ioo s t).indicator
          (fun r ↦ C * ‖f s‖ * ((t - r) ^ (ν - 1) / Real.Gamma ν * (r - s) ^ (β - 1))) r ∂μ :=
        integral_mono_ae hK_int_s (hdom_int s hs)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using hK_le s hs r hr)
      dsimp only [Prod.swap]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine hae.trans ?_
      rw [integral_indicator measurableSet_Ioo, hres_left hs, integral_const_mul,
        (hnorm_inner s hs).2]
      have hts_le : (t - s) ^ (β + ν - 1) ≤ 1 :=
        Real.rpow_le_one (sub_nonneg.mpr hs.2.le) (by linarith [hs.1, ht1]) (by linarith)
      calc C * ‖f s‖ * (Real.Gamma β / Real.Gamma (β + ν) * (t - s) ^ (β + ν - 1))
          ≤ C * ‖f s‖ * (Real.Gamma β / Real.Gamma (β + ν) * 1) := by gcongr
        _ = C * (Real.Gamma β / Real.Gamma (β + ν)) * ‖f s‖ := by ring
  have hslice : ∀ r ∈ Ioo 0 t,
      ((t - r) ^ (ν - 1) / Real.Gamma ν) •
        (∫ s in Ioo 0 r, (((r - s) ^ (β - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (β : ℂ)
            (-lam * (((r - s) ^ (2 * α) : ℝ) : ℂ)) * f s) =
      ∫ s, K (r, s) ∂μ := fun r hr ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun s hs ↦ show K (r, s) = (Ioo 0 r).indicator
        (fun s ↦ (((t - r) ^ (ν - 1) / Real.Gamma ν : ℝ) : ℂ) *
          ((((r - s) ^ (β - 1) : ℝ) : ℂ) *
            Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (β : ℂ)
              (-lam * (((r - s) ^ (2 * α) : ℝ) : ℂ)) * f s)) s by
          by_cases hsr : s < r
          · simp [K, S, ψ, hsr, hs.1, mul_assoc]
          · simp [K, S, hsr]),
      integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hr.2.le),
      integral_const_mul, Complex.real_smul]
  refine ⟨?_, ?_⟩
  · rw [riemannLiouvilleIntegrable_iff]
    refine hK_swap.swap.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (hslice r hr).symm
  · have hlhs : leftRLIntegral ν 0
        (fun r : ℝ ↦ ∫ s in Ioo 0 r,
          (((r - s) ^ (β - 1) : ℝ) : ℂ) *
            Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (β : ℂ)
              (-lam * (((r - s) ^ (2 * α) : ℝ) : ℂ)) * f s) t =
        ∫ r, (∫ s, K (r, s) ∂μ) ∂μ := by
      rw [leftRLIntegral_def, riemannLiouvilleIntegral_def]
      exact setIntegral_congr_fun measurableSet_Ioo hslice
    rw [hlhs, integral_integral_swap (f := fun r s ↦ K (r, s)) hK_swap.swap]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [setIntegral_congr_fun measurableSet_Ioo (hK_s s hs), integral_indicator measurableSet_Ioo,
      hres_left hs, integral_mul_const, hinner s hs]

/-- Equation (4.3) (`Lemma 4.3`, first fractional integral): for $1/2 < \alpha < 1$,
$\lambda \in \mathbb{C}$, $f \in L^1(0, 1)$, and $t \in (0, 1]$,
$$\mathcal{I}_{0^+}^{1 - \alpha}\left(r \mapsto \int_0^r K_\alpha(r - s; \lambda) f(s)\,ds\right)(t)
= \int_0^t (t - s)^\alpha E_{2\alpha, \alpha + 1}(-\lambda (t - s)^{2\alpha}) f(s)\,ds.$$ -/
theorem leftRLIntegral_volterraConv {α t : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (lam : ℂ) {f : ℝ → ℂ} (hf : IntegrableOn f (Ioo 0 1)) :
    leftRLIntegral (1 - α) 0 (volterraConv α lam f) t =
      ∫ s in Ioo 0 t,
        (((t - s) ^ α : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
            (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ)) * f s := by
  have h := (leftRLIntegral_ml_conv (ν := 1 - α) (α := α) (β := 2 * α) (by linarith) (by linarith)
    (by linarith) (by linarith) ht0 ht1 lam hf).2
  have hfun : volterraConv α lam f = fun r : ℝ ↦ ∫ s in Ioo 0 r,
      (((r - s) ^ (2 * α - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α : ℝ) : ℂ)
          (-lam * (((r - s) ^ (2 * α) : ℝ) : ℂ)) * f s :=
    funext fun r ↦ by simp [volterraConv_def, volterraKernel_def]
  rw [hfun]
  simpa [show 2 * α + (1 - α) = α + 1 by ring, show α + 1 - 1 = α by ring] using h

/-- First-derivative kernel convolution
$W(t) = \int_0^t (t - s)^{\alpha - 1} E_{2\alpha, \alpha}(-\lambda (t - s)^{2\alpha}) f(s)\,ds$
appearing in Equation (4.4). -/
noncomputable def volterraConvStep1 (α : ℝ) (lam : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in Ioo 0 t,
    (((t - s) ^ (α - 1) : ℝ) : ℂ) *
      Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (α : ℂ)
        (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ)) * f s

/-- Definitional unfolding of `volterraConvStep1`. -/
lemma volterraConvStep1_def (α : ℝ) (lam : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    volterraConvStep1 α lam f t =
      ∫ s in Ioo 0 t,
        (((t - s) ^ (α - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (α : ℂ)
            (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ)) * f s := by
  rw [volterraConvStep1]

/-- Integral identity $\int_0^t W(r)\,dr = \int_0^t (t - s)^\alpha
E_{2\alpha, \alpha + 1}(-\lambda (t - s)^{2\alpha}) f(s)\,ds$ for all $f \in L^1(0, 1)$. -/
theorem integral_volterraConvStep1_eq {α t : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (lam : ℂ) {f : ℝ → ℂ} (hf : IntegrableOn f (Ioo 0 1)) :
    (∫ r in (0 : ℝ)..t, volterraConvStep1 α lam f r) =
      ∫ s in Ioo 0 t,
        (((t - s) ^ α : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
            (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ)) * f s := by
  have h := (leftRLIntegral_ml_conv (ν := 1) (α := α) (β := α) zero_lt_one (by linarith)
    (by linarith) (by linarith) ht0 ht1 lam hf).2
  have hfun : volterraConvStep1 α lam f = fun r : ℝ ↦ ∫ s in Ioo 0 r,
      (((r - s) ^ (α - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (α : ℂ)
          (-lam * (((r - s) ^ (2 * α) : ℝ) : ℂ)) * f s :=
    funext fun r ↦ volterraConvStep1_def α lam f r
  rw [hfun]
  rw [leftRLIntegral_def, riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht0.le] at h
  simpa [show α + 1 - 1 = α by ring] using h

/-- Integrability on $(0, 1)$ of a weakly singular Mittag-Leffler convolution for $\beta > 0$
and $f \in L^1(0, 1)$. -/
private lemma integrableOn_ml_conv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (lam : ℂ) {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioo 0 1)) :
    IntegrableOn (fun r : ℝ ↦ ∫ s in Ioo 0 r,
      (((r - s) ^ (β - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (β : ℂ)
          (-lam * (((r - s) ^ (2 * α) : ℝ) : ℂ)) * f s) (Ioo 0 1) := by
  obtain ⟨C, hC, hC_bd⟩ := exists_norm_ml_bound_Icc hα (β : ℂ) lam
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  let K : ℝ × ℝ → ℂ := S.indicator fun p ↦
    (((p.1 - p.2) ^ (β - 1) : ℝ) : ℂ) *
      Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (β : ℂ)
        (-lam * (((p.1 - p.2) ^ (2 * α) : ℝ) : ℂ)) * f p.2
  have hml : Continuous (fun p : ℝ × ℝ ↦
      Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (β : ℂ)
        (-lam * ((((p.1 - p.2) ^ (2 * α) : ℝ) : ℂ)))) :=
    (Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
      (by simpa using hα) _).continuous.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_fst.sub continuous_snd).rpow_const fun _ ↦ Or.inr (by positivity))))
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
    refine AEStronglyMeasurable.indicator ?_ (isOpen_lt continuous_snd continuous_fst).measurableSet
    exact ((Complex.continuous_ofReal.measurable.comp
      ((measurable_fst.sub measurable_snd).pow_const _)).mul
      hml.measurable).aestronglyMeasurable.mul hf.1.comp_snd
  have hK_meas_s : ∀ s : ℝ, AEStronglyMeasurable (fun r : ℝ ↦ K (r, s)) μ := fun s ↦ by
    refine AEStronglyMeasurable.indicator ?_ (isOpen_Ioi (a := s)).measurableSet
    have hm : Measurable (fun r : ℝ ↦ (((r - s) ^ (β - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (β : ℂ)
          (-lam * (((r - s) ^ (2 * α) : ℝ) : ℂ)) * f s) :=
      (((Complex.continuous_ofReal.measurable.comp
        ((measurable_id.sub measurable_const).pow_const _)).mul
        (hml.measurable.comp (measurable_id.prodMk measurable_const))).mul measurable_const)
    exact hm.aestronglyMeasurable
  have hK_le : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) 1,
      ‖K (r, s)‖ ≤ (Ioo s 1).indicator (fun r ↦ C * ‖f s‖ * (r - s) ^ (β - 1)) r := by
    intro s hs r hr
    dsimp only [K]
    by_cases hsr : s < r
    · have hmem : r ∈ Ioo s 1 := ⟨hsr, hr.2⟩
      rw [indicator_of_mem hsr, indicator_of_mem hmem, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hsr.le) _)]
      have hml_s := hC_bd (r - s) ⟨(sub_pos.mpr hsr).le, by linarith [hr.2, hs.1]⟩
      calc (r - s) ^ (β - 1) * _ * ‖f s‖
          ≤ (r - s) ^ (β - 1) * C * ‖f s‖ := by gcongr
        _ = C * ‖f s‖ * (r - s) ^ (β - 1) := by ring
    · have hmem : r ∉ Ioo s 1 := fun h ↦ hsr h.1
      rw [indicator_of_notMem hsr, indicator_of_notMem hmem, norm_zero]
  have hdom_int : ∀ s ∈ Ioo (0 : ℝ) 1,
      Integrable (fun r : ℝ ↦ (Ioo s 1).indicator (fun r ↦ C * ‖f s‖ * (r - s) ^ (β - 1)) r) μ := by
    intro s hs
    have hres : μ.restrict (Ioo s 1) = volume.restrict (Ioo s 1) :=
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le)
    have hrpow : IntegrableOn (fun r : ℝ ↦ (r - s) ^ (β - 1)) (Ioo s 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mp (by
        simpa [sub_self, sub_add_cancel] using
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < β - 1)
            (a := 0) (b := 1 - s)).comp_sub_right s)
    rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn, hres]
    exact hrpow.const_mul (C * ‖f s‖)
  have hK_swap : Integrable (fun p : ℝ × ℝ ↦ K p.swap) (μ.prod μ) := by
    rw [integrable_prod_iff hK_meas.prod_swap]
    refine ⟨?_, (hf.norm.const_mul (C / β)).mono' hK_meas.prod_swap.norm.integral_prod_right' ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (hdom_int s hs).mono' (hK_meas_s s)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using hK_le s hs r hr)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hres : μ.restrict (Ioo s 1) = volume.restrict (Ioo s 1) :=
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le)
      have hK_s : Integrable (fun r ↦ ‖K (r, s)‖) μ :=
        ((hdom_int s hs).mono' (hK_meas_s s)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using hK_le s hs r hr))
          |>.norm
      have hle : ∫ r, ‖K (r, s)‖ ∂μ ≤
          ∫ r, (Ioo s 1).indicator (fun r ↦ C * ‖f s‖ * (r - s) ^ (β - 1)) r ∂μ :=
        integral_mono_ae hK_s (hdom_int s hs)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using hK_le s hs r hr)
      dsimp only [Prod.swap]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine hle.trans ?_
      rw [integral_indicator measurableSet_Ioo, hres, integral_const_mul,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le]
      have hint := intervalIntegral.integral_comp_sub_right
        (fun u : ℝ ↦ u ^ (β - 1)) s (a := s) (b := 1)
      rw [sub_self, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
        Real.zero_rpow hβ.ne', sub_zero] at hint
      rw [hint]
      have h1s : (1 - s) ^ β ≤ 1 :=
        Real.rpow_le_one (sub_nonneg.mpr hs.2.le) (by linarith [hs.1]) hβ.le
      calc C * ‖f s‖ * ((1 - s) ^ β / β) ≤ C * ‖f s‖ * (1 / β) := by gcongr
        _ = C / β * ‖f s‖ := by ring
  refine hK_swap.swap.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  dsimp only [Prod.swap, Function.comp_def]
  symm
  rw [← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hr.2.le),
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  by_cases hsr : s < r
  · simp [K, S, hsr, show s ∈ Ioo 0 r from ⟨hs.1, hsr⟩]
  · simp [K, S, hsr, show s ∉ Ioo 0 r from fun h ↦ hsr h.2]

/-- Integrability of `volterraConvStep1 α lam f` on $(0, 1)$ for any $f \in L^1(0, 1)$. -/
theorem integrableOn_volterraConvStep1 {α : ℝ} (hα_lo : 1 / 2 < α) (lam : ℂ) {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioo 0 1)) :
    IntegrableOn (volterraConvStep1 α lam f) (Ioo 0 1) :=
  integrableOn_ml_conv (by linarith : 0 < α) (by linarith : 0 < α) lam hf

/-- Continuity on $[0, 1]$ of the Volterra convolution `volterraConv α lam f` for any
$f \in L^1(0, 1)$ and $1/2 < \alpha$. -/
theorem continuousOn_volterraConv {α : ℝ} (hα_lo : 1 / 2 < α) (lam : ℂ) {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioo 0 1)) :
    ContinuousOn (volterraConv α lam f) (Icc 0 1) := by
  obtain ⟨C, hC, hC_bd⟩ := exists_norm_ml_bound_Icc (by linarith : 0 < α) ((2 * α : ℝ) : ℂ) lam
  have hK_bd : ∀ u ∈ Icc (0 : ℝ) 1, ‖volterraKernel α lam u‖ ≤ C := fun u hu ↦ by
    rw [volterraKernel_def, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hu.1 _)]
    calc u ^ (2 * α - 1) * _ ≤ 1 * C :=
          mul_le_mul (Real.rpow_le_one hu.1 hu.2 (by linarith)) (hC_bd u hu) (norm_nonneg _)
            zero_le_one
      _ = C := one_mul _
  intro x₀ hx₀
  let G : ℝ → ℝ → ℂ := fun x s ↦
    (Ioo 0 x).indicator (fun s ↦ volterraKernel α lam (x - s) * f s) s
  have hG_eq : ∀ x ∈ Icc (0 : ℝ) 1, volterraConv α lam f x = ∫ s in Ioo (0 : ℝ) 1, G x s :=
    fun x hx ↦ by
      rw [volterraConv_def, ← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hx.2),
        ← integral_indicator measurableSet_Ioo]
  have hlim : Tendsto (fun x ↦ ∫ s in Ioo (0 : ℝ) 1, G x s) (𝓝[Icc 0 1] x₀)
      (𝓝 (∫ s in Ioo (0 : ℝ) 1, G x₀ s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun s : ℝ ↦ C * ‖f s‖)
      ?_ ?_ (hf.norm.const_mul C) ?_
    · refine Eventually.of_forall fun x ↦ AEStronglyMeasurable.indicator ?_ measurableSet_Ioo
      have hk_c : ContinuousOn (fun s ↦ volterraKernel α lam (x - s)) (Ioo 0 1) :=
        (Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_const.sub continuousOn_id).rpow_const
            fun _ _ ↦ Or.inr (by linarith))).mul
          ((Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
            (by simp; linarith) _).continuous.comp_continuousOn
            (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
              ((continuousOn_const.sub continuousOn_id).rpow_const
                fun _ _ ↦ Or.inr (by linarith)))))
      exact (hk_c.aestronglyMeasurable measurableSet_Ioo).mul hf.1
    · refine eventually_nhdsWithin_of_forall fun x hx ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      dsimp only [G]
      by_cases hmem : s ∈ Ioo 0 x
      · rw [indicator_of_mem hmem, norm_mul]
        exact mul_le_mul_of_nonneg_right
          (hK_bd (x - s) ⟨(sub_pos.mpr hmem.2).le, by linarith [hx.2, hs.1]⟩) (norm_nonneg _)
      · rw [indicator_of_notMem hmem, norm_zero]; positivity
    · have hne_ae : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), s ≠ x₀ := by
        rw [ae_iff]
        have hsub : {s : ℝ | ¬ s ≠ x₀} ⊆ {x₀} := fun s hs ↦ not_not.mp hs
        exact measure_mono_null hsub (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hne_ae] with s hs hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hev : ∀ᶠ x in 𝓝[Icc 0 1] x₀, G x s = volterraKernel α lam (x - s) * f s := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with x hx
          exact indicator_of_mem (show s ∈ Ioo 0 x from ⟨hs.1, mem_Ioi.mp hx⟩) _
        have hc : ContinuousAt (fun x ↦ volterraKernel α lam (x - s) * f s) x₀ :=
          ((Complex.continuous_ofReal.continuousAt.comp
            ((continuousAt_id.sub continuousAt_const).rpow_const (Or.inr (by linarith)))).mul
            ((Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
              (by simp; linarith) _).continuous.continuousAt.comp
              (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
                ((continuousAt_id.sub continuousAt_const).rpow_const
                  (Or.inr (by linarith))))))).mul continuousAt_const
        simpa only [G, indicator_of_mem (show s ∈ Ioo 0 x₀ from ⟨hs.1, hlt⟩)] using
          (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.symm)
      · have hev : ∀ᶠ x in 𝓝[Icc 0 1] x₀, G x s = 0 := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgt)] with x hx
          exact indicator_of_notMem
            (show s ∉ Ioo 0 x from fun h ↦ (not_lt.mpr (mem_Iio.mp hx).le) h.2) _
        simpa only [G, indicator_of_notMem (show s ∉ Ioo 0 x₀ from fun h ↦ hgt.not_gt h.2)]
          using tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  rw [ContinuousWithinAt, hG_eq x₀ hx₀]
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hG_eq x hx).symm)

/-- Continuity on $[0, 1]$ of `volterraConvStep1 α lam f` for bounded measurable $f$. -/
theorem continuousOn_volterraConvStep1 {α M : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hM : 0 ≤ M) (lam : ℂ) {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 1)))
    (hf_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖f s‖ ≤ M) :
    ContinuousOn (volterraConvStep1 α lam f) (Icc 0 1) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨C, hC, hC_bd⟩ := exists_norm_ml_bound_Icc hα0 (α : ℂ) lam
  let E : ℝ → ℂ := fun u ↦
    Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (α : ℂ) (-lam * ((u ^ (2 * α) : ℝ) : ℂ))
  have hE_uc : UniformContinuousOn E (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous <|
      (Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
        (by simpa using hα0) _).continuous.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by positivity))))
  have hstep : ∀ {r₁ r₂ ε : ℝ}, r₁ ∈ Icc (0 : ℝ) 1 → r₂ ∈ Icc (0 : ℝ) 1 → r₁ ≤ r₂ → 0 ≤ ε →
      (∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |u₁ - u₂| ≤ r₂ - r₁ → ‖E u₁ - E u₂‖ ≤ ε) →
      ‖volterraConvStep1 α lam f r₂ - volterraConvStep1 α lam f r₁‖ ≤
        M * (2 * C / α * (r₂ - r₁) ^ α + ε / α) := by
    intro r₁ r₂ ε hr₁ hr₂ hle hε hE_lip
    have hint : ∀ r ∈ Icc (0 : ℝ) 1, IntegrableOn
        (fun s : ℝ ↦ (((r - s) ^ (α - 1) : ℝ) : ℂ) * E (r - s) * f s) (Ioo 0 r) := fun r hr ↦ by
      have hsub : Ioo 0 r ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hr.2
      have hrpow := Real.integrableOn_sub_rpow_Ioo hα0 r
      refine (hrpow.const_mul (C * M)).mono' ?_ ?_
      · have hk_cont : ContinuousOn (fun s : ℝ ↦ (((r - s) ^ (α - 1) : ℝ) : ℂ) * E (r - s))
            (Ioo 0 r) :=
          (Complex.continuous_ofReal.comp_continuousOn
            ((continuousOn_const.sub continuousOn_id).rpow_const fun s (hs : s ∈ Ioo 0 r) ↦
              Or.inl (sub_pos.mpr hs.2).ne')).mul
            (hE_uc.continuousOn.comp (continuousOn_const.sub continuousOn_id)
              fun s hs ↦ ⟨(sub_pos.mpr hs.2).le, by linarith [hr.2, hs.1]⟩)
        exact (hk_cont.aestronglyMeasurable measurableSet_Ioo).mul
          (hf_meas.mono_measure (Measure.restrict_mono hsub le_rfl))
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hpow_nn : 0 ≤ (r - s) ^ (α - 1) := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpow_nn]
        have hE_s := hC_bd (r - s) ⟨(sub_pos.mpr hs.2).le, by linarith [hr.2, hs.1]⟩
        have hf_s := hf_bdd s (hsub hs)
        calc (r - s) ^ (α - 1) * ‖E (r - s)‖ * ‖f s‖ ≤ (r - s) ^ (α - 1) * C * M := by gcongr
          _ = C * M * (r - s) ^ (α - 1) := by ring
    have hsplit_r2 : volterraConvStep1 α lam f r₂ =
        (∫ s in Ioo 0 r₁, (((r₂ - s) ^ (α - 1) : ℝ) : ℂ) * E (r₂ - s) * f s) +
        (∫ s in Ioo r₁ r₂, (((r₂ - s) ^ (α - 1) : ℝ) : ℂ) * E (r₂ - s) * f s) := by
      dsimp only [volterraConvStep1]
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr₂.1,
        ← intervalIntegral.integral_of_le hr₁.1, ← intervalIntegral.integral_of_le hle]
      have hii := (intervalIntegrable_iff_integrableOn_Ioo_of_le hr₂.1).mpr (hint r₂ hr₂)
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hii.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hr₂.1]; exact ⟨hr₁.1, hle⟩)))
        (hii.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hr₂.1]; exact ⟨hr₁.1, hle⟩)))).symm
    have hsub_eq : volterraConvStep1 α lam f r₂ - volterraConvStep1 α lam f r₁ =
        (∫ s in Ioo 0 r₁, ((((r₂ - s) ^ (α - 1) : ℝ) : ℂ) * E (r₂ - s) -
          (((r₁ - s) ^ (α - 1) : ℝ) : ℂ) * E (r₁ - s)) * f s) +
        (∫ s in Ioo r₁ r₂, (((r₂ - s) ^ (α - 1) : ℝ) : ℂ) * E (r₂ - s) * f s) := by
      rw [hsplit_r2, add_sub_right_comm]
      congr 1
      dsimp only [volterraConvStep1]
      rw [← integral_sub ((hint r₂ hr₂).mono_set (Ioo_subset_Ioo_right hle)) (hint r₁ hr₁)]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
    rw [hsub_eq]
    have htail : ‖∫ s in Ioo r₁ r₂, (((r₂ - s) ^ (α - 1) : ℝ) : ℂ) * E (r₂ - s) * f s‖ ≤
        C * M * ((r₂ - r₁) ^ α / α) := by
      have hrpow_tail : IntegrableOn (fun s : ℝ ↦ (r₂ - s) ^ (α - 1)) (Ioo r₁ r₂) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mp (by
          simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow'
            (by linarith : -1 < α - 1) (a := 0) (b := r₂ - r₁)).comp_sub_left r₂).symm)
      have h1 : ‖∫ s in Ioo r₁ r₂, (((r₂ - s) ^ (α - 1) : ℝ) : ℂ) * E (r₂ - s) * f s‖ ≤
          ∫ s in Ioo r₁ r₂, C * M * (r₂ - s) ^ (α - 1) := by
        refine norm_integral_le_of_norm_le (hrpow_tail.const_mul (C * M)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hpow_nn : 0 ≤ (r₂ - s) ^ (α - 1) := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpow_nn]
        have hE_s := hC_bd (r₂ - s) ⟨(sub_pos.mpr hs.2).le, by linarith [hr₂.2, hr₁.1, hs.1]⟩
        have hf_s := hf_bdd s ⟨lt_of_le_of_lt hr₁.1 hs.1, lt_of_lt_of_le hs.2 hr₂.2⟩
        calc (r₂ - s) ^ (α - 1) * ‖E (r₂ - s)‖ * ‖f s‖ ≤ (r₂ - s) ^ (α - 1) * C * M := by gcongr
          _ = C * M * (r₂ - s) ^ (α - 1) := by ring
      have heval : (∫ s in Ioo r₁ r₂, (r₂ - s) ^ (α - 1)) = (r₂ - r₁) ^ α / α := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
          intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (α - 1)) r₂, sub_self,
          integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα0.ne', sub_zero]
      rwa [integral_const_mul, heval] at h1
    have hhead : ‖∫ s in Ioo 0 r₁, ((((r₂ - s) ^ (α - 1) : ℝ) : ℂ) * E (r₂ - s) -
          (((r₁ - s) ^ (α - 1) : ℝ) : ℂ) * E (r₁ - s)) * f s‖ ≤
        M * (C / α * (r₂ - r₁) ^ α + ε / α) := by
      have hi1 := Real.integrableOn_sub_rpow_Ioo hα0 r₁
      have hi2 : IntegrableOn (fun s : ℝ ↦ (r₂ - s) ^ (α - 1)) (Ioo 0 r₁) :=
        (Real.integrableOn_sub_rpow_Ioo hα0 r₂).mono_set (Ioo_subset_Ioo_right hle)
      have hdom : IntegrableOn (fun s : ℝ ↦
          M * (C * ((r₁ - s) ^ (α - 1) - (r₂ - s) ^ (α - 1)) + ε * (r₁ - s) ^ (α - 1)))
          (Ioo 0 r₁) := (((hi1.sub hi2).const_mul C).add (hi1.const_mul ε)).const_mul M
      have h1 : ‖∫ s in Ioo 0 r₁, ((((r₂ - s) ^ (α - 1) : ℝ) : ℂ) * E (r₂ - s) -
            (((r₁ - s) ^ (α - 1) : ℝ) : ℂ) * E (r₁ - s)) * f s‖ ≤
          ∫ s in Ioo 0 r₁, M * (C * ((r₁ - s) ^ (α - 1) - (r₂ - s) ^ (α - 1)) +
            ε * (r₁ - s) ^ (α - 1)) := by
        refine norm_integral_le_of_norm_le hdom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hdecomp : (((r₂ - s) ^ (α - 1) : ℝ) : ℂ) * E (r₂ - s) -
            (((r₁ - s) ^ (α - 1) : ℝ) : ℂ) * E (r₁ - s) =
            ((((r₂ - s) ^ (α - 1) - (r₁ - s) ^ (α - 1) : ℝ) : ℂ) * E (r₂ - s)) +
            (((r₁ - s) ^ (α - 1) : ℝ) : ℂ) * (E (r₂ - s) - E (r₁ - s)) := by
          push_cast; ring
        rw [norm_mul, hdecomp]
        have hdec : (r₂ - s) ^ (α - 1) ≤ (r₁ - s) ^ (α - 1) :=
          Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2) (by linarith) (by linarith)
        have h1a : ‖((((r₂ - s) ^ (α - 1) - (r₁ - s) ^ (α - 1) : ℝ) : ℂ) * E (r₂ - s))‖ ≤
            C * ((r₁ - s) ^ (α - 1) - (r₂ - s) ^ (α - 1)) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hdec),
            neg_sub]
          have hE_s := hC_bd (r₂ - s) ⟨by linarith [hs.2, hle], by linarith [hr₂.2, hs.1]⟩
          calc ((r₁ - s) ^ (α - 1) - (r₂ - s) ^ (α - 1)) * ‖E (r₂ - s)‖
              ≤ ((r₁ - s) ^ (α - 1) - (r₂ - s) ^ (α - 1)) * C := by gcongr
            _ = C * ((r₁ - s) ^ (α - 1) - (r₂ - s) ^ (α - 1)) := mul_comm _ _
        have h1b : ‖(((r₁ - s) ^ (α - 1) : ℝ) : ℂ) * (E (r₂ - s) - E (r₁ - s))‖ ≤
            ε * (r₁ - s) ^ (α - 1) := by
          have hpow_nn : 0 ≤ (r₁ - s) ^ (α - 1) := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpow_nn]
          have hE_d : ‖E (r₂ - s) - E (r₁ - s)‖ ≤ ε :=
            hE_lip (r₂ - s) ⟨by linarith [hs.2, hle], by linarith [hr₂.2, hs.1]⟩
              (r₁ - s) ⟨(sub_pos.mpr hs.2).le, by linarith [hr₁.2, hs.1]⟩
              (by rw [show r₂ - s - (r₁ - s) = r₂ - r₁ by ring, abs_of_nonneg (sub_nonneg.mpr hle)])
          calc (r₁ - s) ^ (α - 1) * ‖E (r₂ - s) - E (r₁ - s)‖
              ≤ (r₁ - s) ^ (α - 1) * ε := by gcongr
            _ = ε * (r₁ - s) ^ (α - 1) := mul_comm _ _
        have hf_s := hf_bdd s ⟨hs.1, lt_of_lt_of_le hs.2 hr₁.2⟩
        have htri := (norm_add_le _ _).trans (add_le_add h1a h1b)
        calc ‖_‖ * ‖f s‖
            ≤ (C * ((r₁ - s) ^ (α - 1) - (r₂ - s) ^ (α - 1)) + ε * (r₁ - s) ^ (α - 1)) * M :=
              mul_le_mul htri hf_s (norm_nonneg _)
                (add_nonneg (mul_nonneg hC.le (sub_nonneg.mpr hdec))
                  (mul_nonneg hε (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)))
          _ = M * (C * ((r₁ - s) ^ (α - 1) - (r₂ - s) ^ (α - 1)) + ε * (r₁ - s) ^ (α - 1)) :=
              mul_comm _ _
      refine h1.trans ?_
      have hi12 : IntegrableOn (fun s : ℝ ↦ (r₁ - s) ^ (α - 1) - (r₂ - s) ^ (α - 1)) (Ioo 0 r₁) :=
        hi1.sub hi2
      rw [integral_const_mul, integral_add (hi12.const_mul C) (hi1.const_mul ε),
        integral_const_mul, integral_const_mul, integral_sub hi1 hi2,
        Real.integral_sub_rpow_Ioo hα0 hr₁.1]
      have heval2 : (∫ s in Ioo 0 r₁, (r₂ - s) ^ (α - 1)) = (r₂ ^ α - (r₂ - r₁) ^ α) / α := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr₁.1,
          intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (α - 1)) r₂, sub_zero,
          integral_rpow (Or.inl (by linarith)), sub_add_cancel]
      rw [heval2]
      have hr1_le : r₁ ^ α ≤ 1 := Real.rpow_le_one hr₁.1 hr₁.2 hα0.le
      have hr12_le : r₁ ^ α ≤ r₂ ^ α := Real.rpow_le_rpow hr₁.1 hle hα0.le
      have hdiff_le : r₁ ^ α / α - (r₂ ^ α - (r₂ - r₁) ^ α) / α ≤ (r₂ - r₁) ^ α / α := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hα0.le
      have hdiv_le : r₁ ^ α / α ≤ 1 / α := div_le_div_of_nonneg_right hr1_le hα0.le
      calc M * (C * (r₁ ^ α / α - (r₂ ^ α - (r₂ - r₁) ^ α) / α) + ε * (r₁ ^ α / α))
          ≤ M * (C * ((r₂ - r₁) ^ α / α) + ε * (1 / α)) := by gcongr
        _ = M * (C / α * (r₂ - r₁) ^ α + ε / α) := by ring
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ M * (C / α * (r₂ - r₁) ^ α + ε / α) + C * M * ((r₂ - r₁) ^ α / α) :=
          add_le_add hhead htail
      _ = M * (2 * C / α * (r₂ - r₁) ^ α + ε / α) := by ring
  rw [Metric.continuousOn_iff]
  intro r₀ hr₀ η hη
  let M' : ℝ := M + 1; have hM' : 0 < M' := by dsimp [M']; positivity
  let ε : ℝ := α * η / (2 * M'); have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨δ₁, hδ₁, hE_δ⟩ := Metric.uniformContinuousOn_iff.mp hE_uc ε hε
  let δ₂ : ℝ := (α * η / (4 * M' * C)) ^ α⁻¹
  refine ⟨min δ₁ δ₂, lt_min hδ₁ (Real.rpow_pos_of_pos (by positivity) _), fun r hr hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist; rw [dist_eq_norm]
  have hpow_lt : |r - r₀| ^ α < α * η / (4 * M' * C) := by
    calc |r - r₀| ^ α < δ₂ ^ α :=
          Real.rpow_lt_rpow (abs_nonneg _) (lt_of_lt_of_le hdist (min_le_right _ _)) hα0
      _ = α * η / (4 * M' * C) := by
          dsimp only [δ₂]
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα0.ne', Real.rpow_one]
  have hbound_eval : M * (2 * C / α * |r - r₀| ^ α + ε / α) < η := by
    have h1 : M * (2 * C / α * |r - r₀| ^ α) < η / 2 :=
      calc M * (2 * C / α * |r - r₀| ^ α) ≤ M' * (2 * C / α * |r - r₀| ^ α) :=
            mul_le_mul_of_nonneg_right (by dsimp [M']; linarith)
              (mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _))
        _ < M' * (2 * C / α * (α * η / (4 * M' * C))) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hpow_lt (by positivity)) hM'
        _ = η / 2 := by field_simp [hM'.ne', hC.ne', hα0.ne']; ring
    have h2 : M * (ε / α) ≤ η / 2 :=
      calc M * (ε / α) ≤ M' * (ε / α) :=
            mul_le_mul_of_nonneg_right (by dsimp [M']; linarith) (by positivity)
        _ = η / 2 := by dsimp only [ε]; field_simp [hM'.ne', hα0.ne']
    linarith
  have hE_lip_abs : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |u₁ - u₂| ≤ |r - r₀| →
      ‖E u₁ - E u₂‖ ≤ ε := fun u₁ hu₁ u₂ hu₂ hu ↦
    (dist_eq_norm (E u₁) (E u₂) ▸ hE_δ u₁ hu₁ u₂ hu₂ (by
      rw [Real.dist_eq]; exact lt_of_le_of_lt hu (lt_of_lt_of_le hdist (min_le_left _ _)))).le
  rcases le_total r₀ r with hle | hle
  · have hbd := hstep hr₀ hr hle hε.le fun u₁ hu₁ u₂ hu₂ hu ↦
      hE_lip_abs u₁ hu₁ u₂ hu₂ (by rwa [abs_of_nonneg (sub_nonneg.mpr hle)])
    rw [← abs_of_nonneg (sub_nonneg.mpr hle)] at hbd
    exact hbd.trans_lt hbound_eval
  · have hrev : r₀ - r = |r - r₀| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hbd := hstep hr hr₀ hle hε.le fun u₁ hu₁ u₂ hu₂ hu ↦
      hE_lip_abs u₁ hu₁ u₂ hu₂ (hrev ▸ hu)
    rw [norm_sub_rev, hrev] at hbd
    exact hbd.trans_lt hbound_eval

/-- Equation (4.4) (`Lemma 4.3`, Riemann-Liouville derivative of the Volterra convolution):
for $1/2 < \alpha < 1$, $\lambda \in \mathbb{C}$, bounded measurable $f$ on $(0, 1)$, and
$t \in (0, 1)$,
$$\mathcal{D}_{0^+}^\alpha\left(r \mapsto \int_0^r K_\alpha(r - s; \lambda) f(s)\,ds\right)(t)
= \int_0^t (t - s)^{\alpha - 1} E_{2\alpha, \alpha}(-\lambda (t - s)^{2\alpha}) f(s)\,ds.$$ -/
theorem leftRLDeriv_volterraConv {α M t : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hM : 0 ≤ M)
    (lam : ℂ) {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 1)))
    (hf_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖f s‖ ≤ M) (ht : t ∈ Ioo (0 : ℝ) 1) :
    leftRLDeriv 1 α 0 (volterraConv α lam f) t = volterraConvStep1 α lam f t := by
  have hf_int : IntegrableOn f (Ioo 0 1) :=
    (integrableOn_const (C := M) (hs := measure_Ioo_lt_top.ne)).mono' hf_meas
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using hf_bdd s hs)
  have hcont_W := continuousOn_volterraConvStep1 hα_lo hα_hi hM lam hf_meas hf_bdd
  have hev : riemannLiouvilleIntegral (1 - α) 0 (volterraConv α lam f) =ᶠ[𝓝 t]
      fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, volterraConvStep1 α lam f u := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    rw [← leftRLIntegral_def, leftRLIntegral_volterraConv hα_lo hα_hi hr.1 hr.2.le lam hf_int,
      ← integral_volterraConvStep1_eq hα_lo hα_hi hr.1 hr.2.le lam hf_int]
  have hd : HasDerivAt (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, volterraConvStep1 α lam f u)
      (volterraConvStep1 α lam f t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((hcont_W.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ⟨Ioo 0 1, Ioo_mem_nhds ht.1 ht.2,
        (hcont_W.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      (hcont_W.continuousAt (Icc_mem_nhds ht.1 ht.2))
  rw [leftRLDeriv_one_eq, riemannLiouvilleDeriv_def, hev.deriv_eq, hd.deriv]

/-- Equation (4.5) (Riemann-Liouville form): for $1/2 < \alpha < 1$, $\lambda \in \mathbb{C}$,
$f \in L^1(0, 1)$, and $t \in (0, 1]$,
$$\mathcal{I}_{0^+}^{1 - \alpha}(W)(t) =
  \int_0^t E_{2\alpha, 1}(-\lambda (t - s)^{2\alpha}) f(s)\,ds.$$ -/
theorem leftRLIntegral_volterraConvStep1 {α t : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (lam : ℂ) {f : ℝ → ℂ} (hf : IntegrableOn f (Ioo 0 1)) :
    leftRLIntegral (1 - α) 0 (volterraConvStep1 α lam f) t =
      ∫ s in Ioo 0 t,
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1
          (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ)) * f s := by
  have h := (leftRLIntegral_ml_conv (ν := 1 - α) (α := α) (β := α) (by linarith) (by linarith)
    (by linarith) (by linarith) ht0 ht1 lam hf).2
  have hfun : volterraConvStep1 α lam f = fun r : ℝ ↦ ∫ s in Ioo 0 r,
      (((r - s) ^ (α - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (α : ℂ)
          (-lam * (((r - s) ^ (2 * α) : ℝ) : ℂ)) * f s :=
    funext fun r ↦ volterraConvStep1_def α lam f r
  rw [hfun]
  simpa [show α + (1 - α) = 1 by ring, sub_self, Real.rpow_zero] using h

/-- Equation (4.5) (Riemann-Liouville differentiation at continuity points of $f$):
for $1/2 < \alpha < 1$, $\lambda \in \mathbb{C}$, bounded measurable $f$ continuous at
$t \in (0, 1)$, $\mathcal{D}_{0^+}^\alpha(\mathrm{volterraConvStep1}\,\alpha\,\lambda\,f)(t) =
f(t) - \lambda\,\mathrm{volterraConv}\,\alpha\,\lambda\,f\,t$. -/
theorem leftRLDeriv_volterraConv_step2 {α M t : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (_hM : 0 ≤ M) (lam : ℂ) {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 1)))
    (hf_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖f s‖ ≤ M) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hf_cont : ContinuousAt f t) :
    leftRLDeriv 1 α 0 (volterraConvStep1 α lam f) t = f t - lam * volterraConv α lam f t := by
  have hf_int : IntegrableOn f (Ioo 0 1) :=
    (integrableOn_const (C := M) (hs := measure_Ioo_lt_top.ne)).mono' hf_meas
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using hf_bdd s hs)
  have hVc : ContinuousOn (volterraConv α lam f) (Icc 0 1) :=
    continuousOn_volterraConv hα_lo lam hf_int
  have h1 : ∀ r ∈ Ioo (0 : ℝ) 1,
      leftRLIntegral (1 - α) 0 (volterraConvStep1 α lam f) r =
        ∫ u in (0 : ℝ)..r, (f u - lam * volterraConv α lam f u) := fun r hr ↦ by
    rw [leftRLIntegral_volterraConvStep1 hα_lo hα_hi hr.1 hr.2.le lam hf_int]
    have hV_int : (∫ u in (0 : ℝ)..r, volterraConv α lam f u) =
        ∫ s in Ioo 0 r, (((r - s) ^ (2 * α) : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α + 1 : ℝ) : ℂ)
            (-lam * (((r - s) ^ (2 * α) : ℝ) : ℂ)) * f s := by
      have h := (leftRLIntegral_ml_conv (ν := 1) (α := α) (β := 2 * α) zero_lt_one (by linarith)
        (by linarith) (by linarith) hr.1 hr.2.le lam hf_int).2
      have hfun : volterraConv α lam f = fun x : ℝ ↦ ∫ s in Ioo 0 x,
          (((x - s) ^ (2 * α - 1) : ℝ) : ℂ) *
            Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α : ℝ) : ℂ)
              (-lam * (((x - s) ^ (2 * α) : ℝ) : ℂ)) * f s :=
        funext fun x ↦ by simp [volterraConv_def, volterraKernel_def]
      rw [hfun]
      rw [leftRLIntegral_def, riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hr.1.le] at h
      simpa [show 2 * α + 1 - 1 = 2 * α by ring] using h
    have hf_r : IntervalIntegrable f volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le).mpr
        (hf_int.mono_set (Ioo_subset_Ioo_right hr.2.le))
    have hV_ii : IntervalIntegrable (volterraConv α lam f) volume 0 r :=
      (hVc.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le
    rw [intervalIntegral.integral_sub hf_r (hV_ii.const_mul lam),
      intervalIntegral.integral_const_mul, hV_int, intervalIntegral.integral_of_le hr.1.le,
      integral_Ioc_eq_integral_Ioo]
    have hV_int' : IntegrableOn (fun s ↦ lam * ((((r - s) ^ (2 * α) : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α + 1 : ℝ) : ℂ)
          (-lam * (((r - s) ^ (2 * α) : ℝ) : ℂ)) * f s)) (Ioo 0 r) := by
      obtain ⟨C₁, hC₁, hC₁_bd⟩ :=
        exists_norm_ml_bound_Icc (by linarith : 0 < α) ((2 * α + 1 : ℝ) : ℂ) lam
      have hc : ContinuousOn (fun s ↦ (((r - s) ^ (2 * α) : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α + 1 : ℝ) : ℂ)
            (-lam * (((r - s) ^ (2 * α) : ℝ) : ℂ))) (Ioo 0 r) :=
        (Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_const.sub continuousOn_id).rpow_const
            fun _ _ ↦ Or.inr (by linarith))).mul
          ((Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
            (by simp; linarith) _).continuous.comp_continuousOn
            (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
              ((continuousOn_const.sub continuousOn_id).rpow_const
                fun _ _ ↦ Or.inr (by linarith)))))
      refine (integrableOn_const (C := ‖lam‖ * C₁ * M) (hs := measure_Ioo_lt_top.ne)).mono'
        (aestronglyMeasurable_const.mul ((hc.aestronglyMeasurable measurableSet_Ioo).mul
          (hf_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hr.2.le) le_rfl)))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hpow_nn : 0 ≤ (r - s) ^ (2 * α) := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpow_nn]
      have hp : (r - s) ^ (2 * α) ≤ 1 :=
        Real.rpow_le_one (sub_nonneg.mpr hs.2.le) (by linarith [hr.2, hs.1]) (by linarith)
      have hm := hC₁_bd (r - s) ⟨(sub_pos.mpr hs.2).le, by linarith [hr.2, hs.1]⟩
      have hf_s := hf_bdd s ⟨hs.1, lt_of_lt_of_le hs.2 hr.2.le⟩
      calc ‖lam‖ * ((r - s) ^ (2 * α) * _ * ‖f s‖)
          ≤ ‖lam‖ * (1 * C₁ * M) := by gcongr
        _ = ‖lam‖ * C₁ * M := by ring
    rw [← integral_const_mul,
      ← integral_sub (hf_int.mono_set (Ioo_subset_Ioo_right hr.2.le)) hV_int']
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    have hshift := Complex.mittagLeffler_sub_inv_Gamma (α := ((2 * α : ℝ) : ℂ))
      (by simp; linarith) (1 : ℂ) (-lam * (((r - s) ^ (2 * α) : ℝ) : ℂ))
    rw [Complex.Gamma_one, inv_one, show ((2 * α : ℝ) : ℂ) + 1 = ((2 * α + 1 : ℝ) : ℂ) by
      push_cast; ring] at hshift
    linear_combination hshift * f s
  have hev : riemannLiouvilleIntegral (1 - α) 0 (volterraConvStep1 α lam f) =ᶠ[𝓝 t]
      fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, (f u - lam * volterraConv α lam f u) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    rw [← leftRLIntegral_def, h1 r hr]
  have hfV_sm : StronglyMeasurableAtFilter (fun u ↦ f u - lam * volterraConv α lam f u)
      (𝓝 t) volume :=
    ⟨Ioo 0 1, Ioo_mem_nhds ht.1 ht.2,
      hf_meas.sub (aestronglyMeasurable_const.mul
        ((hVc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo))⟩
  have hfV_ii : IntervalIntegrable (fun u ↦ f u - lam * volterraConv α lam f u) volume 0 t := by
    have hf_r : IntervalIntegrable f volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
        (hf_int.mono_set (Ioo_subset_Ioo_right ht.2.le))
    have hV_r : IntervalIntegrable (volterraConv α lam f) volume 0 t :=
      (hVc.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    exact hf_r.sub (hV_r.const_mul lam)
  have hd : HasDerivAt (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, (f u - lam * volterraConv α lam f u))
      (f t - lam * volterraConv α lam f t) t :=
    intervalIntegral.integral_hasDerivAt_right hfV_ii hfV_sm
      (hf_cont.sub (continuousAt_const.mul (hVc.continuousAt (Icc_mem_nhds ht.1 ht.2))))
  rw [leftRLDeriv_one_eq, riemannLiouvilleDeriv_def, hev.deriv_eq, hd.deriv]

/-- Equation (4.5) (`Lemma 4.3`, classical Caputo differentiation for absolutely continuous
forcing): if $1/2 < \alpha < 1$, $f \in AC[0, 1]$, and $f(0) = 0$, then
`volterraConvStep1 α lam f` is absolutely continuous on $[0, 1]$, its derivative is
$(1 - \alpha)$-Riemann-Liouville integrable at every $t \in (0, 1)$, and
$${}^c\mathcal{D}_{0^+}^\alpha(\mathrm{volterraConvStep1}\,\alpha\,\lambda\,f)(t)
  = f(t) - \lambda\,\mathrm{volterraConv}\,\alpha\,\lambda\,f\,t$$
pointwise for every $t \in (0, 1)$. -/
theorem caputoDeriv_volterraConvStep1_of_ac {α : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (lam : ℂ) {f : ℝ → ℂ} (hf_ac : AbsolutelyContinuousOnInterval f 0 1) (hf_0 : f 0 = 0) :
    AbsolutelyContinuousOnInterval (volterraConvStep1 α lam f) 0 1 ∧
      ∀ t ∈ Ioo (0 : ℝ) 1,
        RiemannLiouvilleIntegrable (1 - α) 0 (deriv (volterraConvStep1 α lam f)) t ∧
        caputoDeriv α 0 (volterraConvStep1 α lam f) t = f t - lam * volterraConv α lam f t := by
  have hα0 : 0 < α := by linarith
  have h2α : 0 < 2 * α := by linarith
  have hf'_int : IntegrableOn (deriv f) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      hf_ac.intervalIntegrable_deriv_of_finiteDimensional
  have hW_repr : ∀ r ∈ Icc (0 : ℝ) 1,
      volterraConvStep1 α lam f r = ∫ u in (0 : ℝ)..r, volterraConvStep1 α lam (deriv f) u := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · simp [volterraConvStep1_def]
    · rw [integral_volterraConvStep1_eq hα_lo hα_hi hr0 hr.2 lam hf'_int]
      let g : ℝ → ℂ := fun u ↦ ((u ^ α : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
          (-lam * ((u ^ (2 * α) : ℝ) : ℂ))
      let g' : ℝ → ℂ := fun u ↦ ((u ^ (α - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (α : ℂ) (-lam * ((u ^ (2 * α) : ℝ) : ℂ))
      let h : ℝ → ℂ := fun s ↦ -g (r - s)
      have hh_cont : ContinuousOn h (uIcc 0 r) := by
        rw [uIcc_of_le hr0.le]
        have hg_c : ContinuousOn g (Icc 0 r) :=
          (Complex.continuous_ofReal.comp_continuousOn
            (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le)).mul
            ((Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
              (by simpa using h2α) _).continuous.comp_continuousOn
              (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
                (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr h2α.le))))
        exact (hg_c.comp (continuousOn_const.sub continuousOn_id)
          fun s (hs : s ∈ Icc 0 r) ↦ ⟨sub_nonneg.mpr hs.2, by dsimp; linarith [hs.1]⟩).neg
      have hh_deriv : ∀ s ∈ Ioo (0 : ℝ) r, HasDerivAt h (g' (r - s)) s := fun s hs ↦ by
        have hu : 0 < r - s := sub_pos.mpr hs.2
        have hd_g : HasDerivAt g (g' (r - s)) (r - s) := by
          have hp := Complex.hasDerivAt_rpow_mul_prabhakar h2α (α + 1) 1 (-lam) hu
          have heq : (fun u : ℝ ↦ ((u ^ ((α + 1) - 1) : ℝ) : ℂ) *
              Complex.prabhakar ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ) (1 : ℝ)
                (-lam * ((u ^ (2 * α) : ℝ) : ℂ))) = g := by
            ext u; simp [g, Complex.prabhakar_one_gamma]
          rw [heq] at hp
          simpa [g', Complex.prabhakar_one_gamma, show α + 1 - 2 = α - 1 by ring,
            show ((α + 1 : ℝ) : ℂ) - 1 = (α : ℂ) by push_cast; ring] using hp
        have hd_sub : HasDerivAt (fun x : ℝ ↦ r - x) (-1) s := (hasDerivAt_id s).const_sub r
        have hcomp : HasDerivAt h (-((-1 : ℝ) • g' (r - s))) s := (hd_g.scomp s hd_sub).neg
        simpa [neg_smul, one_smul, neg_neg] using hcomp
      have hg'_ii : IntervalIntegrable (fun s ↦ g' (r - s)) volume 0 r := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr0.le]
        obtain ⟨C, hC, hC_bd⟩ := exists_norm_ml_bound_Icc hα0 (α : ℂ) lam
        refine ((Real.integrableOn_sub_rpow_Ioo hα0 r).const_mul C).mono' ?_ ?_
        · have hc : ContinuousOn (fun s ↦ g' (r - s)) (Ioo 0 r) :=
            (Complex.continuous_ofReal.comp_continuousOn
              ((continuousOn_const.sub continuousOn_id).rpow_const
                fun s (hs : s ∈ Ioo 0 r) ↦ Or.inl (sub_pos.mpr hs.2).ne')).mul
              ((Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
                (by simpa using h2α) _).continuous.comp_continuousOn
                (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
                  ((continuousOn_const.sub continuousOn_id).rpow_const
                    fun _ _ ↦ Or.inr h2α.le))))
          exact hc.aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          dsimp only [g']
          have hpow_nn : 0 ≤ (r - s) ^ (α - 1) := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpow_nn]
          have hml := hC_bd (r - s) ⟨(sub_pos.mpr hs.2).le, by linarith [hr.2, hs.1]⟩
          calc (r - s) ^ (α - 1) * _ ≤ (r - s) ^ (α - 1) * C := by gcongr
            _ = C * (r - s) ^ (α - 1) := mul_comm _ _
      have hh_ac : AbsolutelyContinuousOnInterval h 0 r :=
        hh_cont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
          (fun s hs ↦ hh_deriv s (by simpa [min_eq_left hr0.le, max_eq_right hr0.le] using hs.1))
          hg'_ii
      have hsub_u : uIcc 0 r ⊆ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le hr0.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hr.2
      have hne_r : ∀ᵐ s ∂volume, s ≠ r := by
        rw [ae_iff]
        have hsub : {s : ℝ | ¬ s ≠ r} ⊆ {r} := fun s hs ↦ not_not.mp hs
        exact measure_mono_null hsub (measure_singleton r)
      have hibp := (hf_ac.mono hsub_u).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hh_ac
        (by
          filter_upwards [hf_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with s hs hmem
          exact (hs (hsub_u (uIoc_subset_uIcc hmem))).hasDerivAt)
        (by
          filter_upwards [hne_r] with s hs hmem
          rw [uIoc_of_le hr0.le] at hmem
          exact hh_deriv s ⟨hmem.1, lt_of_le_of_ne hmem.2 hs⟩)
      have hhr : h r = 0 := by simp [h, g, Real.zero_rpow hα0.ne']
      rw [hhr, hf_0, mul_zero, zero_mul, sub_zero, zero_sub,
        ← intervalIntegral.integral_neg] at hibp
      have hW_eq : volterraConvStep1 α lam f r = ∫ s in (0 : ℝ)..r, f s * g' (r - s) := by
        rw [volterraConvStep1_def, intervalIntegral.integral_of_le hr0.le,
          integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by dsimp only [g']; ring
      rw [hW_eq, hibp, intervalIntegral.integral_of_le hr0.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by dsimp only [h, g]; ring
  have hW'_ii : IntervalIntegrable (volterraConvStep1 α lam (deriv f)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrableOn_volterraConvStep1 hα_lo lam hf'_int)
  have hW_ac : AbsolutelyContinuousOnInterval (volterraConvStep1 α lam f) 0 1 :=
    (hW'_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).congr fun r hr ↦
      (hW_repr r (by simpa [uIcc_of_le zero_le_one] using hr)).symm
  refine ⟨hW_ac, fun t ht ↦ ?_⟩
  have hW_deriv_ae : ∀ᵐ u ∂(volume.restrict (Ioo 0 t)),
      deriv (volterraConvStep1 α lam f) u = volterraConvStep1 α lam (deriv f) u := by
    have hae := hW'_ii.ae_hasDerivAt_integral
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with u hu hmem
    have hmem1 : u ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1, hmem.2.trans ht.2⟩
    have hd := hu (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hmem1) 0 left_mem_uIcc
    have hev : volterraConvStep1 α lam f =ᶠ[𝓝 u]
        fun r ↦ ∫ v in (0 : ℝ)..r, volterraConvStep1 α lam (deriv f) v := by
      filter_upwards [Ioo_mem_nhds hmem1.1 hmem1.2] with r hr using
        hW_repr r (Ioo_subset_Icc_self hr)
    rw [hev.deriv_eq, hd.deriv]
  have hrl_int_W' : RiemannLiouvilleIntegrable (1 - α) 0 (deriv (volterraConvStep1 α lam f)) t := by
    have hml := (leftRLIntegral_ml_conv (ν := 1 - α) (α := α) (β := α) (by linarith) hα0 hα0
      (by linarith) ht.1 ht.2.le lam hf'_int).1
    have hfun : volterraConvStep1 α lam (deriv f) = fun r : ℝ ↦ ∫ s in Ioo 0 r,
        (((r - s) ^ (α - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler ((2 * α : ℝ) : ℂ) (α : ℂ)
            (-lam * (((r - s) ^ (2 * α) : ℝ) : ℂ)) * deriv f s :=
      funext fun r ↦ volterraConvStep1_def α lam (deriv f) r
    rw [← hfun] at hml
    rw [riemannLiouvilleIntegrable_iff] at hml ⊢
    refine hml.congr ?_
    filter_upwards [hW_deriv_ae] with u hu
    rw [hu]
  refine ⟨hrl_int_W', ?_⟩
  have hcap_eq : caputoDeriv α 0 (volterraConvStep1 α lam f) t =
      ∫ s in Ioo 0 t,
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1
          (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ)) * deriv f s := by
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
    have hcongr : (∫ s in Ioo 0 t,
          ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) •
            deriv (volterraConvStep1 α lam f) s) =
        ∫ s in Ioo 0 t,
          ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) •
            volterraConvStep1 α lam (deriv f) s := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [ae_restrict_iff' measurableSet_Ioo |>.mp hW_deriv_ae] with s hs hmem
      rw [hs hmem]
    rw [hcongr, ← riemannLiouvilleIntegral_def, ← leftRLIntegral_def,
      leftRLIntegral_volterraConvStep1 hα_lo hα_hi ht.1 ht.2.le lam hf'_int]
  rw [hcap_eq]
  let φ : ℝ → ℂ := fun s ↦ Complex.mittagLefflerOne ((2 * α : ℝ) : ℂ)
    (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ))
  let φ' : ℝ → ℂ := fun s ↦ lam * volterraKernel α lam (t - s)
  have hφ_cont : ContinuousOn φ (uIcc 0 t) := by
    rw [uIcc_of_le ht.1.le]
    exact (Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
      (by simpa using h2α) 1).continuous.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr h2α.le)))
  have hφ_deriv : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt φ (φ' s) s := fun s hs ↦ by
    have hd1 := Complex.hasDerivAt_mittagLefflerOne_mul_rpow h2α (-lam) (sub_pos.mpr hs.2)
    have hd2 : HasDerivAt (fun x : ℝ ↦ t - x) (-1) s := (hasDerivAt_id s).const_sub t
    refine (hd1.scomp s hd2).congr_deriv ?_
    simp [φ', volterraKernel_def]
    ring
  have hφ'_ii : IntervalIntegrable φ' volume 0 t := by
    have hc : ContinuousOn φ' (Icc 0 t) :=
      continuousOn_const.mul
        ((Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_const.sub continuousOn_id).rpow_const
            fun _ _ ↦ Or.inr (by linarith))).mul
          ((Complex.differentiable_mittagLeffler (α := ((2 * α : ℝ) : ℂ))
            (by simpa using h2α) _).continuous.comp_continuousOn
            (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
              ((continuousOn_const.sub continuousOn_id).rpow_const
                fun _ _ ↦ Or.inr h2α.le)))))
    exact hc.intervalIntegrable_of_Icc ht.1.le
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 t :=
    hφ_cont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
      (fun s hs ↦ hφ_deriv s (by simpa [min_eq_left ht.1.le, max_eq_right ht.1.le] using hs.1))
      hφ'_ii
  have hsub_t : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le ht.1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2.le
  have hne_t : ∀ᵐ s ∂volume, s ≠ t := by
    rw [ae_iff]
    have hsub : {s : ℝ | ¬ s ≠ t} ⊆ {t} := fun s hs ↦ not_not.mp hs
    exact measure_mono_null hsub (measure_singleton t)
  have hibp2 := hφ_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt (hf_ac.mono hsub_t)
    (by
      filter_upwards [hne_t] with s hs hmem
      rw [uIoc_of_le ht.1.le] at hmem
      exact hφ_deriv s ⟨hmem.1, lt_of_le_of_ne hmem.2 hs⟩)
    (by
      filter_upwards [hf_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with s hs hmem
      exact (hs (hsub_t (uIoc_subset_uIcc hmem))).hasDerivAt)
  have hφt : φ t = 1 := by
    simp [φ, Real.zero_rpow h2α.ne', Complex.mittagLefflerOne_def]
  rw [hφt, one_mul, hf_0, mul_zero, sub_zero] at hibp2
  have hlhs_eq : (∫ s in Ioo 0 t,
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 1
          (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ)) * deriv f s) =
      ∫ s in (0 : ℝ)..t, φ s * deriv f s := by
    rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      simp [φ, Complex.mittagLefflerOne_def]
  rw [hlhs_eq, hibp2, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
    volterraConv_def, ← integral_const_mul]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by dsimp only [φ']; ring

end Papers.arxiv_1712_09894
