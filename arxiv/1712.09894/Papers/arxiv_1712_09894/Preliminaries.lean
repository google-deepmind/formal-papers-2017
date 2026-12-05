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

public import PaperLib.Analysis.FractionalCalculus.CaputoInversion
public import PaperLib.Analysis.FractionalCalculus.CaputoVolterra
public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.Analysis.SpecialFunctions.MittagLefflerExpansion
public import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Fractional Calculus Operators and Mittag-Leffler Preliminaries

Formalizes Section 2 (`Preliminaries`, Subsection 2.1 `The Mittag-Leffler function`) of
Dehghan and Mingarelli, *Fractional Sturm-Liouville eigenvalue problems, II* (`arXiv:1712.09894v2`):

- left- and right-sided Riemann-Liouville fractional integrals $\mathcal{I}_{a^+}^\alpha$ and
  $\mathcal{I}_{b^-}^\alpha$ (`Definition 2.1`, Equations (2.1)–(2.2)), left- and right-sided
  Caputo fractional derivatives ${}^c\mathcal{D}_{a^+}^\alpha$ and ${}^c\mathcal{D}_{b^-}^\alpha$
  (`Definition 2.2`, Equations (2.3)–(2.4)), and left- and right-sided Riemann-Liouville fractional
  derivatives $\mathcal{D}_{a^+}^\alpha$ and $\mathcal{D}_{b^-}^\alpha$ (`Definition 2.3`,
  Equations (2.5)–(2.6)), polymorphic over any real normed/Banach space $E$;
- evaluation of $\mathcal{I}_{a^+}^\alpha$ on constants (`Property 2.1`) and real/complex power
  functions, and Riemann-Liouville and Caputo fractional derivatives of complex powers $t^\nu$
  (`Properties 2.2–2.3`);
- left- and right-sided Riemann-Liouville and Caputo fractional inversion identities on
  $L^1$/absolutely continuous functions (`Properties 2.4–2.5`) and the Riemann-Liouville–Caputo
  boundary defect identity (`Property 2.6`);
- one- and two-parameter Mittag-Leffler functions $E_\delta(z)$ and $E_{\delta,\theta}(z)$,
  classical exponential, hyperbolic, and trigonometric specializations (Equations (2.7)–(2.11)),
  the parameter-shift identity $E_{\delta,\delta}(z) = z^{-1} E_{\delta,0}(z)$ (`Property 2.7`),
  and both interior- and exterior-sector arbitrary-order asymptotic expansions (`Property 2.8`,
  Equation (2.12)).

## Main declarations

- `Papers.arxiv_1712_09894.leftRLIntegral`, `Papers.arxiv_1712_09894.rightRLIntegral`,
  `Papers.arxiv_1712_09894.leftCaputoDeriv`, `Papers.arxiv_1712_09894.rightCaputoDeriv`,
  `Papers.arxiv_1712_09894.leftRLDeriv`, `Papers.arxiv_1712_09894.rightRLDeriv`
- `Papers.arxiv_1712_09894.leftRLIntegral_const`, `Papers.arxiv_1712_09894.leftRLIntegral_rpow`,
  `Papers.arxiv_1712_09894.leftRLIntegral_cpow`, `Papers.arxiv_1712_09894.leftRLDeriv_cpow`,
  `Papers.arxiv_1712_09894.leftCaputoDeriv_cpow`
- `Papers.arxiv_1712_09894.leftRLIntegral_leftRLDeriv_ae`,
  `Papers.arxiv_1712_09894.leftRLIntegral_leftRLDeriv_of_continuousOn`,
  `Papers.arxiv_1712_09894.rightRLIntegral_rightRLDeriv_ae`,
  `Papers.arxiv_1712_09894.leftRLIntegral_leftCaputoDeriv_of_ac`,
  `Papers.arxiv_1712_09894.rightRLIntegral_rightCaputoDeriv_of_ac`,
  `Papers.arxiv_1712_09894.leftRLDeriv_eq_leftCaputoDeriv_add`
- `Papers.arxiv_1712_09894.mittagLefflerOne_one`,
  `Papers.arxiv_1712_09894.mittagLefflerOne_two_sq`,
  `Papers.arxiv_1712_09894.mittagLeffler_one_two_eq`,
  `Papers.arxiv_1712_09894.mittagLeffler_two_two_sq_eq`,
  `Papers.arxiv_1712_09894.mittagLeffler_two_one_neg_sq`,
  `Papers.arxiv_1712_09894.mittagLeffler_two_two_neg_sq_eq`,
  `Papers.arxiv_1712_09894.mittagLeffler_self_eq_inv_mul`,
  `Papers.arxiv_1712_09894.mittagLeffler_interior_asymptotic`,
  `Papers.arxiv_1712_09894.mittagLeffler_exterior_asymptotic`,
  `Papers.arxiv_1712_09894.mittagLeffler_neg_asymptotic`

## Source correspondence

- `main.tex` (`arXiv:1712.09894v2`):
  - Definition 2.1 (Equations (2.1)–(2.2)): `leftRLIntegral`, `rightRLIntegral`
  - Property 2.1: `leftRLIntegral_const`
  - Definition 2.2 (Equations (2.3)–(2.4)): `leftCaputoDeriv`, `rightCaputoDeriv`
  - Definition 2.3 (Equations (2.5)–(2.6)): `leftRLDeriv`, `rightRLDeriv`
  - Property 2.2: `leftRLDeriv_cpow`
  - Property 2.3: `leftCaputoDeriv_cpow`
  - Property 2.4: `leftRLIntegral_leftRLDeriv_ae`, `leftRLIntegral_leftRLDeriv_of_continuousOn`,
    `rightRLIntegral_rightRLDeriv_ae`
  - Property 2.5: `leftRLIntegral_leftCaputoDeriv_of_ac`, `rightRLIntegral_rightCaputoDeriv_of_ac`
  - Property 2.6: `leftRLDeriv_eq_leftCaputoDeriv_add`
  - Subsection 2.1 (Equations (2.7)–(2.11)): `Complex.mittagLefflerOne`, `Complex.mittagLeffler`,
    `mittagLefflerOne_one`, `mittagLefflerOne_two_sq`, `mittagLeffler_one_right`,
    `mittagLeffler_one_two_eq`, `mittagLeffler_two_two_sq_eq`, `mittagLeffler_two_one_neg_sq`,
    `mittagLeffler_two_two_neg_sq_eq`
  - Property 2.7: `mittagLeffler_self_eq_inv_mul`, `mul_mittagLeffler_self_eq`
  - Property 2.8 (Equation (2.12)): `mittagLeffler_interior_asymptotic`,
    `mittagLeffler_exterior_asymptotic`, `mittagLeffler_neg_asymptotic`
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_1712_09894

/-! ### Fractional Integrals and Derivatives (Definitions 2.1–2.3, Property 2.1) -/

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided Riemann-Liouville fractional integral
$\mathcal{I}_{a^+}^\alpha f(t) =
\frac{1}{\Gamma(\alpha)} \int_a^t \frac{f(s)}{(t-s)^{1-\alpha}}\,ds$
(`Definition 2.1`, Equation (2.1)). -/
noncomputable def leftRLIntegral (α a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  riemannLiouvilleIntegral α a f t

/-- Definitional unfolding of `leftRLIntegral`. -/
lemma leftRLIntegral_def (α a : ℝ) (f : ℝ → E) (t : ℝ) :
    leftRLIntegral α a f t = riemannLiouvilleIntegral α a f t := by rw [leftRLIntegral]

/-- Right-sided Riemann-Liouville fractional integral
$\mathcal{I}_{b^-}^\alpha f(t) =
\frac{1}{\Gamma(\alpha)} \int_t^b \frac{f(s)}{(s-t)^{1-\alpha}}\,ds$
(`Definition 2.1`, Equation (2.2)). -/
noncomputable def rightRLIntegral (α b : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  riemannLiouvilleIntegralRight α b f t

/-- Definitional unfolding of `rightRLIntegral`. -/
lemma rightRLIntegral_def (α b : ℝ) (f : ℝ → E) (t : ℝ) :
    rightRLIntegral α b f t = riemannLiouvilleIntegralRight α b f t := by rw [rightRLIntegral]

/-- Left-sided Caputo fractional derivative
${}^c\mathcal{D}_{a^+}^\alpha f(t) = \mathcal{I}_{a^+}^{n-\alpha} f^{(n)}(t)$ of integer ceiling
$n$ (`Definition 2.2`, Equation (2.3)). -/
noncomputable def leftCaputoDeriv (n : ℕ) (α a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  caputoDerivOrder n α a f t

/-- Definitional unfolding of `leftCaputoDeriv`. -/
lemma leftCaputoDeriv_def (n : ℕ) (α a : ℝ) (f : ℝ → E) (t : ℝ) :
    leftCaputoDeriv n α a f t = caputoDerivOrder n α a f t := by rw [leftCaputoDeriv]

/-- Right-sided Caputo fractional derivative
${}^c\mathcal{D}_{b^-}^\alpha f(t) = (-1)^n \mathcal{I}_{b^-}^{n-\alpha} f^{(n)}(t)$ of integer
ceiling $n$ (`Definition 2.2`, Equation (2.4)). -/
noncomputable def rightCaputoDeriv (n : ℕ) (α b : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  caputoDerivRightOrder n α b f t

/-- Definitional unfolding of `rightCaputoDeriv`. -/
lemma rightCaputoDeriv_def (n : ℕ) (α b : ℝ) (f : ℝ → E) (t : ℝ) :
    rightCaputoDeriv n α b f t = caputoDerivRightOrder n α b f t := by rw [rightCaputoDeriv]

/-- Left-sided Riemann-Liouville fractional derivative
$\mathcal{D}_{a^+}^\alpha f(t) = \frac{d^n}{dt^n} \mathcal{I}_{a^+}^{n-\alpha} f(t)$ of integer
ceiling $n$ (`Definition 2.3`, Equation (2.5)). -/
noncomputable def leftRLDeriv (n : ℕ) (α a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  riemannLiouvilleDerivOrder n α a f t

/-- Definitional unfolding of `leftRLDeriv`. -/
lemma leftRLDeriv_def (n : ℕ) (α a : ℝ) (f : ℝ → E) (t : ℝ) :
    leftRLDeriv n α a f t = riemannLiouvilleDerivOrder n α a f t := by rw [leftRLDeriv]

/-- Right-sided Riemann-Liouville fractional derivative
$\mathcal{D}_{b^-}^\alpha f(t) = (-1)^n \frac{d^n}{dt^n} \mathcal{I}_{b^-}^{n-\alpha} f(t)$ of
integer ceiling $n$ (`Definition 2.3`, Equation (2.6)). -/
noncomputable def rightRLDeriv (n : ℕ) (α b : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  riemannLiouvilleDerivRightOrder n α b f t

/-- Definitional unfolding of `rightRLDeriv`. -/
lemma rightRLDeriv_def (n : ℕ) (α b : ℝ) (f : ℝ → E) (t : ℝ) :
    rightRLDeriv n α b f t = riemannLiouvilleDerivRightOrder n α b f t := by rw [rightRLDeriv]

/-- For ceiling $1$, `leftCaputoDeriv` agrees with `caputoDeriv`. -/
lemma leftCaputoDeriv_one_eq (α a : ℝ) (f : ℝ → E) (t : ℝ) :
    leftCaputoDeriv 1 α a f t = caputoDeriv α a f t :=
  caputoDerivOrder_one α a f t

/-- For ceiling $1$, `leftRLDeriv` agrees with `riemannLiouvilleDeriv`. -/
lemma leftRLDeriv_one_eq (α a : ℝ) (f : ℝ → E) (t : ℝ) :
    leftRLDeriv 1 α a f t = riemannLiouvilleDeriv α a f t :=
  riemannLiouvilleDerivOrder_one α a f t

/-- `Property 2.1`: for $\alpha > 0$, $a \le t$, and a constant $C \in E$,
$\mathcal{I}_{a^+}^\alpha C = \frac{(t - a)^\alpha}{\Gamma(\alpha + 1)} C$. -/
theorem leftRLIntegral_const [CompleteSpace E] {α a t : ℝ} (hα : 0 < α) (hat : a ≤ t) (C : E) :
    leftRLIntegral α a (fun _ ↦ C) t = ((t - a) ^ α / Real.Gamma (α + 1)) • C :=
  riemannLiouvilleIntegral_const hα hat C

end Operators

/-- Beta power rule for the left Riemann-Liouville fractional integral: for $\alpha > 0$,
$\beta > -1$, and $a < t$,
$\mathcal{I}_{a^+}^\alpha(s \mapsto (s - a)^\beta)(t) =
\frac{\Gamma(\beta + 1)}{\Gamma(\alpha + \beta + 1)} (t - a)^{\alpha + \beta}$. -/
theorem leftRLIntegral_sub_rpow {α β a t : ℝ} (hα : 0 < α) (hβ : -1 < β) (hat : a < t) :
    leftRLIntegral α a (fun s ↦ (s - a) ^ β) t =
      Real.Gamma (β + 1) / Real.Gamma (α + β + 1) * (t - a) ^ (α + β) :=
  riemannLiouvilleIntegral_sub_rpow hα hβ hat

/-- Power rule anchored at $0$: for $\alpha > 0$, $\beta > -1$, and $t > 0$,
$\mathcal{I}_{0^+}^\alpha(s \mapsto s^\beta)(t) =
\frac{\Gamma(\beta + 1)}{\Gamma(\alpha + \beta + 1)} t^{\alpha + \beta}$. -/
theorem leftRLIntegral_rpow {α β t : ℝ} (hα : 0 < α) (hβ : -1 < β) (ht : 0 < t) :
    leftRLIntegral α 0 (fun s ↦ s ^ β) t =
      Real.Gamma (β + 1) / Real.Gamma (α + β + 1) * t ^ (α + β) := by
  have hcongr : leftRLIntegral α 0 (fun s ↦ s ^ β) t =
      leftRLIntegral α 0 (fun s ↦ (s - 0) ^ β) t :=
    riemannLiouvilleIntegral_congr fun s _ ↦ by simp
  rw [hcongr, leftRLIntegral_sub_rpow hα hβ ht, sub_zero]

/-! ### Complex Power Rules (Properties 2.2–2.3) -/

/-- Complex-exponent Riemann-Liouville fractional integral of $s \mapsto s^\nu$: for $\gamma > 0$,
$\mathrm{Re}(\nu) > -1$, and $t > 0$,
$\mathcal{I}_{0^+}^\gamma(s^\nu)(t) = \frac{\Gamma(1 + \nu)}{\Gamma(1 + \nu + \gamma)}
t^{\nu + \gamma}$. -/
theorem leftRLIntegral_cpow {γ t : ℝ} {ν : ℂ} (hγ : 0 < γ) (hν : -1 < ν.re) (ht : 0 < t) :
    leftRLIntegral γ 0 (fun s : ℝ ↦ (s : ℂ) ^ ν) t =
      Complex.Gamma (1 + ν) / Complex.Gamma (1 + ν + (γ : ℂ)) * (t : ℂ) ^ (ν + (γ : ℂ)) := by
  rw [leftRLIntegral_def, riemannLiouvilleIntegral_def]
  have hGγ_ne : Complex.Gamma (γ : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa using hγ)
  have hcongr :
      (∫ s in Ioo 0 t, ((t - s) ^ (γ - 1) / Real.Gamma γ) • (s : ℂ) ^ ν) =
      (Complex.Gamma (γ : ℂ))⁻¹ *
        ∫ s in (0 : ℝ)..t, (s : ℂ) ^ ((ν + 1) - 1) * ((t : ℂ) - (s : ℂ)) ^ ((γ : ℂ) - 1) := by
    rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
    rw [Complex.real_smul, Complex.ofReal_div, Complex.Gamma_ofReal,
      show (((t - s) ^ (γ - 1) : ℝ) : ℂ) = ((t - s : ℝ) : ℂ) ^ ((γ : ℂ) - 1) by
        rw [Complex.ofReal_cpow hts]; push_cast; rfl,
      Complex.ofReal_sub, add_sub_cancel_right]
    ring
  rw [hcongr, Complex.betaIntegral_scaled (ν + 1) (γ : ℂ) ht,
    Complex.betaIntegral_eq_Gamma_mul_div (ν + 1) (γ : ℂ) (by simp; linarith) (by simpa using hγ)]
  have h1 : ν + 1 + (γ : ℂ) - 1 = ν + (γ : ℂ) := by ring
  have h2 : ν + 1 = 1 + ν := by ring
  rw [h1, h2]
  field_simp [hGγ_ne]

private lemma hasDerivAt_ofReal_cpow {t : ℝ} (ht : 0 < t) (w : ℂ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ w) (w * (t : ℂ) ^ (w - 1)) t := by
  have h1 : HasDerivAt (fun z : ℂ ↦ z ^ w) (w * (t : ℂ) ^ (w - 1)) (t : ℂ) :=
    (Complex.hasStrictDerivAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr ht)).hasDerivAt
  simpa [Function.comp_def] using h1.comp_ofReal

/-- `Property 2.2`: for $\mathrm{Re}(\nu) > -1$, $0 < \alpha < 1$, and $t > 0$,
$\mathcal{D}_{0^+}^\alpha(t^\nu) = \frac{\Gamma(1 + \nu)}{\Gamma(1 + \nu - \alpha)}
t^{\nu - \alpha}$. -/
theorem leftRLDeriv_cpow {α t : ℝ} {ν : ℂ} (_hα0 : 0 < α) (hα1 : α < 1)
    (hν : -1 < ν.re) (ht : 0 < t) :
    leftRLDeriv 1 α 0 (fun s : ℝ ↦ (s : ℂ) ^ ν) t =
      Complex.Gamma (1 + ν) / Complex.Gamma (1 + ν - (α : ℂ)) * (t : ℂ) ^ (ν - (α : ℂ)) := by
  rw [leftRLDeriv_one_eq, riemannLiouvilleDeriv_def]
  have hev : riemannLiouvilleIntegral (1 - α) 0 (fun s : ℝ ↦ (s : ℂ) ^ ν) =ᶠ[𝓝 t]
      fun s : ℝ ↦ Complex.Gamma (1 + ν) / Complex.Gamma (1 + ν + ((1 - α : ℝ) : ℂ)) *
        (s : ℂ) ^ (ν + ((1 - α : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact leftRLIntegral_cpow (sub_pos.mpr hα1) hν (mem_Ioi.mp hs)
  have hd : HasDerivAt (fun s : ℝ ↦ Complex.Gamma (1 + ν) /
        Complex.Gamma (1 + ν + ((1 - α : ℝ) : ℂ)) * (s : ℂ) ^ (ν + ((1 - α : ℝ) : ℂ)))
      (Complex.Gamma (1 + ν) / Complex.Gamma (1 + ν + ((1 - α : ℝ) : ℂ)) *
        ((ν + ((1 - α : ℝ) : ℂ)) * (t : ℂ) ^ (ν + ((1 - α : ℝ) : ℂ) - 1))) t :=
    (hasDerivAt_ofReal_cpow ht (ν + ((1 - α : ℝ) : ℂ))).const_mul _
  rw [(hd.congr_of_eventuallyEq hev).deriv]
  have h1 : 1 + ν + ((1 - α : ℝ) : ℂ) = (1 + ν - (α : ℂ)) + 1 := by push_cast; ring
  have h2 : ν + ((1 - α : ℝ) : ℂ) = 1 + ν - (α : ℂ) := by push_cast; ring
  rw [h1, h2, show 1 + ν - (α : ℂ) - 1 = ν - (α : ℂ) by ring]
  have hrec := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 + ν - (α : ℂ))
  calc Complex.Gamma (1 + ν) / Complex.Gamma (1 + ν - (α : ℂ) + 1) *
        ((1 + ν - (α : ℂ)) * (t : ℂ) ^ (ν - (α : ℂ)))
      = Complex.Gamma (1 + ν) * ((1 + ν - (α : ℂ)) * (Complex.Gamma (1 + ν - (α : ℂ) + 1))⁻¹) *
          (t : ℂ) ^ (ν - (α : ℂ)) := by rw [div_eq_mul_inv]; ring
    _ = Complex.Gamma (1 + ν) * (Complex.Gamma (1 + ν - (α : ℂ)))⁻¹ *
          (t : ℂ) ^ (ν - (α : ℂ)) := by rw [← hrec]
    _ = Complex.Gamma (1 + ν) / Complex.Gamma (1 + ν - (α : ℂ)) * (t : ℂ) ^ (ν - (α : ℂ)) := by
          rw [div_eq_mul_inv]

/-- `Property 2.3`: for $\mathrm{Re}(\nu) > 0$, $0 < \alpha < 1$, and $t > 0$,
${}^c\mathcal{D}_{0^+}^\alpha(t^\nu) = \frac{\Gamma(1 + \nu)}{\Gamma(1 + \nu - \alpha)}
t^{\nu - \alpha}$. -/
theorem leftCaputoDeriv_cpow {α t : ℝ} {ν : ℂ} (_hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν.re) (ht : 0 < t) :
    leftCaputoDeriv 1 α 0 (fun s : ℝ ↦ (s : ℂ) ^ ν) t =
      Complex.Gamma (1 + ν) / Complex.Gamma (1 + ν - (α : ℂ)) * (t : ℂ) ^ (ν - (α : ℂ)) := by
  rw [leftCaputoDeriv_one_eq, caputoDeriv_def]
  have hderiv : EqOn (deriv fun s : ℝ ↦ (s : ℂ) ^ ν)
      (fun s : ℝ ↦ ν * (s : ℂ) ^ (ν - 1)) (Ioo 0 t) :=
    fun s hs ↦ (hasDerivAt_ofReal_cpow hs.1 ν).deriv
  have hcmul : riemannLiouvilleIntegral (1 - α) 0 (fun s : ℝ ↦ ν * (s : ℂ) ^ (ν - 1)) t =
      ν * leftRLIntegral (1 - α) 0 (fun s : ℝ ↦ (s : ℂ) ^ (ν - 1)) t := by
    rw [leftRLIntegral_def, riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      rw [Complex.real_smul, Complex.real_smul]; ring
  rw [riemannLiouvilleIntegral_congr hderiv, hcmul,
    leftRLIntegral_cpow (sub_pos.mpr hα1) (by simp; linarith) ht]
  have hν0 : ν ≠ 0 := fun h0 ↦ by simp [h0] at hν
  have h1 : 1 + (ν - 1) = ν := by ring
  have h2 : ν + ((1 - α : ℝ) : ℂ) = 1 + ν - (α : ℂ) := by push_cast; ring
  have h3 : ν - 1 + ((1 - α : ℝ) : ℂ) = ν - (α : ℂ) := by push_cast; ring
  rw [h1, h2, h3, show 1 + ν = ν + 1 by ring, Complex.Gamma_add_one ν hν0]
  ring

/-! ### Fractional Inversion and RL–Caputo Defect Identities (Properties 2.4–2.6) -/

section InversionProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma integrableOn_riemannLiouvilleIntegral_of_integrableOn [CompleteSpace E]
    {α a b : ℝ} {f : ℝ → E} (hα : 0 < α) (_hab : a < b) (hf : IntegrableOn f (Ioo a b)) :
    IntegrableOn (riemannLiouvilleIntegral α a f) (Ioo a b) := by
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let K : ℝ × ℝ → E :=
    (Set.Ioo a b ×ˢ Set.Ioo a b).indicator fun p ↦
      if p.2 < p.1 then ((p.1 - p.2) ^ (α - 1) / Real.Gamma α) • f p.2 else 0
  have hK_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      if p.2 < p.1 then ((p.1 - p.2) ^ (α - 1) / Real.Gamma α) • f p.2 else 0) (μ.prod μ) :=
    ((((measurable_fst.sub measurable_snd).pow_const (α - 1)).div_const
      (Real.Gamma α)).aestronglyMeasurable.smul hf.1.comp_snd).indicator
      (isOpen_lt continuous_snd continuous_fst).measurableSet
      |>.congr (Filter.Eventually.of_forall fun p ↦ by by_cases h0 : p.2 < p.1 <;> simp [h0])
  have hK_int : Integrable (fun p : ℝ × ℝ ↦
      if p.2 < p.1 then ((p.1 - p.2) ^ (α - 1) / Real.Gamma α) • f p.2 else 0) (μ.prod μ) := by
    rw [integrable_prod_iff' hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsub : Ioo s b ⊆ Ioo a b := Ioo_subset_Ioo_left hs.1.le
      have hr : IntegrableOn (fun t : ℝ ↦ (t - s) ^ (α - 1)) (Ioo s b) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mp (by
          simpa [sub_self, sub_add_cancel] using
            (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)
              (a := 0) (b := b - s)).comp_sub_right s)
      have h1 : Integrable ((Ioo s b).indicator
          (fun t ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • f s)) μ := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset hsub]
        exact (hr.div_const (Real.Gamma α)).smul_const (f s)
      refine h1.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      by_cases hst : s < t
      · simp [hst, show t ∈ Ioo s b from ⟨hst, ht.2⟩]
      · simp [hst, show t ∉ Ioo s b from fun h0 ↦ hst h0.1]
    · refine (hf.norm.const_mul ((b - a) ^ α / Real.Gamma (α + 1))).mono'
        hK_meas.norm.prod_swap.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hsub : Ioo s b ⊆ Ioo a b := Ioo_subset_Ioo_left hs.1.le
      have h1 : (∫ t, ‖if s < t then ((t - s) ^ (α - 1) / Real.Gamma α) • f s else 0‖ ∂μ) =
          ∫ t, (Ioo s b).indicator
            (fun t ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * ‖f s‖) t ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        by_cases hst : s < t
        · simp [hst, show t ∈ Ioo s b from ⟨hst, ht.2⟩, norm_smul,
            abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hst) _), abs_of_pos hGα]
        · simp [hst, show t ∉ Ioo s b from fun h0 ↦ hst h0.1]
      rw [h1, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        integral_mul_const, integral_div, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hs.2.le]
      have hint := intervalIntegral.integral_comp_sub_right
        (fun u : ℝ ↦ u ^ (α - 1)) s (a := s) (b := b)
      rw [sub_self, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
        Real.zero_rpow hα.ne', sub_zero] at hint
      have hGα1 : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one hα.ne'
      rw [hint, div_div, ← hGα1]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow (sub_nonneg.mpr hs.2.le)
          (by linarith [hs.1]) hα.le) (Real.Gamma_pos_of_pos (by linarith)).le) (norm_nonneg _)
  refine hK_int.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  symm
  have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2.le
  rw [riemannLiouvilleIntegral_def, ← Measure.restrict_restrict_of_subset hsub,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  by_cases hst : s < t
  · simp [hst, show s ∈ Ioo a t from ⟨hs.1, hst⟩]
  · simp [hst, show s ∉ Ioo a t from fun h0 ↦ hst h0.2]

/-- `Property 2.4` (left-sided, almost-everywhere form): for $0 < \alpha < 1$, $y \in L^1(a, b)$,
and an absolutely continuous representative $g \in AC[a, b]$ agreeing with
$\mathcal{I}_{a^+}^{1-\alpha} y$ on $(a, b]$,
$$\mathcal{I}_{a^+}^\alpha \mathcal{D}_{a^+}^\alpha y(t) =
  y(t) - \frac{(t - a)^{\alpha - 1}}{\Gamma(\alpha)} g(a)$$
for almost every $t \in (a, b)$. -/
theorem leftRLIntegral_leftRLDeriv_ae [FiniteDimensional ℝ E] {α a b : ℝ} {y g : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hab : a < b)
    (hy : IntegrableOn y (Ioo a b))
    (hg_ac : AbsolutelyContinuousOnInterval g a b)
    (hyg : EqOn (leftRLIntegral (1 - α) a y) g (Ioc a b)) :
    ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      leftRLIntegral α a (leftRLDeriv 1 α a y) t =
        y t - ((t - a) ^ (α - 1) / Real.Gamma α) • g a := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hderiv_eq : EqOn (leftRLDeriv 1 α a y) (deriv g) (Ioo a b) := fun s hs ↦ by
    rw [leftRLDeriv_one_eq, riemannLiouvilleDeriv_def]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    exact hyg ⟨hu.1, hu.2.le⟩
  have hdg_int : IntegrableOn (deriv g) (Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      hg_ac.intervalIntegrable_deriv_of_finiteDimensional
  have hpow_int :
      IntegrableOn (fun t : ℝ ↦ ((t - a) ^ (α - 1) / Real.Gamma α) • g a) (Ioo a b) := by
    have hr : IntegrableOn (fun t : ℝ ↦ (t - a) ^ (α - 1)) (Ioo a b) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp (by
        simpa [sub_self, sub_add_cancel] using
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)
            (a := 0) (b := b - a)).comp_sub_right a)
    exact (hr.div_const (Real.Gamma α)).smul_const (g a)
  let h : ℝ → E := fun t ↦
    leftRLIntegral α a (leftRLDeriv 1 α a y) t -
      (y t - ((t - a) ^ (α - 1) / Real.Gamma α) • g a)
  have hrl_eq : EqOn (leftRLIntegral α a (leftRLDeriv 1 α a y))
      (riemannLiouvilleIntegral α a (deriv g)) (Ioo a b) := fun x hx ↦
    riemannLiouvilleIntegral_congr fun s hs ↦ hderiv_eq ⟨hs.1, hs.2.trans hx.2⟩
  have hrl_int : IntegrableOn (leftRLIntegral α a (leftRLDeriv 1 α a y)) (Ioo a b) :=
    (integrableOn_riemannLiouvilleIntegral_of_integrableOn hα0 hab hdg_int).congr_fun
      hrl_eq.symm measurableSet_Ioo
  have hh_int : IntegrableOn h (Ioo a b) := hrl_int.sub (hy.sub hpow_int)
  have hI1_zero : ∀ x ∈ Ioo a b, ∫ t in a..x, h t = 0 := fun x hx ↦ by
    have hax : a < x := hx.1
    have hsub : Ioo a x ⊆ Ioo a b := Ioo_subset_Ioo_right hx.2.le
    rw [intervalIntegral.integral_of_le hax.le, integral_Ioc_eq_integral_Ioo]
    have h1 : (∫ t in Ioo a x, leftRLIntegral α a (leftRLDeriv 1 α a y) t) =
        riemannLiouvilleIntegral α a g x - ((x - a) ^ α / Real.Gamma (α + 1)) • g a := by
      rw [setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hrl_eq (hsub hs),
        ← riemannLiouvilleIntegral_one,
        riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn one_pos hα0
          (by linarith) hax.le (hdg_int.mono_set hsub),
        add_comm (1 : ℝ) α,
        ← riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn hα0 one_pos
          (by linarith) hax.le (hdg_int.mono_set hsub)]
      have hftc : EqOn (riemannLiouvilleIntegral 1 a (deriv g)) (fun s ↦ g s - g a) (Ioo a x) :=
        fun s hs ↦ by
          rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hs.1.le]
          have hu : uIcc a s ⊆ uIcc a b := by
            rw [uIcc_of_le hs.1.le, uIcc_of_le hab.le]
            exact Icc_subset_Icc_right (hs.2.le.trans hx.2.le)
          exact (hg_ac.mono hu).integral_deriv_eq_sub_of_finiteDimensional
      have hg_cont : ContinuousOn g (Icc a x) := by
        simpa [uIcc_of_le hab.le] using hg_ac.continuousOn.mono
          (by rw [uIcc_of_le hab.le]; exact Icc_subset_Icc_right hx.2.le)
      rw [riemannLiouvilleIntegral_congr hftc,
        show (fun s : ℝ ↦ g s - g a) = g - fun _ ↦ g a from rfl,
        riemannLiouvilleIntegral_sub (hg_cont.riemannLiouvilleIntegrable hα0)
          (continuousOn_const.riemannLiouvilleIntegrable hα0),
        riemannLiouvilleIntegral_const hα0 hax.le (g a)]
    have h2 : (∫ t in Ioo a x, y t) = riemannLiouvilleIntegral α a g x := by
      rw [← riemannLiouvilleIntegral_one, show (1 : ℝ) = α + (1 - α) by ring,
        ← riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn hα0 h1α
          (by linarith) hax.le (hy.mono_set hsub)]
      exact riemannLiouvilleIntegral_congr fun s hs ↦ hyg ⟨hs.1, hs.2.le.trans hx.2.le⟩
    have h3 : (∫ t in Ioo a x, ((t - a) ^ (α - 1) / Real.Gamma α) • g a) =
        ((x - a) ^ α / Real.Gamma (α + 1)) • g a := by
      rw [integral_smul_const, integral_div, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hax.le]
      have hint := intervalIntegral.integral_comp_sub_right
        (fun u : ℝ ↦ u ^ (α - 1)) a (a := a) (b := x)
      rw [sub_self, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
        Real.zero_rpow hα0.ne', sub_zero] at hint
      rw [hint, Real.Gamma_add_one hα0.ne', div_div, mul_comm α]
    have hsub_int : ∫ t in Ioo a x, h t =
        (∫ t in Ioo a x, leftRLIntegral α a (leftRLDeriv 1 α a y) t) -
          ((∫ t in Ioo a x, y t) - ∫ t in Ioo a x, ((t - a) ^ (α - 1) / Real.Gamma α) • g a) := by
      have hsub1 : IntegrableOn (fun t ↦ y t - ((t - a) ^ (α - 1) / Real.Gamma α) • g a)
          (Ioo a x) := (hy.mono_set hsub).sub (hpow_int.mono_set hsub)
      dsimp only [h]
      rw [integral_sub (hrl_int.mono_set hsub) hsub1,
        integral_sub (hy.mono_set hsub) (hpow_int.mono_set hsub)]
    rw [hsub_int, h1, h2, h3, sub_self]
  have hh_ii : IntervalIntegrable h volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hh_int
  have hae := hh_ii.ae_hasDerivAt_integral
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae] with t ht hmem
  have hd_h : HasDerivAt (fun x ↦ ∫ s in a..x, h s) (h t) t :=
    ht (by rw [uIcc_of_le hab.le]; exact ⟨hmem.1.le, hmem.2.le⟩) a left_mem_uIcc
  have hd_0 : HasDerivAt (fun x ↦ ∫ s in a..x, h s) 0 t := by
    refine (hasDerivAt_const t (0 : E)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with x hx using hI1_zero x hx
  exact sub_eq_zero.mp (hd_h.unique hd_0)

/-- `Property 2.4` (pointwise continuous form): under the hypotheses of
`leftRLIntegral_leftRLDeriv_ae`, at every $t \in (a, b)$ where both $y$ and
$\mathcal{I}_{a^+}^\alpha \mathcal{D}_{a^+}^\alpha y$ are continuous, the inversion identity holds
pointwise. -/
theorem leftRLIntegral_leftRLDeriv_of_continuousOn [FiniteDimensional ℝ E] {α a b : ℝ} {y g : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hab : a < b)
    (hy : IntegrableOn y (Ioo a b))
    (hg_ac : AbsolutelyContinuousOnInterval g a b)
    (hyg : EqOn (leftRLIntegral (1 - α) a y) g (Ioc a b))
    (hy_cont : ContinuousOn y (Ioo a b))
    (hrl_cont : ContinuousOn (leftRLIntegral α a (leftRLDeriv 1 α a y)) (Ioo a b))
    {t : ℝ} (ht : t ∈ Ioo a b) :
    leftRLIntegral α a (leftRLDeriv 1 α a y) t =
      y t - ((t - a) ^ (α - 1) / Real.Gamma α) • g a := by
  have hae := leftRLIntegral_leftRLDeriv_ae hα0 hα1 hab hy hg_ac hyg
  have hpow_cont : ContinuousOn (fun s : ℝ ↦ ((s - a) ^ (α - 1) / Real.Gamma α) • g a) (Ioo a b) :=
    ((ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const)
      fun s (hs : s ∈ Ioo a b) ↦ Or.inl (sub_pos.mpr hs.1).ne').div_const _).smul continuousOn_const
  let diff : ℝ → E := fun s ↦
    leftRLIntegral α a (leftRLDeriv 1 α a y) s - (y s - ((s - a) ^ (α - 1) / Real.Gamma α) • g a)
  have hdiff_cont : ContinuousOn diff (Ioo a b) := hrl_cont.sub (hy_cont.sub hpow_cont)
  by_contra hne
  have hne' : diff t ≠ 0 := sub_ne_zero.mpr hne
  have hopen : IsOpen (Ioo a b ∩ {s : ℝ | diff s ≠ 0}) := by
    have hcont_at : ∀ s ∈ Ioo a b, ContinuousAt diff s := fun s hs ↦
      hdiff_cont.continuousAt (isOpen_Ioo.mem_nhds hs)
    rw [isOpen_iff_mem_nhds]
    intro s ⟨hs_ioo, hs_ne⟩
    have h1 := (hcont_at s hs_ioo).eventually (isOpen_ne.mem_nhds hs_ne)
    exact Filter.inter_mem (isOpen_Ioo.mem_nhds hs_ioo) h1
  have hpos : 0 < volume (Ioo a b ∩ {s : ℝ | diff s ≠ 0}) :=
    hopen.measure_pos volume ⟨t, ht, hne'⟩
  have hzero : volume (Ioo a b ∩ {s : ℝ | diff s ≠ 0}) = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo] at hae
    have hsub : Ioo a b ∩ {s : ℝ | diff s ≠ 0} ⊆
        {s : ℝ | ¬ (s ∈ Ioo a b → leftRLIntegral α a (leftRLDeriv 1 α a y) s =
          y s - ((s - a) ^ (α - 1) / Real.Gamma α) • g a)} := fun s ⟨hs1, hs2⟩ h ↦
      hs2 (sub_eq_zero.mpr (h hs1))
    exact measure_mono_null hsub hae
  exact hpos.ne' hzero

private lemma absolutelyContinuousOnInterval_comp_sub [FiniteDimensional ℝ E] {a b : ℝ} {g : ℝ → E}
    (hab : a ≤ b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun s ↦ g (a + b - s)) a b := by
  have hdg : IntervalIntegrable (deriv g) volume a b :=
    hg.intervalIntegrable_deriv_of_finiteDimensional
  have href : IntervalIntegrable (fun s : ℝ ↦ -(deriv g (a + b - s))) volume a b := by
    have h1 : IntervalIntegrable (fun x : ℝ ↦ deriv g (a + b - x)) volume a b := by
      simpa [add_sub_cancel_left, add_sub_cancel_right] using (hdg.comp_sub_left (a + b)).symm
    exact h1.neg
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ g b) a b :=
    (LipschitzWith.const (g b)).lipschitzOnWith.absolutelyContinuousOnInterval
  refine (hconst.add (href.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr
    fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  simp only [Pi.add_apply]
  have hsub : uIcc (a + b - t) b ⊆ uIcc a b := by
    rw [uIcc_of_le (by linarith [ht.1]), uIcc_of_le hab]
    exact Icc_subset_Icc_left (by linarith [ht.2])
  have hftc := (hg.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
  have hcov : ∫ s in a..t, -(deriv g (a + b - s)) = -(∫ u in (a + b - t)..b, deriv g u) := by
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left (deriv g) (a + b), add_sub_cancel_left]
  rw [hcov, hftc]
  abel

/-- `Property 2.4` (right-sided, almost-everywhere form): for $0 < \alpha < 1$, $y \in L^1(a, b)$,
and an absolutely continuous representative $g \in AC[a, b]$ agreeing with
$\mathcal{I}_{b^-}^{1-\alpha} y$ on $[a, b)$,
$$\mathcal{I}_{b^-}^\alpha \mathcal{D}_{b^-}^\alpha y(t) =
  y(t) - \frac{(b - t)^{\alpha - 1}}{\Gamma(\alpha)} g(b)$$
for almost every $t \in (a, b)$. -/
theorem rightRLIntegral_rightRLDeriv_ae [FiniteDimensional ℝ E] {α a b : ℝ} {y g : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hab : a < b)
    (hy : IntegrableOn y (Ioo a b))
    (hg_ac : AbsolutelyContinuousOnInterval g a b)
    (hyg : EqOn (rightRLIntegral (1 - α) b y) g (Ico a b)) :
    ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      rightRLIntegral α b (rightRLDeriv 1 α b y) t =
        y t - ((b - t) ^ (α - 1) / Real.Gamma α) • g b := by
  let y_ref : ℝ → E := fun s ↦ y (a + b - s)
  let g_ref : ℝ → E := fun s ↦ g (a + b - s)
  have hy_ref : IntegrableOn y_ref (Ioo a b) := by
    have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hy
    have h2 : IntervalIntegrable y_ref volume a b := by
      simpa [y_ref, add_sub_cancel_left, add_sub_cancel_right] using (h1.comp_sub_left (a + b)).symm
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp h2
  have hg_ref_ac : AbsolutelyContinuousOnInterval g_ref a b :=
    absolutelyContinuousOnInterval_comp_sub hab.le hg_ac
  have hyg_ref : EqOn (leftRLIntegral (1 - α) a y_ref) g_ref (Ioc a b) := fun s hs ↦ by
    have hmem : a + b - s ∈ Ico a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have href := riemannLiouvilleIntegralRight_eq_left_comp_sub (1 - α) a b y (a + b - s)
    rw [show a + b - (a + b - s) = s by ring] at href
    simpa only [leftRLIntegral_def, rightRLIntegral_def, y_ref, g_ref] using
      href.symm.trans (hyg hmem)
  have hae_ref := leftRLIntegral_leftRLDeriv_ae hα0 hα1 hab hy_ref hg_ref_ac hyg_ref
  rw [ae_restrict_iff' measurableSet_Ioo] at hae_ref ⊢
  have hae_comp :=
    (Measure.measurePreserving_sub_left volume (a + b)).quasiMeasurePreserving.ae hae_ref
  filter_upwards [hae_comp] with t ht hmem
  have ht' : a + b - t ∈ Ioo a b := ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have heq := ht ht'
  have h1 : leftRLIntegral α a (leftRLDeriv 1 α a y_ref) (a + b - t) =
      rightRLIntegral α b (rightRLDeriv 1 α b y) t := by
    rw [rightRLIntegral_def, riemannLiouvilleIntegralRight_eq_left_comp_sub α a b _ t,
      leftRLIntegral_def]
    exact riemannLiouvilleIntegral_congr fun s _ ↦ by
      rw [rightRLDeriv_def,
        riemannLiouvilleDerivRightOrder_eq_left_comp_sub 1 α a b y (a + b - s),
        show a + b - (a + b - s) = s by ring, leftRLDeriv_def]
  rw [h1] at heq
  simpa [y_ref, g_ref, show a + b - t - a = b - t by ring] using heq

/-- `Property 2.5` (left-sided, $0 < \alpha < 1$): for $0 < \alpha < 1$ and $y \in AC[a, b]$
($a \le b$), every $t \in [a, b]$ satisfies
$\mathcal{I}_{a^+}^\alpha ({}^c\mathcal{D}_{a^+}^\alpha y)(t) = y(t) - y(a)$. -/
theorem leftRLIntegral_leftCaputoDeriv_of_ac [FiniteDimensional ℝ E] {α a b t : ℝ} {y : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hac : AbsolutelyContinuousOnInterval y a b) (ht : t ∈ Icc a b) :
    leftRLIntegral α a (leftCaputoDeriv 1 α a y) t = y t - y a := by
  have hcongr : leftRLIntegral α a (leftCaputoDeriv 1 α a y) t =
      riemannLiouvilleIntegral α a (caputoDeriv α a y) t :=
    riemannLiouvilleIntegral_congr fun s _ ↦ leftCaputoDeriv_one_eq α a y s
  rw [hcongr]
  exact ODE.riemannLiouvilleIntegral_caputoDeriv_of_ac hα0 hα1 hac ht

/-- `Property 2.5` (order $\alpha = 1$ endpoint): for $y \in AC[a, b]$ ($a \le b$) and
$t \in [a, b]$, $\mathcal{I}_{a^+}^1(y')(t) = y(t) - y(a)$. -/
theorem leftRLIntegral_one_deriv_of_ac [FiniteDimensional ℝ E] {a b t : ℝ} {y : ℝ → E}
    (hac : AbsolutelyContinuousOnInterval y a b) (ht : t ∈ Icc a b) :
    leftRLIntegral 1 a (deriv y) t = y t - y a := by
  have hab : a ≤ b := ht.1.trans ht.2
  have hu : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
  rw [leftRLIntegral_def, riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.1]
  exact (hac.mono hu).integral_deriv_eq_sub_of_finiteDimensional

/-- `Property 2.5` (right-sided): for $0 < \alpha < 1$ and $y \in AC[a, b]$ ($a \le b$),
every $t \in [a, b]$ satisfies $\mathcal{I}_{b^-}^\alpha ({}^c\mathcal{D}_{b^-}^\alpha y)(t) =
y(t) - y(b)$. -/
theorem rightRLIntegral_rightCaputoDeriv_of_ac [FiniteDimensional ℝ E] {α a b t : ℝ} {y : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hac : AbsolutelyContinuousOnInterval y a b) (ht : t ∈ Icc a b) :
    rightRLIntegral α b (rightCaputoDeriv 1 α b y) t = y t - y b := by
  have hab : a ≤ b := ht.1.trans ht.2
  let y_ref : ℝ → E := fun s ↦ y (a + b - s)
  have hac_ref : AbsolutelyContinuousOnInterval y_ref a b :=
    absolutelyContinuousOnInterval_comp_sub hab hac
  rw [rightRLIntegral_def, riemannLiouvilleIntegralRight_eq_left_comp_sub α a b _ t]
  have hcongr : riemannLiouvilleIntegral α a (fun s ↦ rightCaputoDeriv 1 α b y (a + b - s))
      (a + b - t) = riemannLiouvilleIntegral α a (caputoDeriv α a y_ref) (a + b - t) :=
    riemannLiouvilleIntegral_congr fun s _ ↦ by
      rw [rightCaputoDeriv_def, caputoDerivRightOrder_eq_left_comp_sub 1 α a b y (a + b - s),
        show a + b - (a + b - s) = s by ring, caputoDerivOrder_one]
  rw [hcongr, ODE.riemannLiouvilleIntegral_caputoDeriv_of_ac hα0 hα1 hac_ref
    ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  simp [y_ref]

/-- `Property 2.6`: for $0 < \alpha < 1$, $f \in C^1([a, b])$, and $t \in (a, b)$,
$\mathcal{D}_{a^+}^\alpha f(t) = \frac{(t - a)^{-\alpha}}{\Gamma(1 - \alpha)} f(a) +
{}^c\mathcal{D}_{a^+}^\alpha f(t)$. -/
theorem leftRLDeriv_eq_leftCaputoDeriv_add [CompleteSpace E] {α a b t : ℝ} {f : ℝ → E}
    (_hα0 : 0 < α) (hα1 : α < 1) (hf : ContDiffOn ℝ 1 f (Icc a b)) (ht : t ∈ Ioo a b) :
    leftRLDeriv 1 α a f t =
      ((t - a) ^ (-α) / Real.Gamma (1 - α)) • f a + leftCaputoDeriv 1 α a f t := by
  rw [leftRLDeriv_one_eq, leftCaputoDeriv_one_eq,
    riemannLiouvilleDeriv_eq_caputoDeriv_add hα1 hf ht, add_comm]

end InversionProperties

/-! ### Mittag-Leffler Special Cases, Shift Identity, and Sectorial Asymptotics -/

/-- Special case Equation (2.8): $E_1(z) = e^z$. -/
theorem mittagLefflerOne_one (z : ℂ) : Complex.mittagLefflerOne 1 z = Complex.exp z :=
  Complex.mittagLefflerOne_one z

/-- Special case Equation (2.8): $E_2(w^2) = \cosh(w)$ (equivalently $E_2(z) = \cosh(\sqrt{z})$). -/
theorem mittagLefflerOne_two_sq (w : ℂ) : Complex.mittagLefflerOne 2 (w ^ 2) = Complex.cosh w := by
  rw [Complex.mittagLefflerOne_def, Complex.mittagLeffler_two_one_sq]

/-- Special case Equation (2.10): $E_{\delta, 1}(z) = E_\delta(z)$. -/
theorem mittagLeffler_one_right (δ z : ℂ) :
    Complex.mittagLeffler δ 1 z = Complex.mittagLefflerOne δ z := rfl

/-- Special case Equation (2.11): for $z \neq 0$, $E_{1, 2}(z) = \frac{e^z - 1}{z}$. -/
theorem mittagLeffler_one_two_eq {z : ℂ} (hz : z ≠ 0) :
    Complex.mittagLeffler 1 2 z = (Complex.exp z - 1) / z := by
  rw [eq_div_iff hz, mul_comm]
  exact Complex.mul_mittagLeffler_one_two z

/-- Special case Equation (2.11): for $w \neq 0$, $E_{2, 2}(w^2) = \frac{\sinh(w)}{w}$. -/
theorem mittagLeffler_two_two_sq_eq {w : ℂ} (hw : w ≠ 0) :
    Complex.mittagLeffler 2 2 (w ^ 2) = Complex.sinh w / w := by
  rw [eq_div_iff hw, mul_comm]
  exact Complex.mul_mittagLeffler_two_two_sq w

/-- Trigonometric specialization used in `Remark 1` (Equation (6.3)):
$E_{2, 1}(-w^2) = \cos(w)$. -/
theorem mittagLeffler_two_one_neg_sq (w : ℂ) :
    Complex.mittagLeffler 2 1 (-w ^ 2) = Complex.cos w :=
  Complex.mittagLeffler_two_one_neg_sq w

/-- Trigonometric specialization used in `Remark 1` (Equation (6.3)): for $w \neq 0$,
$E_{2, 2}(-w^2) = \frac{\sin(w)}{w}$. -/
theorem mittagLeffler_two_two_neg_sq_eq {w : ℂ} (hw : w ≠ 0) :
    Complex.mittagLeffler 2 2 (-w ^ 2) = Complex.sin w / w := by
  rw [eq_div_iff hw, mul_comm]
  exact Complex.mul_mittagLeffler_two_two_neg_sq w

/-- Real trigonometric specialization: $E_{2, 1}(-x^2) = \cos(x)$. -/
theorem real_mittagLeffler_two_one_neg_sq (x : ℝ) :
    Real.mittagLeffler 2 1 (-x ^ 2) = Real.cos x :=
  Real.mittagLeffler_two_one_neg_sq x

/-- Real trigonometric specialization: for $x \neq 0$, $E_{2, 2}(-x^2) = \frac{\sin(x)}{x}$. -/
theorem real_mittagLeffler_two_two_neg_sq_eq {x : ℝ} (hx : x ≠ 0) :
    Real.mittagLeffler 2 2 (-x ^ 2) = Real.sin x / x := by
  rw [eq_div_iff hx, mul_comm]
  exact Real.mul_mittagLeffler_two_two_neg_sq x

/-- `Property 2.7` (multiplicative form): $z E_{\delta, \delta}(z) = E_{\delta, 0}(z)$ for
$\mathrm{Re}(\delta) > 0$. -/
theorem mul_mittagLeffler_self_eq {δ : ℂ} (hδ : 0 < δ.re) (z : ℂ) :
    z * Complex.mittagLeffler δ δ z = Complex.mittagLeffler δ 0 z := by
  have h := Complex.mul_mittagLeffler_add_left hδ 0 z
  simpa using h

/-- `Property 2.7`: for $\mathrm{Re}(\delta) > 0$ and $z \neq 0$,
$E_{\delta, \delta}(z) = \frac{1}{z} E_{\delta, 0}(z)$. -/
theorem mittagLeffler_self_eq_inv_mul {δ : ℂ} (hδ : 0 < δ.re) {z : ℂ} (hz : z ≠ 0) :
    Complex.mittagLeffler δ δ z = z⁻¹ * Complex.mittagLeffler δ 0 z := by
  rw [← mul_mittagLeffler_self_eq hδ z, inv_mul_cancel_left₀ hz]

/-- Real parameter-shift identity: $x E_{\delta, \delta}(x) = E_{\delta, 0}(x)$ for $\delta > 0$. -/
theorem real_mul_mittagLeffler_self_eq {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    x * Real.mittagLeffler δ δ x = Real.mittagLeffler δ 0 x := by
  have h := Real.mul_mittagLeffler_add_left hδ 0 x
  simpa using h

/-- Exact algebraic Laurent-remainder decomposition of the Mittag-Leffler function:
for $\mathrm{Re}(\delta) > 0$, $\theta, z \in \mathbb{C}$ with $z \neq 0$, and every
$N \in \mathbb{N}$,
$$E_{\delta, \theta}(z) = -\sum_{k = 1}^{N} \frac{1}{\Gamma(\theta - \delta k) z^k} +
\frac{1}{z^N} E_{\delta, \theta - N\delta}(z).$$ -/
theorem mittagLeffler_eq_neg_sum_add_rem {δ : ℂ} (hδ : 0 < δ.re) (θ : ℂ)
    {z : ℂ} (hz : z ≠ 0) (N : ℕ) :
    Complex.mittagLeffler δ θ z =
      -(∑ k ∈ Finset.Icc 1 N, (Complex.Gamma (θ - δ * k) * z ^ k)⁻¹) +
        Complex.mittagLeffler δ (θ - δ * N) z / z ^ N := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hshift := Complex.mul_mittagLeffler_add_left hδ (θ - δ * ((N + 1 : ℕ) : ℂ)) z
    have hparam : δ + (θ - δ * ((N + 1 : ℕ) : ℂ)) = θ - δ * (N : ℂ) := by
      push_cast; ring
    rw [hparam] at hshift
    have hstep : Complex.mittagLeffler δ (θ - δ * (N : ℂ)) z / z ^ N =
        -(Complex.Gamma (θ - δ * ((N + 1 : ℕ) : ℂ)) * z ^ (N + 1))⁻¹ +
          Complex.mittagLeffler δ (θ - δ * ((N + 1 : ℕ) : ℂ)) z / z ^ (N + 1) := by
      have hzn : z ^ N ≠ 0 := pow_ne_zero N hz
      rw [div_eq_iff hzn]
      calc Complex.mittagLeffler δ (θ - δ * (N : ℂ)) z
          = z * Complex.mittagLeffler δ (θ - δ * (N : ℂ)) z / z := by
            rw [mul_div_cancel_left₀ _ hz]
        _ = (Complex.mittagLeffler δ (θ - δ * ((N + 1 : ℕ) : ℂ)) z -
              (Complex.Gamma (θ - δ * ((N + 1 : ℕ) : ℂ)))⁻¹) / z := by
            rw [hshift]
        _ = (-(Complex.Gamma (θ - δ * ((N + 1 : ℕ) : ℂ)) * z ^ (N + 1))⁻¹ +
              Complex.mittagLeffler δ (θ - δ * ((N + 1 : ℕ) : ℂ)) z / z ^ (N + 1)) * z ^ N := by
            field_simp [hz, hzn]
            ring
    rw [ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), hstep]
    ring

/-- `Property 2.8` (first branch of Equation (2.12)): for $\delta > 0$,
$\mu \in (\frac{\delta \pi}{2}, \min(\pi, \delta \pi))$ (which implies $\delta < 2$),
$\theta \in \mathbb{C}$, and every $N \in \mathbb{N}$, there exists $C > 0$ such that for all
$z \in \mathbb{C}$ with $1 \le \|z\|$ and $|\arg(z)| \le \mu$,
$$\left\|E_{\delta, \theta}(z) - \frac{1}{\delta} z^{(1 - \theta)/\delta} \exp(z^{1/\delta}) +
\sum_{k = 1}^{N} \frac{1}{\Gamma(\theta - \delta k) z^k}\right\| \le
\frac{C}{\|z\|^{N + 1}}.$$ -/
theorem mittagLeffler_interior_asymptotic {δ : ℝ} (hδ0 : 0 < δ) (θ : ℂ)
    {μ : ℝ} (hμ₁ : Real.pi * δ / 2 < μ) (hμ₂ : μ < min Real.pi (Real.pi * δ)) (N : ℕ) :
    ∃ C > 0, ∀ z : ℂ, 1 ≤ ‖z‖ → |Complex.arg z| ≤ μ →
      ‖Complex.mittagLeffler (δ : ℂ) θ z - Complex.mittagLefflerExpLead (δ : ℂ) θ z +
        ∑ k ∈ Finset.Icc 1 N, (Complex.Gamma (θ - (δ : ℂ) * k) * z ^ k)⁻¹‖ ≤
        C / ‖z‖ ^ (N + 1) := by
  obtain ⟨C, hC, hbd⟩ :=
    Complex.exists_norm_mittagLeffler_sub_mittagLefflerExpLead_add_sum_le hδ0 θ hμ₁ hμ₂ N
  refine ⟨C, hC, fun z hz₁ hz_arg ↦ ?_⟩
  have hsum : (∑ k ∈ Finset.Icc 1 N, (Complex.Gamma (θ - (δ : ℂ) * k) * z ^ k)⁻¹) =
      ∑ k ∈ Finset.Icc 1 N, z ^ (-(k : ℤ)) / Complex.Gamma (θ - (δ : ℂ) * k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv, mul_inv, mul_comm]
  rw [hsum]
  exact hbd z hz₁ hz_arg

/-- `Property 2.8` (second branch of Equation (2.12)): for $\delta > 0$,
$\mu \in (\frac{\delta \pi}{2}, \min(\pi, \delta \pi))$ (which implies $\delta < 2$),
$\theta \in \mathbb{C}$, and every $N \in \mathbb{N}$, there exists $C > 0$ such that for all
$z \in \mathbb{C} \setminus \{0\}$ with $\mu \le |\arg(z)|$,
$$\left\|E_{\delta, \theta}(z) + \sum_{k = 1}^{N} \frac{1}{\Gamma(\theta - \delta k) z^k}\right\|
\le \frac{C}{\|z\|^{N + 1}}.$$ -/
theorem mittagLeffler_exterior_asymptotic {δ : ℝ} (hδ0 : 0 < δ) (θ : ℂ)
    {μ : ℝ} (hμ₁ : Real.pi * δ / 2 < μ) (hμ₂ : μ < min Real.pi (Real.pi * δ)) (N : ℕ) :
    ∃ C > 0, ∀ z : ℂ, z ≠ 0 → μ ≤ |Complex.arg z| →
      ‖Complex.mittagLeffler (δ : ℂ) θ z +
        ∑ k ∈ Finset.Icc 1 N, (Complex.Gamma (θ - (δ : ℂ) * k) * z ^ k)⁻¹‖ ≤
        C / ‖z‖ ^ (N + 1) := by
  obtain ⟨C, hC, hbd⟩ :=
    Complex.exists_norm_mittagLeffler_le_div_one_add_norm hδ0 (θ - (δ : ℂ) * N) hμ₁ hμ₂
  refine ⟨C, hC, fun z hz harg ↦ ?_⟩
  have hdec := mittagLeffler_eq_neg_sum_add_rem (δ := (δ : ℂ)) (by simpa using hδ0) θ hz N
  have hdiff : Complex.mittagLeffler (δ : ℂ) θ z +
      ∑ k ∈ Finset.Icc 1 N, (Complex.Gamma (θ - (δ : ℂ) * k) * z ^ k)⁻¹ =
      Complex.mittagLeffler (δ : ℂ) (θ - (δ : ℂ) * N) z / z ^ N := by
    linear_combination hdec
  rw [hdiff, norm_div, norm_pow]
  have hzn : 0 < ‖z‖ ^ N := pow_pos (norm_pos_iff.mpr hz) N
  have h1z : ‖z‖ ≤ 1 + ‖z‖ := by linarith
  calc ‖Complex.mittagLeffler (δ : ℂ) (θ - (δ : ℂ) * N) z‖ / ‖z‖ ^ N
      ≤ (C / (1 + ‖z‖)) / ‖z‖ ^ N :=
        div_le_div_of_nonneg_right (hbd z harg) hzn.le
    _ ≤ (C / ‖z‖) / ‖z‖ ^ N :=
        div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_left hC.le (norm_pos_iff.mpr hz) h1z) hzn.le
    _ = C / ‖z‖ ^ (N + 1) := by
        rw [div_div, pow_succ']

/-- Negative-real-axis specialization of `Property 2.8`: for $0 < \delta < 2$,
$\theta \in \mathbb{R}$, and every $N \in \mathbb{N}$, there exists $C > 0$ such that for all
$\xi > 0$,
$$\left|E_{\delta, \theta}(-\xi) +
\sum_{k = 1}^{N} \frac{(-1)^k}{\Gamma(\theta - \delta k) \xi^k}\right| \le
\frac{C}{\xi^{N + 1}}.$$ -/
theorem mittagLeffler_neg_asymptotic {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) (θ : ℝ) (N : ℕ) :
    ∃ C > 0, ∀ ξ : ℝ, 0 < ξ →
      |Real.mittagLeffler δ θ (-ξ) +
        ∑ k ∈ Finset.Icc 1 N, ((-1 : ℝ) ^ k / (Real.Gamma (θ - δ * k) * ξ ^ k))| ≤
        C / ξ ^ (N + 1) := by
  let μ : ℝ := (Real.pi * δ / 2 + min Real.pi (Real.pi * δ)) / 2
  have hlt : Real.pi * δ / 2 < min Real.pi (Real.pi * δ) :=
    lt_min (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hμ₁ : Real.pi * δ / 2 < μ := by dsimp [μ]; linarith
  have hμ₂ : μ < min Real.pi (Real.pi * δ) := by dsimp [μ]; linarith
  obtain ⟨C, hC, hbd⟩ := mittagLeffler_exterior_asymptotic hδ0 (θ : ℂ) hμ₁ hμ₂ N
  refine ⟨C, hC, fun ξ hξ ↦ ?_⟩
  have hz : ((-ξ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hξ.ne')
  have harg : μ ≤ |Complex.arg ((-ξ : ℝ) : ℂ)| := by
    rw [Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hξ), abs_of_pos Real.pi_pos]
    exact (lt_of_lt_of_le hμ₂ (min_le_left _ _)).le
  have hspec := hbd ((-ξ : ℝ) : ℂ) hz harg
  have hnorm_z : ‖((-ξ : ℝ) : ℂ)‖ = ξ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hξ]
  have hcast : (((Real.mittagLeffler δ θ (-ξ) +
      ∑ k ∈ Finset.Icc 1 N, ((-1 : ℝ) ^ k / (Real.Gamma (θ - δ * k) * ξ ^ k)) : ℝ)) : ℂ) =
      Complex.mittagLeffler (δ : ℂ) (θ : ℂ) ((-ξ : ℝ) : ℂ) +
        ∑ k ∈ Finset.Icc 1 N,
          (Complex.Gamma ((θ : ℂ) - (δ : ℂ) * k) * ((-ξ : ℝ) : ℂ) ^ k)⁻¹ := by
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hG : ((Real.Gamma (θ - δ * (k : ℝ)) : ℝ) : ℂ) =
        Complex.Gamma ((θ : ℂ) - (δ : ℂ) * (k : ℂ)) := by
      rw [← Complex.Gamma_ofReal]; push_cast; rfl
    have hneg1 : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
      rw [← inv_pow, inv_neg, inv_one]
    rw [hG, neg_eq_neg_one_mul (ξ : ℂ), mul_pow, mul_inv,
      mul_inv, hneg1, div_eq_mul_inv]
    ring
  rw [← hcast, Complex.norm_real, Real.norm_eq_abs, hnorm_z] at hspec
  exact hspec

end Papers.arxiv_1712_09894
