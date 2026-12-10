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

public import Papers.arxiv_1703_04942.Preliminaries.TemperedSobolev

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# Schwartz-Space Representations of Whole-Line Tempered Fractional Operators

Formalizes the Schwartz-space pointwise identities, differentiation formulas, and $L^2$-to-Weyl
coincidences for whole-line tempered fractional integrals and derivatives from Section 2.2
(`L385–L444`) of Chen–Shen–Wang (`arXiv:1703.04942`).

## Main declarations

* `temperedDiffLeftCLM` and `temperedDiffRightCLM`: continuous linear differential operators
  $D + \lambda$ and $\lambda - D$ on `𝓢(ℝ, ℂ)`, with angular-Fourier symbols
  $(\lambda + i\omega)^k$ and $(\lambda - i\omega)^k$ and exponential-conjugation formulas.
* `memTemperedSobolev_schwartz`: every Schwartz function lies in $W_\lambda^{\mu, 2}(\mathbb{R})$
  for all $\mu \in \mathbb{R}$ and $\lambda > 0$.
* `hasDerivAt_temperedIntegralLeftInf_schwartz` and
  `iteratedDeriv_exp_mul_temperedIntegralLeftInf_schwartz`: commuting `deriv` and
  $e^{-\lambda x} \frac{d^k}{dx^k}(e^{\lambda x} \cdot)$ past
  ${}_{-\infty}\mathrm{I}_x^{\mu, \lambda}$ on `𝓢(ℝ, ℂ)`.
* `coeFn_temperedDerivLeftInfLp_schwartz_eq_weyl`,
  `temperedDerivLeftInfLp_schwartz_eq_integral_diff`,
  `coeFn_temperedDerivRightInfLp_schwartz_eq_weyl`, and
  `temperedDerivLeftInfLp_nat_schwartz` / `temperedDerivRightInfLp_nat_schwartz`.

## Source correspondence (`final_submitted.tex`, `arXiv:1703.04942v1`)

* Proposition 2.1 (Eqs. `(2.24)–(2.25)`, `L385–L444`):
  `temperedDerivLeftInfLp_schwartz_eq_integral_diff`,
  `coeFn_temperedDerivLeftInfLp_schwartz_eq_weyl`,
  `coeFn_temperedDerivRightInfLp_schwartz_eq_weyl`.
-/

public section

noncomputable section

open Complex Filter Finset FourierTransform MeasureTheory Set
open scoped Convolution ENNReal InnerProductSpace Real SchwartzMap Topology

namespace Papers.arxiv_1703_04942

section SchwartzOperators

/-- Left-sided tempered differential operator $(D + \lambda) g = g' + \lambda g$ on `𝓢(ℝ, ℂ)`. -/
def temperedDiffLeftCLM (lam : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.derivCLM ℂ ℂ + (lam : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)

/-- Right-sided tempered differential operator $(\lambda - D) g = \lambda g - g'$ on `𝓢(ℝ, ℂ)`. -/
def temperedDiffRightCLM (lam : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (lam : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) - SchwartzMap.derivCLM ℂ ℂ

@[simp]
lemma temperedDiffLeftCLM_apply (lam : ℝ) (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    temperedDiffLeftCLM lam g x = deriv g x + (lam : ℂ) * g x := by rfl

@[simp]
lemma temperedDiffRightCLM_apply (lam : ℝ) (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    temperedDiffRightCLM lam g x = (lam : ℂ) * g x - deriv g x := by
  simp [temperedDiffRightCLM]

private lemma angularFourier_add_fn {u v : ℝ → ℂ} (hu : Integrable u volume)
    (hv : Integrable v volume) (ω : ℝ) :
    angularFourier (u + v) ω = angularFourier u ω + angularFourier v ω := by
  simp only [angularFourier_def, Pi.add_apply, mul_add]
  refine integral_add ?_ ?_
  · exact hu.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun x ↦ by
      rw [show -(Complex.I * (ω : ℂ) * (x : ℂ)) = (-(ω * x) : ℝ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I])
  · exact hv.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun x ↦ by
      rw [show -(Complex.I * (ω : ℂ) * (x : ℂ)) = (-(ω * x) : ℝ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I])

private lemma angularFourier_smul_fn (c : ℂ) (u : ℝ → ℂ) (ω : ℝ) :
    angularFourier (c • u) ω = c * angularFourier u ω := by
  simp only [angularFourier_def, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  ring

/-- Angular Fourier transform of `deriv g` for `g : 𝓢(ℝ, ℂ)`:
$\mathscr{F}[g'](\omega) = i\omega \mathscr{F}[g](\omega)$. -/
theorem angularFourier_deriv_schwartz (g : 𝓢(ℝ, ℂ)) (ω : ℝ) :
    angularFourier (deriv g) ω = Complex.I * (ω : ℂ) * angularFourier g ω := by
  have hd : Integrable (deriv (g : ℝ → ℂ)) volume := by
    simpa only [show deriv (g : ℝ → ℂ) = ⇑(SchwartzMap.derivCLM ℂ ℂ g) from rfl] using
      (SchwartzMap.derivCLM ℂ ℂ g).integrable
  rw [angularFourier_eq_fourier, angularFourier_eq_fourier,
    Real.fourier_deriv g.integrable g.differentiable hd]
  dsimp only
  rw [smul_eq_mul]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  congr 1; push_cast; field_simp [hpi]

/-- Angular Fourier transform of `temperedDiffLeftCLM lam g`:
$\mathscr{F}[(D + \lambda) g](\omega) = (\lambda + i\omega) \mathscr{F}[g](\omega)$. -/
theorem angularFourier_temperedDiffLeftCLM (lam : ℝ) (g : 𝓢(ℝ, ℂ)) (ω : ℝ) :
    angularFourier (temperedDiffLeftCLM lam g) ω =
      ((lam : ℂ) + Complex.I * (ω : ℂ)) * angularFourier g ω := by
  have hd : Integrable (deriv (g : ℝ → ℂ)) volume := by
    simpa only [show deriv (g : ℝ → ℂ) = ⇑(SchwartzMap.derivCLM ℂ ℂ g) from rfl] using
      (SchwartzMap.derivCLM ℂ ℂ g).integrable
  have hfn : (⇑(temperedDiffLeftCLM lam g) : ℝ → ℂ) =
      deriv (g : ℝ → ℂ) + (lam : ℂ) • (g : ℝ → ℂ) := by
    ext x; simp [temperedDiffLeftCLM_apply]
  rw [hfn, angularFourier_add_fn hd (g.integrable.smul _),
    angularFourier_smul_fn, angularFourier_deriv_schwartz]
  ring

/-- Angular Fourier transform of `temperedDiffRightCLM lam g`:
$\mathscr{F}[(\lambda - D) g](\omega) = (\lambda - i\omega) \mathscr{F}[g](\omega)$. -/
theorem angularFourier_temperedDiffRightCLM (lam : ℝ) (g : 𝓢(ℝ, ℂ)) (ω : ℝ) :
    angularFourier (temperedDiffRightCLM lam g) ω =
      ((lam : ℂ) - Complex.I * (ω : ℂ)) * angularFourier g ω := by
  have hd : Integrable (deriv (g : ℝ → ℂ)) volume := by
    simpa only [show deriv (g : ℝ → ℂ) = ⇑(SchwartzMap.derivCLM ℂ ℂ g) from rfl] using
      (SchwartzMap.derivCLM ℂ ℂ g).integrable
  have hfn : (⇑(temperedDiffRightCLM lam g) : ℝ → ℂ) =
      (lam : ℂ) • (g : ℝ → ℂ) + (-1 : ℂ) • deriv (g : ℝ → ℂ) := by
    ext x; simp [temperedDiffRightCLM_apply]; ring
  rw [hfn, angularFourier_add_fn (g.integrable.smul _) (hd.smul _),
    angularFourier_smul_fn, angularFourier_smul_fn, angularFourier_deriv_schwartz]
  ring

/-- Iterated angular Fourier transform for `(temperedDiffLeftCLM lam) ^ k`. -/
theorem angularFourier_temperedDiffLeftCLM_pow (lam : ℝ) (k : ℕ) (g : 𝓢(ℝ, ℂ)) (ω : ℝ) :
    angularFourier ((temperedDiffLeftCLM lam ^ k) g) ω =
      ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ k * angularFourier g ω := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change angularFourier (temperedDiffLeftCLM lam ((temperedDiffLeftCLM lam ^ k) g)) ω = _
    rw [angularFourier_temperedDiffLeftCLM, ih, pow_succ']
    ring

/-- Iterated angular Fourier transform for `(temperedDiffRightCLM lam) ^ k`. -/
theorem angularFourier_temperedDiffRightCLM_pow (lam : ℝ) (k : ℕ) (g : 𝓢(ℝ, ℂ)) (ω : ℝ) :
    angularFourier ((temperedDiffRightCLM lam ^ k) g) ω =
      ((lam : ℂ) - Complex.I * (ω : ℂ)) ^ k * angularFourier g ω := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change angularFourier (temperedDiffRightCLM lam ((temperedDiffRightCLM lam ^ k) g)) ω = _
    rw [angularFourier_temperedDiffRightCLM, ih, pow_succ']
    ring

private lemma hasDerivAt_exp_mul_deriv {c : ℂ} {f : ℝ → ℂ} {x : ℝ} {f' : ℂ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ)) * f y)
      (Complex.exp (c * (x : ℂ)) * (f' + c * f x)) x := by
  have he : HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ)))
      (Complex.exp (c * (x : ℂ)) * c) x := by
    have hl : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
    simpa [mul_comm] using hl.cexp
  convert he.mul hf using 1
  ring

/-- Exponential-conjugation identity:
$(D + \lambda)^k g(x) = e^{-\lambda x} \frac{d^k}{dx^k}(e^{\lambda x} g(x))$
for `g : 𝓢(ℝ, ℂ)`. -/
theorem temperedDiffLeftCLM_pow_eq_exp_iteratedDeriv (lam : ℝ) (k : ℕ) (g : 𝓢(ℝ, ℂ)) :
    (⇑((temperedDiffLeftCLM lam ^ k) g) : ℝ → ℂ) = fun x : ℝ ↦
      Complex.exp (-(lam : ℂ) * (x : ℂ)) *
        iteratedDeriv k (fun y : ℝ ↦ Complex.exp ((lam : ℂ) * (y : ℂ)) * g y) x := by
  induction k with
  | zero =>
    ext x
    simp [← mul_assoc, ← Complex.exp_add]
  | succ k ih =>
    ext x
    rw [pow_succ']
    change temperedDiffLeftCLM lam ((temperedDiffLeftCLM lam ^ k) g) x = _
    rw [temperedDiffLeftCLM_apply]
    have hfn : (fun y : ℝ ↦
          Complex.exp ((lam : ℂ) * (y : ℂ)) * ((temperedDiffLeftCLM lam ^ k) g) y) =
        iteratedDeriv k (fun y : ℝ ↦ Complex.exp ((lam : ℂ) * (y : ℂ)) * g y) := by
      ext y
      rw [ih]
      simp [← mul_assoc, ← Complex.exp_add]
    rw [iteratedDeriv_succ, ← hfn,
      (hasDerivAt_exp_mul_deriv (((temperedDiffLeftCLM lam ^ k) g).hasDerivAt x)).deriv,
      ← mul_assoc, ← Complex.exp_add]
    simp

/-- Exponential-conjugation identity for the right-sided operator:
$(\lambda - D)^k g(x) = (-1)^k e^{\lambda x} \frac{d^k}{dx^k}(e^{-\lambda x} g(x))$
for `g : 𝓢(ℝ, ℂ)`. -/
theorem temperedDiffRightCLM_pow_eq_exp_iteratedDeriv (lam : ℝ) (k : ℕ) (g : 𝓢(ℝ, ℂ)) :
    (⇑((temperedDiffRightCLM lam ^ k) g) : ℝ → ℂ) = fun x : ℝ ↦
      (-1 : ℂ) ^ k * Complex.exp ((lam : ℂ) * (x : ℂ)) *
        iteratedDeriv k (fun y : ℝ ↦ Complex.exp (-(lam : ℂ) * (y : ℂ)) * g y) x := by
  induction k with
  | zero =>
    ext x
    simp [← mul_assoc, ← Complex.exp_add]
  | succ k ih =>
    ext x
    rw [pow_succ']
    change temperedDiffRightCLM lam ((temperedDiffRightCLM lam ^ k) g) x = _
    rw [temperedDiffRightCLM_apply]
    have hfn : (fun y : ℝ ↦ Complex.exp (-(lam : ℂ) * (y : ℂ)) *
          ((temperedDiffRightCLM lam ^ k) g) y) = fun y : ℝ ↦
        (-1 : ℂ) ^ k *
          iteratedDeriv k (fun z : ℝ ↦ Complex.exp (-(lam : ℂ) * (z : ℂ)) * g z) y := by
      ext y
      rw [ih]
      calc Complex.exp (-(lam : ℂ) * (y : ℂ)) * ((-1 : ℂ) ^ k *
            Complex.exp ((lam : ℂ) * (y : ℂ)) *
            iteratedDeriv k (fun z : ℝ ↦ Complex.exp (-(lam : ℂ) * (z : ℂ)) * g z) y)
          = (-1 : ℂ) ^ k * (Complex.exp (-(lam : ℂ) * (y : ℂ)) *
              Complex.exp ((lam : ℂ) * (y : ℂ))) *
              iteratedDeriv k (fun z : ℝ ↦ Complex.exp (-(lam : ℂ) * (z : ℂ)) * g z) y := by ring
        _ = (-1 : ℂ) ^ k *
              iteratedDeriv k (fun z : ℝ ↦ Complex.exp (-(lam : ℂ) * (z : ℂ)) * g z) y := by
            rw [← Complex.exp_add]; simp
    have hderiv_const : deriv (fun y : ℝ ↦ (-1 : ℂ) ^ k *
          iteratedDeriv k (fun z : ℝ ↦ Complex.exp (-(lam : ℂ) * (z : ℂ)) * g z) y) x =
        (-1 : ℂ) ^ k *
          iteratedDeriv (k + 1) (fun z : ℝ ↦ Complex.exp (-(lam : ℂ) * (z : ℂ)) * g z) x := by
      rw [iteratedDeriv_succ, deriv_const_mul_field']
    have hd : HasDerivAt (fun y : ℝ ↦ Complex.exp (-(lam : ℂ) * (y : ℂ)) *
          ((temperedDiffRightCLM lam ^ k) g) y)
        (Complex.exp (-(lam : ℂ) * (x : ℂ)) *
          (deriv ((temperedDiffRightCLM lam ^ k) g) x +
            -(lam : ℂ) * ((temperedDiffRightCLM lam ^ k) g) x)) x :=
      hasDerivAt_exp_mul_deriv (((temperedDiffRightCLM lam ^ k) g).hasDerivAt x)
    have hEq := congrFun (congrArg deriv hfn) x
    rw [hd.deriv, hderiv_const] at hEq
    calc (lam : ℂ) * ((temperedDiffRightCLM lam ^ k) g) x -
          deriv ((temperedDiffRightCLM lam ^ k) g) x
        = -(Complex.exp ((lam : ℂ) * (x : ℂ)) *
            (Complex.exp (-(lam : ℂ) * (x : ℂ)) *
              (deriv ((temperedDiffRightCLM lam ^ k) g) x +
                -(lam : ℂ) * ((temperedDiffRightCLM lam ^ k) g) x))) := by
          rw [← mul_assoc, ← Complex.exp_add]; simp; ring
      _ = -(Complex.exp ((lam : ℂ) * (x : ℂ)) * ((-1 : ℂ) ^ k *
            iteratedDeriv (k + 1) (fun z : ℝ ↦ Complex.exp (-(lam : ℂ) * (z : ℂ)) * g z) x)) := by
          rw [hEq]
      _ = (-1 : ℂ) ^ (k + 1) * Complex.exp ((lam : ℂ) * (x : ℂ)) *
            iteratedDeriv (k + 1) (fun z : ℝ ↦ Complex.exp (-(lam : ℂ) * (z : ℂ)) * g z) x := by
          rw [pow_succ]; ring

/-- Every Schwartz function belongs to $W_\lambda^{\mu, 2}(\mathbb{R})$ for all
$\mu \in \mathbb{R}$ and $\lambda > 0$. -/
theorem memTemperedSobolev_schwartz {μ lam : ℝ} (hlam : 0 < lam) (g : 𝓢(ℝ, ℂ)) :
    MemTemperedSobolev μ lam (g.toLp 2 volume) := by
  obtain ⟨n, hn⟩ := exists_nat_ge μ
  let gn : 𝓢(ℝ, ℂ) := (temperedDiffLeftCLM lam ^ n) g
  have hgn_F : (⇑(angularFourierLp (gn.toLp 2 volume)) : ℝ → ℂ) =ᵐ[volume]
      fun ω : ℝ ↦ ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ n *
        angularFourierLp (g.toLp 2 volume) ω := by
    have hto_n : gn.toLp 2 volume = (gn.memLp 2 volume).toLp gn :=
      Lp.ext ((gn.coeFn_toLp 2 volume).trans (gn.memLp 2 volume).coeFn_toLp.symm)
    have hto_g : g.toLp 2 volume = (g.memLp 2 volume).toLp g :=
      Lp.ext ((g.coeFn_toLp 2 volume).trans (g.memLp 2 volume).coeFn_toLp.symm)
    filter_upwards [coeFn_angularFourierLp_toLp gn.integrable (gn.memLp 2 volume),
      coeFn_angularFourierLp_toLp g.integrable (g.memLp 2 volume)] with ω h1 h2
    rw [hto_n, h1, hto_g, h2, angularFourier_temperedDiffLeftCLM_pow]
  rw [memTemperedSobolev_iff_angularFourierLp]
  have hbound : ∀ᵐ ω : ℝ,
      ‖((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ) *
          angularFourierLp (g.toLp 2 volume) ω‖ ≤
        lam ^ (μ - (n : ℝ)) * ‖angularFourierLp (gn.toLp 2 volume) ω‖ := by
    filter_upwards [hgn_F] with ω hω
    rw [hω, norm_mul, norm_mul]
    have hre : 0 < ‖(lam : ℂ) + Complex.I * (ω : ℂ)‖ := by
      rw [norm_pos_iff]
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    have hge : lam ≤ ‖(lam : ℂ) + Complex.I * (ω : ℂ)‖ := by
      have hr : ((lam : ℂ) + Complex.I * (ω : ℂ)).re = lam := by simp
      calc lam = |((lam : ℂ) + Complex.I * (ω : ℂ)).re| := by rw [hr, abs_of_pos hlam]
        _ ≤ ‖(lam : ℂ) + Complex.I * (ω : ℂ)‖ := Complex.abs_re_le_norm _
    have hpow_le : ‖((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ)‖ ≤
        lam ^ (μ - (n : ℝ)) * ‖((lam : ℂ) + Complex.I * (ω : ℂ)) ^ n‖ := by
      rw [Complex.norm_cpow_real, norm_pow, ← Real.rpow_natCast ‖_‖ n]
      calc ‖(lam : ℂ) + Complex.I * (ω : ℂ)‖ ^ μ
          = ‖(lam : ℂ) + Complex.I * (ω : ℂ)‖ ^ ((μ - (n : ℝ)) + (n : ℝ)) := by ring_nf
        _ = ‖(lam : ℂ) + Complex.I * (ω : ℂ)‖ ^ (μ - (n : ℝ)) *
              ‖(lam : ℂ) + Complex.I * (ω : ℂ)‖ ^ (n : ℝ) :=
            Real.rpow_add hre _ _
        _ ≤ lam ^ (μ - (n : ℝ)) * ‖(lam : ℂ) + Complex.I * (ω : ℂ)‖ ^ (n : ℝ) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos hlam hge (sub_nonpos.mpr hn))
              (Real.rpow_nonneg (norm_nonneg _) _)
    calc ‖((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ)‖ * ‖angularFourierLp (g.toLp 2 volume) ω‖
        ≤ (lam ^ (μ - (n : ℝ)) * ‖((lam : ℂ) + Complex.I * (ω : ℂ)) ^ n‖) *
            ‖angularFourierLp (g.toLp 2 volume) ω‖ :=
          mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
      _ = lam ^ (μ - (n : ℝ)) * (‖((lam : ℂ) + Complex.I * (ω : ℂ)) ^ n‖ *
            ‖angularFourierLp (g.toLp 2 volume) ω‖) := by ring
  have haes : AEStronglyMeasurable (fun ω : ℝ ↦
      ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ) * angularFourierLp (g.toLp 2 volume) ω)
      volume := by
    have hcont : Continuous (fun ω : ℝ ↦ ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ)) := by
      rw [continuous_iff_continuousAt]
      intro ω
      refine ContinuousAt.cpow (by fun_prop) continuousAt_const (Or.inl (by simpa using hlam))
    exact hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  have hgn_smul : MemLp (fun ω : ℝ ↦
      (lam ^ (μ - (n : ℝ))) • angularFourierLp (gn.toLp 2 volume) ω) 2 volume :=
    (Lp.memLp (angularFourierLp (gn.toLp 2 volume))).const_smul (lam ^ (μ - (n : ℝ)))
  refine hgn_smul.mono haes (hbound.mono fun ω hω ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hlam.le _)]
  exact hω

/-- Differentiation under the integral sign for `temperedIntegralLeftInf` on `𝓢(ℝ, ℂ)`:
for $\mu > 0$ and $\lambda > 0$,
$\frac{d}{dx} ({}_{-\infty}\mathrm{I}_x^{\mu, \lambda} g)(x) =
({}_{-\infty}\mathrm{I}_x^{\mu, \lambda} g')(x)$. -/
theorem hasDerivAt_temperedIntegralLeftInf_schwartz {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (g : 𝓢(ℝ, ℂ)) (x₀ : ℝ) :
    HasDerivAt (temperedIntegralLeftInf μ lam g)
      (temperedIntegralLeftInf μ lam (SchwartzMap.derivCLM ℂ ℂ g) x₀) x₀ := by
  let dg : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ g
  let M : ℝ := (SchwartzMap.seminorm ℝ 0 0) dg
  have hK_int : Integrable (temperedKernelReal μ lam) volume :=
    (integrable_temperedKernelReal hμ hlam).1
  let F : ℝ → ℝ → ℂ := fun x t ↦ (temperedKernelReal μ lam t : ℂ) * g (x - t)
  let F' : ℝ → ℝ → ℂ := fun x t ↦ (temperedKernelReal μ lam t : ℂ) * dg (x - t)
  have hF_eq : temperedIntegralLeftInf μ lam g = fun x ↦ ∫ t : ℝ, F x t :=
    temperedIntegralLeftInf_eq_conv_kernel μ lam g
  have hF'_eq : temperedIntegralLeftInf μ lam dg x₀ = ∫ t : ℝ, F' x₀ t := by
    rw [temperedIntegralLeftInf_eq_conv_kernel]
  have hF_meas : ∀ x : ℝ, AEStronglyMeasurable (F x) volume := fun x ↦
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hK_int.aestronglyMeasurable).mul
      (g.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hF_int : Integrable (F x₀) volume := by
    refine (hK_int.norm.mul_const ((SchwartzMap.seminorm ℝ 0 0) g)).mono' (hF_meas x₀)
      (.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (temperedKernelReal_nonneg hμ lam t)]
    exact mul_le_mul_of_nonneg_left (g.norm_le_seminorm ℝ _) (temperedKernelReal_nonneg hμ lam t)
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hK_int.aestronglyMeasurable).mul
      (dg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, ∀ x ∈ (univ : Set ℝ),
      ‖F' x t‖ ≤ temperedKernelReal μ lam t * M := .of_forall fun t x _ ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (temperedKernelReal_nonneg hμ lam t)]
    exact mul_le_mul_of_nonneg_left (dg.norm_le_seminorm ℝ _) (temperedKernelReal_nonneg hμ lam t)
  have h_diff : ∀ᵐ t ∂volume, ∀ x ∈ (univ : Set ℝ), HasDerivAt (fun y ↦ F y t) (F' x t) x :=
    .of_forall fun t x _ ↦ by
      have hh : HasDerivAt (fun y : ℝ ↦ y - t) 1 x := by
        simpa using (hasDerivAt_id x).sub_const t
      have hg : HasDerivAt (fun y : ℝ ↦ g (y - t)) (dg (x - t)) x := by
        convert HasDerivAt.scomp x (g.hasDerivAt (x - t)) hh using 1
        · rfl
        · change SchwartzMap.derivCLM ℂ ℂ g (x - t) = (1 : ℝ) • deriv (⇑g) (x - t)
          simp
      exact hg.const_mul (temperedKernelReal μ lam t : ℂ)
  rw [hF_eq, hF'_eq]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) univ_mem
    (.of_forall hF_meas) hF_int hF'_meas h_bound (hK_int.mul_const M) h_diff).2

/-- Exponentially conjugated iterated derivative commutes past `temperedIntegralLeftInf`:
$\frac{d^k}{dx^k}(e^{\lambda x} ({}_{-\infty}\mathrm{I}_x^{\mu, \lambda} g)(x)) =
e^{\lambda x} ({}_{-\infty}\mathrm{I}_x^{\mu, \lambda} ((D + \lambda)^k g))(x)$. -/
theorem iteratedDeriv_exp_mul_temperedIntegralLeftInf_schwartz {μ lam : ℝ} (hμ : 0 < μ)
    (hlam : 0 < lam) (k : ℕ) (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ ↦
        Complex.exp ((lam : ℂ) * (y : ℂ)) * temperedIntegralLeftInf μ lam g y) x =
      Complex.exp ((lam : ℂ) * (x : ℂ)) *
        temperedIntegralLeftInf μ lam ((temperedDiffLeftCLM lam ^ k) g) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hfn : iteratedDeriv k (fun y : ℝ ↦
          Complex.exp ((lam : ℂ) * (y : ℂ)) * temperedIntegralLeftInf μ lam g y) =
        fun y : ℝ ↦ Complex.exp ((lam : ℂ) * (y : ℂ)) *
          temperedIntegralLeftInf μ lam ((temperedDiffLeftCLM lam ^ k) g) y :=
      funext ih
    let hk : 𝓢(ℝ, ℂ) := (temperedDiffLeftCLM lam ^ k) g
    have hdI := hasDerivAt_temperedIntegralLeftInf_schwartz hμ hlam hk x
    have hmul := hasDerivAt_exp_mul_deriv (c := (lam : ℂ)) hdI
    have hlin : temperedIntegralLeftInf μ lam (SchwartzMap.derivCLM ℂ ℂ hk) x +
          (lam : ℂ) * temperedIntegralLeftInf μ lam hk x =
        temperedIntegralLeftInf μ lam (temperedDiffLeftCLM lam hk) x := by
      simp only [temperedIntegralLeftInf_eq_conv_kernel]
      have hK_int : Integrable (temperedKernelReal μ lam) volume :=
        (integrable_temperedKernelReal hμ hlam).1
      have hint1 : Integrable (fun t : ℝ ↦
          (temperedKernelReal μ lam t : ℂ) * SchwartzMap.derivCLM ℂ ℂ hk (x - t)) volume := by
        refine (hK_int.norm.mul_const
            ((SchwartzMap.seminorm ℝ 0 0) (SchwartzMap.derivCLM ℂ ℂ hk))).mono'
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable
            hK_int.aestronglyMeasurable).mul
            ((SchwartzMap.derivCLM ℂ ℂ hk).continuous.comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (.of_forall fun t ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (temperedKernelReal_nonneg hμ lam t)]
        exact mul_le_mul_of_nonneg_left ((SchwartzMap.derivCLM ℂ ℂ hk).norm_le_seminorm ℝ _)
          (temperedKernelReal_nonneg hμ lam t)
      have hint2 : Integrable (fun t : ℝ ↦
          (temperedKernelReal μ lam t : ℂ) * hk (x - t)) volume := by
        refine (hK_int.norm.mul_const ((SchwartzMap.seminorm ℝ 0 0) hk)).mono'
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable
            hK_int.aestronglyMeasurable).mul
            (hk.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (.of_forall fun t ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (temperedKernelReal_nonneg hμ lam t)]
        exact mul_le_mul_of_nonneg_left (hk.norm_le_seminorm ℝ _)
          (temperedKernelReal_nonneg hμ lam t)
      rw [← integral_const_mul, ← integral_add hint1 (hint2.const_mul _)]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [temperedDiffLeftCLM_apply, SchwartzMap.derivCLM_apply]
      ring
    rw [iteratedDeriv_succ, hfn, hmul.deriv, hlin, pow_succ']
    rfl

private lemma coeFn_angularFourierLp_schwartz (g : 𝓢(ℝ, ℂ)) :
    (⇑(angularFourierLp (g.toLp 2 volume)) : ℝ → ℂ) =ᵐ[volume] angularFourier g := by
  have hto : g.toLp 2 volume = (g.memLp 2 volume).toLp g :=
    Lp.ext ((g.coeFn_toLp 2 volume).trans (g.memLp 2 volume).coeFn_toLp.symm)
  rw [hto]
  exact coeFn_angularFourierLp_toLp g.integrable (g.memLp 2 volume)

/-- Integer-order identification in $L^2(\mathbb{R})$ on Schwartz functions, left-sided:
for $k \in \mathbb{N}$ and $\lambda > 0$,
${}_{-\infty}\mathrm{D}_x^{k, \lambda} g = (D + \lambda)^k g$. -/
theorem temperedDerivLeftInfLp_nat_schwartz {k : ℕ} {lam : ℝ} (hlam : 0 < lam) (g : 𝓢(ℝ, ℂ)) :
    temperedDerivLeftInfLp (k : ℝ) lam (g.toLp 2 volume) =
      ((temperedDiffLeftCLM lam ^ k) g).toLp 2 volume := by
  let gk : 𝓢(ℝ, ℂ) := (temperedDiffLeftCLM lam ^ k) g
  apply angularFourierLp.injective; apply Lp.ext
  filter_upwards [coeFn_angularFourierLp_temperedDerivLeftInfLp
      (memTemperedSobolev_schwartz hlam g),
    coeFn_angularFourierLp_schwartz gk,
    coeFn_angularFourierLp_schwartz g] with ω h1 h2 h3
  rw [h1, h2, h3, angularFourier_temperedDiffLeftCLM_pow,
    Complex.ofReal_natCast, Complex.cpow_natCast]

/-- Integer-order identification in $L^2(\mathbb{R})$ on Schwartz functions, right-sided:
for $k \in \mathbb{N}$ and $\lambda > 0$,
${}_x\mathrm{D}_\infty^{k, \lambda} g = (\lambda - D)^k g$. -/
theorem temperedDerivRightInfLp_nat_schwartz {k : ℕ} {lam : ℝ} (hlam : 0 < lam) (g : 𝓢(ℝ, ℂ)) :
    temperedDerivRightInfLp (k : ℝ) lam (g.toLp 2 volume) =
      ((temperedDiffRightCLM lam ^ k) g).toLp 2 volume := by
  let gk : 𝓢(ℝ, ℂ) := (temperedDiffRightCLM lam ^ k) g
  apply angularFourierLp.injective; apply Lp.ext
  filter_upwards [coeFn_angularFourierLp_temperedDerivRightInfLp hlam
      (memTemperedSobolev_schwartz hlam g),
    coeFn_angularFourierLp_schwartz gk,
    coeFn_angularFourierLp_schwartz g] with ω h1 h2 h3
  rw [h1, h2, h3, angularFourier_temperedDiffRightCLM_pow,
    Complex.ofReal_natCast, Complex.cpow_natCast]

/-- Integral-of-differential identity on Schwartz functions for `temperedDerivLeftInfLp`:
for $k \in \mathbb{N}$, $\mu \le k$, and $\lambda > 0$,
${}_{-\infty}\mathrm{D}_x^{\mu, \lambda} g =
{}_{-\infty}\mathrm{I}_x^{k - \mu, \lambda} ((D + \lambda)^k g)$ in $L^2(\mathbb{R})$. -/
theorem temperedDerivLeftInfLp_schwartz_eq_integral_diff {k : ℕ} {μ lam : ℝ}
    (hμk : μ ≤ (k : ℝ)) (hlam : 0 < lam) (g : 𝓢(ℝ, ℂ)) :
    temperedDerivLeftInfLp μ lam (g.toLp 2 volume) =
      temperedIntegralLeftInfLp ((k : ℝ) - μ) lam
        (((temperedDiffLeftCLM lam ^ k) g).toLp 2 volume) := by
  rw [(temperedDerivLeftInfLp_eq_nat_comp_integral hμk hlam
      (memTemperedSobolev_schwartz hlam g)).2]
  have hk := (temperedDerivLeftInfLp_eq_nat_comp_integral hμk hlam
      (memTemperedSobolev_schwartz hlam g)).1
  have hkμ : 0 ≤ (k : ℝ) - μ := sub_nonneg.mpr hμk
  let gk : 𝓢(ℝ, ℂ) := (temperedDiffLeftCLM lam ^ k) g
  apply angularFourierLp.injective; apply Lp.ext
  filter_upwards [coeFn_angularFourierLp_temperedDerivLeftInfLp hk,
    coeFn_angularFourierLp_temperedIntegralLeftInfLp hkμ hlam (g.toLp 2 volume),
    coeFn_angularFourierLp_temperedIntegralLeftInfLp hkμ hlam (gk.toLp 2 volume),
    coeFn_angularFourierLp_schwartz gk,
    coeFn_angularFourierLp_schwartz g] with ω h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5, angularFourier_temperedDiffLeftCLM_pow,
    Complex.ofReal_natCast, Complex.cpow_natCast]
  ring

/-- Integral-of-differential identity on Schwartz functions for `temperedDerivRightInfLp`:
for $k \in \mathbb{N}$, $\mu \le k$, and $\lambda > 0$,
${}_x\mathrm{D}_\infty^{\mu, \lambda} g =
{}_x\mathrm{I}_\infty^{k - \mu, \lambda} ((\lambda - D)^k g)$ in $L^2(\mathbb{R})$. -/
theorem temperedDerivRightInfLp_schwartz_eq_integral_diff {k : ℕ} {μ lam : ℝ}
    (hμk : μ ≤ (k : ℝ)) (hlam : 0 < lam) (g : 𝓢(ℝ, ℂ)) :
    temperedDerivRightInfLp μ lam (g.toLp 2 volume) =
      temperedIntegralRightInfLp ((k : ℝ) - μ) lam
        (((temperedDiffRightCLM lam ^ k) g).toLp 2 volume) := by
  have hkμ : 0 ≤ (k : ℝ) - μ := sub_nonneg.mpr hμk
  let gk : 𝓢(ℝ, ℂ) := (temperedDiffRightCLM lam ^ k) g
  apply angularFourierLp.injective; apply Lp.ext
  filter_upwards [coeFn_angularFourierLp_temperedDerivRightInfLp hlam
      (memTemperedSobolev_schwartz hlam g),
    coeFn_angularFourierLp_temperedIntegralRightInfLp hkμ hlam (gk.toLp 2 volume),
    coeFn_angularFourierLp_schwartz gk,
    coeFn_angularFourierLp_schwartz g] with ω h1 h2 h3 h4
  rw [h1, h2, h3, h4, angularFourier_temperedDiffRightCLM_pow, ← mul_assoc]
  have hz : (lam : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  rw [← Complex.cpow_natCast ((lam : ℂ) - Complex.I * (ω : ℂ)) k,
    ← Complex.cpow_add _ _ hz,
    show -(((k : ℝ) - μ : ℝ) : ℂ) + (k : ℂ) = (μ : ℂ) by push_cast; ring]

/-- **Proposition 2.1 (Eq. (2.24), `final_submitted.tex:385–399`)**: pointwise Weyl /
Riemann–Liouville coincidence for left-sided tempered fractional derivatives on `𝓢(ℝ, ℂ)` when
$\mu < k$ and $\lambda > 0$:
$({}_{-\infty}\mathrm{D}_x^{\mu, \lambda} g)(x) =
e^{-\lambda x} \frac{d^k}{dx^k} \left[
({}_{-\infty}\mathrm{I}_x^{k - \mu} (e^{\lambda \cdot} g))(x)\right]$ a.e. -/
theorem coeFn_temperedDerivLeftInfLp_schwartz_eq_weyl {k : ℕ} {μ lam : ℝ}
    (hμk : μ < (k : ℝ)) (hlam : 0 < lam) (g : 𝓢(ℝ, ℂ)) :
    (⇑(temperedDerivLeftInfLp μ lam (g.toLp 2 volume)) : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦
      Complex.exp (-(lam : ℂ) * (x : ℂ)) * iteratedDeriv k (riemannLiouvilleIntegralLeftInf
        ((k : ℝ) - μ) (fun z : ℝ ↦ Complex.exp ((lam : ℂ) * (z : ℂ)) * g z)) x := by
  have hkμ : 0 < (k : ℝ) - μ := sub_pos.mpr hμk
  let gk : 𝓢(ℝ, ℂ) := (temperedDiffLeftCLM lam ^ k) g
  rw [temperedDerivLeftInfLp_schwartz_eq_integral_diff hμk.le hlam g]
  filter_upwards [coeFn_temperedIntegralLeftInfLp hkμ hlam (gk.toLp 2 volume)] with x h1
  have hconv : temperedIntegralLeftInf ((k : ℝ) - μ) lam ⇑(gk.toLp 2 volume) x =
      temperedIntegralLeftInf ((k : ℝ) - μ) lam gk x := by
    rw [temperedIntegralLeftInf_eq_conv_kernel, temperedIntegralLeftInf_eq_conv_kernel]
    refine integral_congr_ae ?_
    filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp
      (gk.coeFn_toLp 2 volume)] with t ht
    rw [show ⇑(gk.toLp 2 volume) (x - t) = gk (x - t) from ht]
  have hiter := iteratedDeriv_exp_mul_temperedIntegralLeftInf_schwartz hkμ hlam k g x
  rw [h1, hconv]
  rw [show temperedIntegralLeftInf ((k : ℝ) - μ) lam gk x =
      Complex.exp (-(lam : ℂ) * (x : ℂ)) * (Complex.exp ((lam : ℂ) * (x : ℂ)) *
        temperedIntegralLeftInf ((k : ℝ) - μ) lam gk x) by
    rw [← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, one_mul]]
  rw [← hiter]
  congr 2; ext y
  rw [temperedIntegralLeftInf_eq_exp_neg_mul_riemannLiouville, Complex.real_smul,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, ← mul_assoc,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul,
    show (fun z : ℝ ↦ Real.exp (lam * z) • g z) =
      fun z : ℝ ↦ Complex.exp ((lam : ℂ) * (z : ℂ)) * g z from funext fun z ↦ by
        rw [Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_mul]]

/-- **Proposition 2.1 (Eq. (2.24), `final_submitted.tex:385–399`)**: pointwise Weyl /
Riemann–Liouville coincidence for right-sided tempered fractional derivatives on `𝓢(ℝ, ℂ)` when
$\mu < k$ and $\lambda > 0$:
$({}_x\mathrm{D}_\infty^{\mu, \lambda} g)(x) =
(-1)^k e^{\lambda x} \frac{d^k}{dx^k} \left[
({}_x\mathrm{I}_\infty^{k - \mu} (e^{-\lambda \cdot} g))(x)\right]$ a.e. -/
theorem coeFn_temperedDerivRightInfLp_schwartz_eq_weyl {k : ℕ} {μ lam : ℝ}
    (hμk : μ < (k : ℝ)) (hlam : 0 < lam) (g : 𝓢(ℝ, ℂ)) :
    (⇑(temperedDerivRightInfLp μ lam (g.toLp 2 volume)) : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦
      (-1 : ℂ) ^ k * Complex.exp ((lam : ℂ) * (x : ℂ)) * iteratedDeriv k
        (riemannLiouvilleIntegralRightInf ((k : ℝ) - μ)
          (fun z : ℝ ↦ Complex.exp (-(lam : ℂ) * (z : ℂ)) * g z)) x := by
  let g_neg : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfAntilipschitz ℂ
    (by fun_prop : Function.HasTemperateGrowth fun x : ℝ ↦ -x)
    (AntilipschitzWith.of_le_mul_dist (K := 1) fun a b ↦ by
      rw [Real.dist_eq, Real.dist_eq, show -a - -b = -(a - b) by ring, abs_neg]; simp) g
  have hR_eq : Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) (g.toLp 2 volume) =
      g_neg.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [coeFn_dilate_neg (g.toLp 2 volume),
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
        (g.coeFn_toLp 2 volume), g_neg.coeFn_toLp 2 volume] with x hx1 hx2 hx3
    dsimp only [Function.comp_apply] at hx2
    rw [hx1, hx2, hx3]; rfl
  have hrefl :=
    (temperedDerivRightInfLp_eq_dilate_neg hlam (memTemperedSobolev_schwartz (μ := μ) hlam g)).2
  rw [hrefl, hR_eq]
  have h1 := coeFn_dilate_neg (temperedDerivLeftInfLp μ lam (g_neg.toLp 2 volume))
  have h2 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
    (coeFn_temperedDerivLeftInfLp_schwartz_eq_weyl hμk hlam g_neg)
  filter_upwards [h1, h2] with x hx1 hx2
  dsimp only [Function.comp_apply] at hx2
  rw [hx1, hx2]
  let F : ℝ → ℂ := riemannLiouvilleIntegralRightInf ((k : ℝ) - μ)
    (fun z : ℝ ↦ Complex.exp (-(lam : ℂ) * (z : ℂ)) * g z)
  have hrl : riemannLiouvilleIntegralLeftInf ((k : ℝ) - μ)
        (fun z : ℝ ↦ Complex.exp ((lam : ℂ) * (z : ℂ)) * g_neg z) =
      fun y : ℝ ↦ F (-y) := by
    ext y
    have hgn : ∀ z : ℝ, g_neg z = g (-z) := fun _ ↦ rfl
    simp_rw [hgn]
    dsimp only [F]
    rw [riemannLiouvilleIntegralRightInf_eq_integral_Ioi_zero,
      riemannLiouvilleIntegralLeftInf_eq_integral_Ioi_zero]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [show -(y - t) = t - y by ring, show -y + t = t - y by ring]
    congr 3; push_cast; ring
  have hexp : Complex.exp (-(lam : ℂ) * ((-x : ℝ) : ℂ)) =
      Complex.exp ((lam : ℂ) * (x : ℂ)) := by
    congr 1; push_cast; ring
  rw [hrl, iteratedDeriv_comp_neg k F (-x), hexp, Complex.real_smul]
  push_cast
  simp only [neg_neg]
  dsimp only [F]
  ring

end SchwartzOperators

end Papers.arxiv_1703_04942
