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

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Fractional
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HilbertBasis
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerSpecial
public import Papers.arxiv_1703_04942.Preliminaries.SchwartzTempered
public import Papers.arxiv_1703_04942.Preliminaries.TemperedSobolev

import Papers.arxiv_1703_04942.Preliminaries.ClassicalAndTempered
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Special Functions, Generalized Laguerre Fractional Rules, and Gamma Ratio Bounds

Formalizes Section 2.3 (`L968–L1063`) and Appendix A (`L3947–L4036`) of Chen–Shen–Wang
(`arXiv:1703.04942v1`), together with the Gautschi/Stirling Gamma ratio asymptotics used in the
spectral error estimates of Section 3 (Eqs. `(3.23)–(3.25)`) and concrete non-vacuity witnesses.

## Main declarations

* `pochhammer` and `pochhammer_eq_Gamma_div`: Pochhammer rising factorial `(a)_j` and Gamma ratio.
* `hnab` and `laguerreNormConst`: normalization constants
  $h_n^{a, b} = \Gamma(n + 1 + a) / \Gamma(n + 1 + a - b)$ and
  $\gamma_n^{a, \lambda} = \Gamma(n + a + 1) / ((2\lambda)^{a + 1} n!)$.
* `derivative_genLaguerre_eq_neg_sum`, `X_mul_genLaguerre_succ_alpha`, and
  `genLaguerre_orthogonality_hnab`: paper-specific Laguerre polynomial identities bridging
  `Polynomial.genLaguerre` and `Polynomial.integral_genLaguerre_mul`.
* `riemannLiouvilleIntegral_rpow_mul_genLaguerre_hnab`,
  `riemannLiouvilleDerivOrder_rpow_mul_genLaguerre_hnab`,
  `riemannLiouvilleIntegralRightInf_exp_neg_mul_genLaguerre`,
  `riemannLiouvilleDerivRightInfOrder_exp_neg_mul_genLaguerre`, and
  `Polynomial.iteratedDeriv_rpow_mul_exp_neg_mul_genLaguerre`: Lemma 2.2 (Eqs. `(2.43)–(2.47)`)
  in both `hnab` and whole-line right-sided operator notation.
* `gautschi_gamma_ratio_le`, `tendsto_gamma_ratio_div_rpow`, and `exists_gamma_ratio_le_rpow`:
  Gautschi's inequality via log-convexity of `Real.Gamma` and exact asymptotic ratio
  $\Gamma(N + a) / (\Gamma(N + b) N^{a - b}) \to 1$.
* `benchmarkSchwartz` and `memTemperedSobolev_benchmark`: nonzero compactly supported smooth test
  witness for $W_\lambda^{\mu, 2}(\mathbb{R})$.

## Source correspondence (`final_submitted.tex`, `arXiv:1703.04942v1`)

* Section 2.3 (`L968–L1063`) & Appendix A (`L3947–L4036`):
  - Eq. `(2.33)`: `pochhammer`, `pochhammer_eq_Gamma_div`.
  - Eq. `(2.34)` & Eq. `(A.2)`: `Complex.kummerM` and `Complex.kummerM_kummer_transform`.
  - Eqs. `(2.35)–(2.37)`: `Polynomial.genLaguerre_eval_eq_mul_kummerM`,
    `Polynomial.eval_zero_genLaguerre`, `genLaguerre_orthogonality_hnab`.
  - Eqs. `(2.39)–(2.41)`: `Polynomial.genLaguerre_succ_eq_sub`,
    `Polynomial.X_mul_derivative_genLaguerre_succ`, `Polynomial.derivative_genLaguerre_succ`,
    `derivative_genLaguerre_eq_neg_sum`, and their algebraic consequence
    `X_mul_genLaguerre_succ_alpha`.
  - Eq. `(2.42)` & Lemma 2.2, Eqs. `(2.43)–(2.47)`: `hnab`,
    `riemannLiouvilleIntegral_rpow_mul_genLaguerre_hnab`,
    `riemannLiouvilleDerivOrder_rpow_mul_genLaguerre_hnab`,
    `riemannLiouvilleIntegralRightInf_exp_neg_mul_genLaguerre`,
    `riemannLiouvilleDerivRightInfOrder_exp_neg_mul_genLaguerre`,
    `Polynomial.iteratedDeriv_rpow_mul_exp_neg_mul_genLaguerre`.
* Section 3.2.1 (Eqs. `(3.23)–(3.25)`, `L1440–L1458`):
  `gautschi_gamma_ratio_le`, `tendsto_gamma_ratio_div_rpow`, `exists_gamma_ratio_le_rpow`.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Polynomial Set
open scoped ContDiff Nat Real SchwartzMap Topology

namespace Papers.arxiv_1703_04942

section PochhammerAndLaguerre

/-- Rising factorial / Pochhammer symbol $(a)_j = a(a+1)\cdots(a+j-1)$. -/
def pochhammer (a : ℝ) (j : ℕ) : ℝ :=
  (ascPochhammer ℝ j).eval a

@[simp]
lemma pochhammer_zero (a : ℝ) : pochhammer a 0 = 1 := by
  simp [pochhammer]

lemma pochhammer_succ (a : ℝ) (j : ℕ) :
    pochhammer a (j + 1) = pochhammer a j * (a + j) := by
  simp [pochhammer, ascPochhammer_succ_eval]

/-- Gamma-ratio formula for the Pochhammer symbol when $a > 0$:
$(a)_j = \Gamma(a + j) / \Gamma(a)$. -/
theorem pochhammer_eq_Gamma_div {a : ℝ} (ha : 0 < a) (j : ℕ) :
    pochhammer a j = Real.Gamma (a + j) / Real.Gamma a := by
  have hG : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  induction j with
  | zero => simp [div_self hG]
  | succ j ih =>
    rw [pochhammer_succ, ih, Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) j])]
    ring

/-- Normalization constant $h_n^{a, b} := \frac{\Gamma(n + 1 + a)}{\Gamma(n + 1 + a - b)}$
from Eq. `(2.42)`. -/
def hnab (a b : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) + 1 + a) / Real.Gamma ((n : ℝ) + 1 + a - b)

/-- Definitional unfolding of `hnab`. -/
lemma hnab_def (a b : ℝ) (n : ℕ) :
    hnab a b n = Real.Gamma ((n : ℝ) + 1 + a) / Real.Gamma ((n : ℝ) + 1 + a - b) := by rfl

@[simp]
lemma hnab_zero (a : ℝ) (n : ℕ) : hnab a 0 n =
    if Real.Gamma ((n : ℝ) + 1 + a) = 0 then 0 else 1 := by
  simp only [hnab_def, sub_zero]
  split_ifs with h
  · simp [h]
  · exact div_self h

lemma hnab_self (a : ℝ) (n : ℕ) :
    hnab a a n = Real.Gamma ((n : ℝ) + 1 + a) / (n ! : ℝ) := by
  rw [hnab_def, show (n : ℝ) + 1 + a - a = (n : ℝ) + 1 by ring,
    Real.Gamma_nat_eq_factorial]

/-- Weighted squared-norm constant
$\gamma_n^{a, \lambda} := \frac{\Gamma(n + a + 1)}{(2\lambda)^{a + 1} n!}$
from Eq. `(3.3)`. -/
def laguerreNormConst (a lam : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) + a + 1) / ((2 * lam) ^ (a + 1) * (n ! : ℝ))

/-- Definitional unfolding of `laguerreNormConst`. -/
lemma laguerreNormConst_def (a lam : ℝ) (n : ℕ) :
    laguerreNormConst a lam n =
      Real.Gamma ((n : ℝ) + a + 1) / ((2 * lam) ^ (a + 1) * (n ! : ℝ)) := by rfl

/-- Sum formula for the derivative of generalized Laguerre polynomials (second equality in
Eq. `(2.41)`): $\frac{d}{dx} L_n^{(\alpha)}(x) = -\sum_{k=0}^{n-1} L_k^{(\alpha)}(x)$. -/
theorem derivative_genLaguerre_eq_neg_sum (K : Type*) [Field K] [CharZero K] (α : K) (n : ℕ) :
    (Polynomial.genLaguerre K α n).derivative =
      -∑ k ∈ Finset.range n, Polynomial.genLaguerre K α k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := Polynomial.derivative_genLaguerre_succ K α n
    have h2 := Polynomial.genLaguerre_sub_derivative K α n
    rw [h1, ← h2, ih, Finset.sum_range_succ]
    ring

/-- Polynomial multiplier relation (algebraic consequence of Eqs. (2.40)–(2.41)):
$x L_n^{(\alpha + 1)}(x) = (n + 1 + \alpha) L_n^{(\alpha)}(x) - (n + 1) L_{n+1}^{(\alpha)}(x)$. -/
theorem X_mul_genLaguerre_succ_alpha (K : Type*) [Field K] [CharZero K] (α : K) (n : ℕ) :
    Polynomial.X * Polynomial.genLaguerre K (α + 1) n =
      Polynomial.C ((n : K) + 1 + α) * Polynomial.genLaguerre K α n -
        Polynomial.C ((n : K) + 1) * Polynomial.genLaguerre K α (n + 1) := by
  have h1 := Polynomial.derivative_genLaguerre_succ K α n
  have h2 := Polynomial.X_mul_derivative_genLaguerre_succ K α n
  rw [h1, mul_neg] at h2
  rw [show (n : K) + 1 + α = (n : K) + α + 1 by ring]
  linear_combination -h2

/-- Orthogonality of generalized Laguerre polynomials on $(0, \infty)$ against $x^\alpha e^{-x}$
for $\alpha > -1$ (Eq. `(2.37)`):
$\int_0^\infty L_n^{(\alpha)}(x) L_m^{(\alpha)}(x) x^\alpha e^{-x}\,dx =
\frac{\Gamma(n + \alpha + 1)}{\Gamma(n + 1)} \delta_{mn}$. -/
theorem genLaguerre_orthogonality_hnab {α : ℝ} (hα : -1 < α) (n m : ℕ) :
    ∫ x in Ioi (0 : ℝ), (Polynomial.genLaguerre ℝ α n).eval x *
        (Polynomial.genLaguerre ℝ α m).eval x * (x ^ α * Real.exp (-x)) =
      if n = m then Real.Gamma ((n : ℝ) + α + 1) / Real.Gamma ((n : ℝ) + 1) else 0 := by
  rw [Polynomial.integral_genLaguerre_mul hα n m]
  split_ifs with hnm
  · subst hnm
    rw [show (n : ℝ) + α + 1 = α + (n : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial]
  · rfl

end PochhammerAndLaguerre

section FractionalLaguerreLemma

/-- Left-sided Riemann–Liouville fractional integral of $t^\alpha L_n^{(\alpha)}(t)$
(Lemma 2.2, Eq. (2.43)): for $\rho > 0$, $\alpha > -1$, and $x > 0$,
${}_0\mathrm{I}_x^\rho \{t^\alpha L_n^{(\alpha)}(t)\} =
h_n^{\alpha, -\rho} x^{\alpha + \rho} L_n^{(\alpha + \rho)}(x)$. -/
theorem riemannLiouvilleIntegral_rpow_mul_genLaguerre_hnab {ρ α : ℝ} (hρ : 0 < ρ) (hα : -1 < α)
    (n : ℕ) {x : ℝ} (hx : 0 < x) :
    riemannLiouvilleIntegral ρ 0 (fun t : ℝ ↦ t ^ α * (Polynomial.genLaguerre ℝ α n).eval t) x =
      hnab α (-ρ) n * x ^ (α + ρ) * (Polynomial.genLaguerre ℝ (α + ρ) n).eval x := by
  rw [Polynomial.riemannLiouvilleIntegral_rpow_mul_genLaguerre hρ hα n hx, hnab_def,
    show (n : ℝ) + 1 + α - -ρ = α + (n : ℝ) + ρ + 1 by ring,
    show (n : ℝ) + 1 + α = α + (n : ℝ) + 1 by ring]

/-- Left-sided Riemann–Liouville fractional derivative of $t^\alpha L_n^{(\alpha)}(t)$
(Lemma 2.2, Eq. (2.44)): for $k \in \mathbb{N}$, $\mu < k$, $\alpha > \mu - 1$,
$\alpha > -1$, and $x > 0$,
${}_0\mathrm{D}_x^{k, \mu} \{t^\alpha L_n^{(\alpha)}(t)\} =
h_n^{\alpha, \mu} x^{\alpha - \mu} L_n^{(\alpha - \mu)}(x)$. -/
theorem riemannLiouvilleDerivOrder_rpow_mul_genLaguerre_hnab (k : ℕ) {μ α : ℝ} (hμ : μ < k)
    (hα : -1 < α) (hαμ : μ - 1 < α) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    riemannLiouvilleDerivOrder k μ 0
        (fun t : ℝ ↦ t ^ α * (Polynomial.genLaguerre ℝ α n).eval t) x =
      hnab α μ n * x ^ (α - μ) * (Polynomial.genLaguerre ℝ (α - μ) n).eval x := by
  rw [Polynomial.riemannLiouvilleDerivOrder_rpow_mul_genLaguerre k hμ hα hαμ n hx, hnab_def,
    show (n : ℝ) + 1 + α - μ = α + (n : ℝ) - μ + 1 by ring,
    show (n : ℝ) + 1 + α = α + (n : ℝ) + 1 by ring]

/-- Right-sided whole-line Riemann–Liouville fractional integral of $e^{-t} L_n^{(\alpha)}(t)$
(Lemma 2.2, Eq. (2.45)): for $\rho > 0$, $\alpha \in \mathbb{R}$, and
$x \in \mathbb{R}$,
${}_x\mathrm{I}_\infty^\rho \{e^{-t} L_n^{(\alpha)}(t)\} = e^{-x} L_n^{(\alpha - \rho)}(x)$. -/
theorem riemannLiouvilleIntegralRightInf_exp_neg_mul_genLaguerre {ρ : ℝ} (hρ : 0 < ρ)
    (α : ℝ) (n : ℕ) (x : ℝ) :
    riemannLiouvilleIntegralRightInf ρ
        (fun t : ℝ ↦ Real.exp (-t) * (Polynomial.genLaguerre ℝ α n).eval t) x =
      Real.exp (-x) * (Polynomial.genLaguerre ℝ (α - ρ) n).eval x := by
  rw [riemannLiouvilleIntegralRightInf_def]
  exact Polynomial.integral_Ioi_sub_rpow_mul_exp_neg_genLaguerre hρ α n x

/-- Right-sided whole-line Riemann–Liouville fractional derivative of $e^{-t} L_n^{(\alpha)}(t)$
(Lemma 2.2, Eq. (2.46)): for $k \in \mathbb{N}$, $\mu < k$,
$\alpha \in \mathbb{R}$, and $x \in \mathbb{R}$,
${}_x\mathrm{D}_\infty^{k, \mu} \{e^{-t} L_n^{(\alpha)}(t)\} = e^{-x} L_n^{(\alpha + \mu)}(x)$. -/
theorem riemannLiouvilleDerivRightInfOrder_exp_neg_mul_genLaguerre (k : ℕ) {μ : ℝ} (hμ : μ < k)
    (α : ℝ) (n : ℕ) (x : ℝ) :
    riemannLiouvilleDerivRightInfOrder k μ
        (fun t : ℝ ↦ Real.exp (-t) * (Polynomial.genLaguerre ℝ α n).eval t) x =
      Real.exp (-x) * (Polynomial.genLaguerre ℝ (α + μ) n).eval x := by
  rw [riemannLiouvilleDerivRightInfOrder_def, smul_eq_mul]
  exact Polynomial.iteratedDeriv_integral_Ioi_sub_rpow_mul_exp_neg_genLaguerre k hμ α n x

end FractionalLaguerreLemma

section GautschiGammaRatio

/-- **Gautschi's inequality** for Euler's Gamma function from log-convexity
(`Real.convexOn_log_Gamma`): for $x > 0$ and $0 \le s \le 1$,
$x^{1 - s} \le \frac{\Gamma(x + 1)}{\Gamma(x + s)} \le (x + 1)^{1 - s}$. -/
theorem gautschi_gamma_ratio_le {x s : ℝ} (hx : 0 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    x ^ (1 - s) ≤ Real.Gamma (x + 1) / Real.Gamma (x + s) ∧
      Real.Gamma (x + 1) / Real.Gamma (x + s) ≤ (x + 1) ^ (1 - s) := by
  by_cases h0 : s = 0
  · subst h0
    simp only [sub_zero, add_zero, Real.rpow_one, Real.Gamma_add_one hx.ne',
      mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hx).ne']
    exact ⟨le_rfl, by linarith⟩
  by_cases h1 : s = 1
  · subst h1
    have hG1 : Real.Gamma (x + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    simp only [sub_self, Real.rpow_zero]
    rw [div_self hG1]
    exact ⟨le_rfl, le_rfl⟩
  have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm h0)
  have h1s_pos : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs1 h1)
  have hconv := Real.convexOn_log_Gamma.2
  have hx_pos : x ∈ Ioi (0 : ℝ) := hx
  have hx1_pos : x + 1 ∈ Ioi (0 : ℝ) := show 0 < x + 1 by linarith
  have hxs_pos : x + s ∈ Ioi (0 : ℝ) := show 0 < x + s by linarith
  have hxs1_pos : x + s + 1 ∈ Ioi (0 : ℝ) := show 0 < x + s + 1 by linarith
  have hGx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hGxs : 0 < Real.Gamma (x + s) := Real.Gamma_pos_of_pos hxs_pos
  have hG1 : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx.ne'
  have hGs1 : Real.Gamma (x + s + 1) = (x + s) * Real.Gamma (x + s) :=
    Real.Gamma_add_one (by linarith : x + s ≠ 0)
  -- Lower bound: x^(1 - s) ≤ Γ(x + 1) / Γ(x + s)
  have hlow_log := hconv hx_pos hx1_pos h1s_pos.le hs_pos.le (by ring)
  simp only [smul_eq_mul, Function.comp_apply,
    show (1 - s) * x + s * (x + 1) = x + s by ring] at hlow_log
  rw [hG1, Real.log_mul hx.ne' hGx.ne'] at hlow_log
  have hlog_lower : (1 - s) * Real.log x ≤
      Real.log (Real.Gamma (x + 1) / Real.Gamma (x + s)) := by
    rw [Real.log_div (Real.Gamma_pos_of_pos hx1_pos).ne' hGxs.ne', hG1,
      Real.log_mul hx.ne' hGx.ne']
    linarith
  have hlower : x ^ (1 - s) ≤ Real.Gamma (x + 1) / Real.Gamma (x + s) := by
    rw [Real.rpow_def_of_pos hx, mul_comm,
      ← Real.exp_log (div_pos (Real.Gamma_pos_of_pos hx1_pos) hGxs)]
    exact Real.exp_le_exp.mpr hlog_lower
  -- Upper bound: Γ(x + 1) / Γ(x + s) ≤ (x + 1)^(1 - s)
  have hup_log := hconv hxs_pos hxs1_pos hs_pos.le h1s_pos.le (by ring)
  simp only [smul_eq_mul, Function.comp_apply,
    show s * (x + s) + (1 - s) * (x + s + 1) = x + 1 by ring] at hup_log
  rw [hGs1, Real.log_mul (by linarith : x + s ≠ 0) hGxs.ne'] at hup_log
  have hlog_upper1 : Real.log (Real.Gamma (x + 1) / Real.Gamma (x + s)) ≤
      (1 - s) * Real.log (x + s) := by
    rw [Real.log_div (Real.Gamma_pos_of_pos hx1_pos).ne' hGxs.ne']
    linarith
  have hlog_upper : Real.log (Real.Gamma (x + 1) / Real.Gamma (x + s)) ≤
      (1 - s) * Real.log (x + 1) := by
    refine hlog_upper1.trans (mul_le_mul_of_nonneg_left ?_ h1s_pos.le)
    exact Real.log_le_log hxs_pos (by linarith)
  have hupper : Real.Gamma (x + 1) / Real.Gamma (x + s) ≤ (x + 1) ^ (1 - s) := by
    rw [Real.rpow_def_of_pos hx1_pos,
      ← Real.exp_log (div_pos (Real.Gamma_pos_of_pos hx1_pos) hGxs)]
    exact Real.exp_le_exp.mpr (by rwa [mul_comm])
  exact ⟨hlower, hupper⟩

private lemma tendsto_gamma_add_div_rpow_unit {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Tendsto (fun N : ℕ ↦ (Real.Gamma ((N : ℝ) + s) / Real.Gamma (N : ℝ)) / (N : ℝ) ^ s)
      atTop (𝓝 1) := by
  have hG1 : ∀ N : ℕ, 1 ≤ N →
      (Real.Gamma ((N : ℝ) + s) / Real.Gamma (N : ℝ)) / (N : ℝ) ^ s =
        ((N : ℝ) ^ (1 - s)) / (Real.Gamma ((N : ℝ) + 1) / Real.Gamma ((N : ℝ) + s)) := by
    intro N hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hGs : Real.Gamma ((N : ℝ) + s) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGN : Real.Gamma (N : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hN0).ne'
    have hGN1 : Real.Gamma ((N : ℝ) + 1) = (N : ℝ) * Real.Gamma (N : ℝ) :=
      Real.Gamma_add_one hN0.ne'
    rw [hGN1, Real.rpow_sub hN0, Real.rpow_one]
    field_simp [hGs, hGN]
  have hlow : ∀ᶠ N : ℕ in atTop,
      ((N : ℝ) / ((N : ℝ) + 1)) ^ (1 - s) ≤
        (Real.Gamma ((N : ℝ) + s) / Real.Gamma (N : ℝ)) / (N : ℝ) ^ s := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hg := (gautschi_gamma_ratio_le hN0 hs0 hs1).2
    have hpos : 0 < Real.Gamma ((N : ℝ) + 1) / Real.Gamma ((N : ℝ) + s) :=
      div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
    rw [hG1 N hN, Real.div_rpow hN0.le (by linarith)]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hN0.le _) hpos hg
  have hhigh : ∀ᶠ N : ℕ in atTop,
      (Real.Gamma ((N : ℝ) + s) / Real.Gamma (N : ℝ)) / (N : ℝ) ^ s ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hg := (gautschi_gamma_ratio_le hN0 hs0 hs1).1
    rw [hG1 N hN, div_le_one (div_pos (Real.Gamma_pos_of_pos (by linarith))
      (Real.Gamma_pos_of_pos (by linarith)))]
    exact hg
  have hlim_low : Tendsto (fun N : ℕ ↦ ((N : ℝ) / ((N : ℝ) + 1)) ^ (1 - s)) atTop (𝓝 1) := by
    have hquot : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 1) := by
      have h1 : ∀ᶠ N : ℕ in atTop, (1 + (N : ℝ)⁻¹)⁻¹ = (N : ℝ) / ((N : ℝ) + 1) := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        field_simp [hN0]
      refine Tendsto.congr' h1 ?_
      have hi : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds.add hi).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
    simpa using (hquot.rpow_const (Or.inl one_ne_zero))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds hlow hhigh

private lemma tendsto_gamma_add_div_rpow_add_one {a : ℝ}
    (ha : Tendsto (fun N : ℕ ↦ (Real.Gamma ((N : ℝ) + a) / Real.Gamma (N : ℝ)) / (N : ℝ) ^ a)
      atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
        (Real.Gamma ((N : ℝ) + (a + 1)) / Real.Gamma (N : ℝ)) / (N : ℝ) ^ (a + 1))
      atTop (𝓝 1) := by
  have heq : ∀ᶠ N : ℕ in atTop,
      (((N : ℝ) + a) / (N : ℝ)) *
        ((Real.Gamma ((N : ℝ) + a) / Real.Gamma (N : ℝ)) / (N : ℝ) ^ a) =
      (Real.Gamma ((N : ℝ) + (a + 1)) / Real.Gamma (N : ℝ)) / (N : ℝ) ^ (a + 1) := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (max (1 : ℝ) (-a + 1)))] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) :=
      (le_max_left (1 : ℝ) (-a + 1)).trans (Nat.ceil_le.mp hN)
    have hNa : 0 < (N : ℝ) + a := by
      have : -a + 1 ≤ (N : ℝ) :=
        (le_max_right (1 : ℝ) (-a + 1)).trans (Nat.ceil_le.mp hN)
      linarith
    have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
    rw [show (N : ℝ) + (a + 1) = (N : ℝ) + a + 1 by ring, Real.Gamma_add_one hNa.ne',
      Real.rpow_add hN0, Real.rpow_one]
    ring
  have hlin : Tendsto (fun N : ℕ ↦ ((N : ℝ) + a) / (N : ℝ)) atTop (𝓝 1) := by
    have h1 : ∀ᶠ N : ℕ in atTop, 1 + a * (N : ℝ)⁻¹ = ((N : ℝ) + a) / (N : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      field_simp [hN0]
    refine Tendsto.congr' h1 ?_
    have hi : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) _ _)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := a)).mul hi)
  exact Tendsto.congr' heq (by simpa using hlin.mul ha)

private lemma tendsto_gamma_add_div_rpow_sub_one {a : ℝ}
    (ha : Tendsto (fun N : ℕ ↦ (Real.Gamma ((N : ℝ) + a) / Real.Gamma (N : ℝ)) / (N : ℝ) ^ a)
      atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
        (Real.Gamma ((N : ℝ) + (a - 1)) / Real.Gamma (N : ℝ)) / (N : ℝ) ^ (a - 1))
      atTop (𝓝 1) := by
  have heq : ∀ᶠ N : ℕ in atTop,
      ((N : ℝ) / ((N : ℝ) + a - 1)) *
        ((Real.Gamma ((N : ℝ) + a) / Real.Gamma (N : ℝ)) / (N : ℝ) ^ a) =
      (Real.Gamma ((N : ℝ) + (a - 1)) / Real.Gamma (N : ℝ)) / (N : ℝ) ^ (a - 1) := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (max (1 : ℝ) (-a + 2)))] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) :=
      (le_max_left (1 : ℝ) (-a + 2)).trans (Nat.ceil_le.mp hN)
    have hNa : 0 < (N : ℝ) + a - 1 := by
      have : -a + 2 ≤ (N : ℝ) :=
        (le_max_right (1 : ℝ) (-a + 2)).trans (Nat.ceil_le.mp hN)
      linarith
    have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
    have hG : Real.Gamma ((N : ℝ) + a) = ((N : ℝ) + a - 1) * Real.Gamma ((N : ℝ) + a - 1) := by
      have := Real.Gamma_add_one hNa.ne'
      rwa [show (N : ℝ) + a - 1 + 1 = (N : ℝ) + a by ring] at this
    rw [show (N : ℝ) + (a - 1) = (N : ℝ) + a - 1 by ring, hG,
      Real.rpow_sub hN0, Real.rpow_one]
    have hGN : Real.Gamma (N : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hN0).ne'
    have hGa : Real.Gamma ((N : ℝ) + a - 1) ≠ 0 := (Real.Gamma_pos_of_pos hNa).ne'
    have hNr : (N : ℝ) ^ a ≠ 0 := (Real.rpow_pos_of_pos hN0 a).ne'
    field_simp [hNa.ne', hN0.ne', hGN, hGa, hNr]
  have hlin : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) + a - 1)) atTop (𝓝 1) := by
    have h1 : ∀ᶠ N : ℕ in atTop,
        (1 + (a - 1) * (N : ℝ)⁻¹)⁻¹ = (N : ℝ) / ((N : ℝ) + a - 1) := by
      filter_upwards [eventually_ge_atTop (Nat.ceil (max (1 : ℝ) (-a + 2)))] with N hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) :=
        (le_max_left (1 : ℝ) (-a + 2)).trans (Nat.ceil_le.mp hN)
      have hN0 : (N : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < (N : ℝ)).ne'
      calc (1 + (a - 1) * (N : ℝ)⁻¹)⁻¹
          = (((N : ℝ) + a - 1) / (N : ℝ))⁻¹ := by
              congr 1; field_simp [hN0]; ring
        _ = (N : ℝ) / ((N : ℝ) + a - 1) := by rw [inv_div]
    refine Tendsto.congr' h1 ?_
    have hi : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hi)).inv₀
      (by norm_num : (1 : ℝ) + (a - 1) * 0 ≠ 0)
  exact Tendsto.congr' heq (by simpa using hlin.mul ha)

private lemma tendsto_gamma_add_div_rpow (a : ℝ) :
    Tendsto (fun N : ℕ ↦ (Real.Gamma ((N : ℝ) + a) / Real.Gamma (N : ℝ)) / (N : ℝ) ^ a)
      atTop (𝓝 1) := by
  let m : ℤ := ⌊a⌋
  let s : ℝ := a - (m : ℝ)
  have hs0 : 0 ≤ s := sub_nonneg.mpr (Int.floor_le a)
  have hs1 : s ≤ 1 := (sub_lt_iff_lt_add.mpr (by linarith [Int.lt_floor_add_one a])).le
  have hs := tendsto_gamma_add_div_rpow_unit hs0 hs1
  have hadd : ∀ (k : ℕ) (x : ℝ),
      Tendsto (fun N : ℕ ↦ (Real.Gamma ((N : ℝ) + x) / Real.Gamma (N : ℝ)) / (N : ℝ) ^ x)
        atTop (𝓝 1) →
      Tendsto (fun N : ℕ ↦
          (Real.Gamma ((N : ℝ) + (x + (k : ℝ))) / Real.Gamma (N : ℝ)) / (N : ℝ) ^ (x + (k : ℝ)))
        atTop (𝓝 1) := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      have heq : x + ((k + 1 : ℕ) : ℝ) = (x + (k : ℝ)) + 1 := by push_cast; ring
      rw [heq]
      exact tendsto_gamma_add_div_rpow_add_one (ih x hx)
  have hsub : ∀ (k : ℕ) (x : ℝ),
      Tendsto (fun N : ℕ ↦ (Real.Gamma ((N : ℝ) + x) / Real.Gamma (N : ℝ)) / (N : ℝ) ^ x)
        atTop (𝓝 1) →
      Tendsto (fun N : ℕ ↦
          (Real.Gamma ((N : ℝ) + (x - (k : ℝ))) / Real.Gamma (N : ℝ)) / (N : ℝ) ^ (x - (k : ℝ)))
        atTop (𝓝 1) := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      have heq : x - ((k + 1 : ℕ) : ℝ) = (x - (k : ℝ)) - 1 := by push_cast; ring
      rw [heq]
      exact tendsto_gamma_add_div_rpow_sub_one (ih x hx)
  rcases Int.eq_nat_or_neg m with ⟨k, hm | hm⟩
  · have ha_eq : a = s + (k : ℝ) := by simp [s, hm]
    rw [ha_eq]
    exact hadd k s hs
  · have ha_eq : a = s - (k : ℝ) := by simp [s, hm]
    rw [ha_eq]
    exact hsub k s hs

/-- Asymptotic Gamma-ratio limit (cf. Eqs. `(3.23)–(3.25)`):
for all $a, b \in \mathbb{R}$,
$\frac{\Gamma(N + a)}{\Gamma(N + b) N^{a - b}} \to 1$ as $N \to \infty$. -/
theorem tendsto_gamma_ratio_div_rpow (a b : ℝ) :
    Tendsto (fun N : ℕ ↦
        (Real.Gamma ((N : ℝ) + a) / Real.Gamma ((N : ℝ) + b)) / (N : ℝ) ^ (a - b))
      atTop (𝓝 1) := by
  have heq : ∀ᶠ N : ℕ in atTop,
      ((Real.Gamma ((N : ℝ) + a) / Real.Gamma (N : ℝ)) / (N : ℝ) ^ a) /
        ((Real.Gamma ((N : ℝ) + b) / Real.Gamma (N : ℝ)) / (N : ℝ) ^ b) =
      (Real.Gamma ((N : ℝ) + a) / Real.Gamma ((N : ℝ) + b)) / (N : ℝ) ^ (a - b) := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (max (1 : ℝ) (-b + 1)))] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) :=
      (le_max_left (1 : ℝ) (-b + 1)).trans (Nat.ceil_le.mp hN)
    have hNb : 0 < (N : ℝ) + b := by
      have : -b + 1 ≤ (N : ℝ) :=
        (le_max_right (1 : ℝ) (-b + 1)).trans (Nat.ceil_le.mp hN)
      linarith
    have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
    have hGN : Real.Gamma (N : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hN0).ne'
    have hGNb : Real.Gamma ((N : ℝ) + b) ≠ 0 := (Real.Gamma_pos_of_pos hNb).ne'
    rw [Real.rpow_sub hN0]
    field_simp [hGN, hGNb]
  have hdiv : Tendsto (fun N : ℕ ↦
      ((Real.Gamma ((N : ℝ) + a) / Real.Gamma (N : ℝ)) / (N : ℝ) ^ a) /
        ((Real.Gamma ((N : ℝ) + b) / Real.Gamma (N : ℝ)) / (N : ℝ) ^ b))
      atTop (𝓝 (1 / 1)) :=
    (tendsto_gamma_add_div_rpow a).div (tendsto_gamma_add_div_rpow b) one_ne_zero
  rw [div_one] at hdiv
  exact Tendsto.congr' heq hdiv

/-- Explicit asymptotic Gamma-ratio upper bound (cf. Eqs. `(3.24)–(3.25)`): for any
$a, b \in \mathbb{R}$ and any constant $c > 1$, for all sufficiently large $N$,
$\Gamma(N + a) / \Gamma(N + b) \le c N^{a - b}$. -/
theorem exists_gamma_ratio_le_rpow (a b : ℝ) {c : ℝ} (hc : 1 < c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 0 < (N : ℝ) ∧
      Real.Gamma ((N : ℝ) + a) / Real.Gamma ((N : ℝ) + b) ≤ c * (N : ℝ) ^ (a - b) := by
  have hev : ∀ᶠ N : ℕ in atTop,
      (Real.Gamma ((N : ℝ) + a) / Real.Gamma ((N : ℝ) + b)) / (N : ℝ) ^ (a - b) ≤ c :=
    (tendsto_gamma_ratio_div_rpow a b).eventually (Iic_mem_nhds hc)
  have hev1 : ∀ᶠ N : ℕ in atTop,
      1 ≤ N ∧ (Real.Gamma ((N : ℝ) + a) / Real.Gamma ((N : ℝ) + b)) / (N : ℝ) ^ (a - b) ≤ c :=
    (eventually_ge_atTop 1).and hev
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev1
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hN1, hle⟩ := hN₀ N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hrpos : 0 < (N : ℝ) ^ (a - b) := Real.rpow_pos_of_pos hNpos _
  exact ⟨hNpos, (div_le_iff₀ hrpos).mp hle⟩

end GautschiGammaRatio

section BenchmarkWitnesses

/-- A nonzero compactly supported smooth real-valued bump function lifted to `𝓢(ℝ, ℂ)`. -/
def benchmarkBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Inner radius of `benchmarkBump`. -/
lemma benchmarkBump_rIn : benchmarkBump.rIn = 1 := by rfl

/-- Outer radius of `benchmarkBump`. -/
lemma benchmarkBump_rOut : benchmarkBump.rOut = 2 := by rfl

/-- Explicit nonzero Schwartz test function witnessing `𝓢(ℝ, ℂ)` and
$W_\lambda^{\mu, 2}(\mathbb{R})$. -/
def benchmarkSchwartz : 𝓢(ℝ, ℂ) :=
  (benchmarkBump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    ((Complex.ofRealCLM.contDiff).comp benchmarkBump.contDiff)

/-- Pointwise evaluation of `benchmarkSchwartz`. -/
lemma benchmarkSchwartz_apply (x : ℝ) :
    benchmarkSchwartz x = Complex.ofRealCLM (benchmarkBump x) := by rfl

@[simp]
lemma benchmarkSchwartz_zero : benchmarkSchwartz 0 = 1 := by
  simp [benchmarkSchwartz, benchmarkBump, ContDiffBump.one_of_mem_closedBall]

lemma benchmarkSchwartz_toLp_ne_zero : benchmarkSchwartz.toLp 2 volume ≠ 0 := by
  intro h0
  have hzero : (benchmarkSchwartz : ℝ → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [benchmarkSchwartz.coeFn_toLp 2 volume,
      Lp.coeFn_zero ℂ 2 volume] with x hx1 hx2
    rw [← hx1, h0, hx2]
  have hcont : Continuous (fun x : ℝ ↦ (benchmarkSchwartz : ℝ → ℂ) x) :=
    benchmarkSchwartz.continuous
  have heq : (benchmarkSchwartz : ℝ → ℂ) = 0 :=
    (hcont.ae_eq_iff_eq volume continuous_const).mp hzero
  have h1 := congrFun heq 0
  simp at h1

/-- Non-vacuity witness: `benchmarkSchwartz.toLp 2 volume` is a nonzero element of
$W_\lambda^{\mu, 2}(\mathbb{R})$ for all $\mu \in \mathbb{R}$ and $\lambda > 0$. -/
theorem memTemperedSobolev_benchmark (μ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    benchmarkSchwartz.toLp 2 volume ≠ 0 ∧
      MemTemperedSobolev μ lam (benchmarkSchwartz.toLp 2 volume) :=
  ⟨benchmarkSchwartz_toLp_ne_zero, memTemperedSobolev_schwartz hlam benchmarkSchwartz⟩

/-- Concrete value of $L_2^{(1)}(x)$ as a Laguerre benchmark witness. -/
theorem genLaguerre_two_one_eval (x : ℝ) :
    (Polynomial.genLaguerre ℝ 1 2).eval x = (x ^ 2 - 6 * x + 6) / 2 := by
  rw [Polynomial.genLaguerre_two]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  ring

end BenchmarkWitnesses

end Papers.arxiv_1703_04942
