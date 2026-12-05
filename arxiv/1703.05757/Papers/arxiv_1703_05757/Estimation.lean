module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beih S. El-Desouky, Abdelfattah Mustafa,
   and Shamsan AL-Garash, "The Beta Flexible Weibull Distribution", arXiv:1703.05757 (v1),
   https://arxiv.org/abs/1703.05757. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import Papers.arxiv_1703_05757.Distribution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Maximum Likelihood Estimation and Observed Information Matrix of the BFW Distribution

Formalization of Section 6 (Equations `\label{33}`–`\label{49}` and Wald asymptotic confidence
bounds, lines 476–603) of `arXiv:1703.05757v1`: the sample likelihood `bfwLikelihood` and
log-likelihood `bfwLogLikelihood`, the four score functions (`bfwScoreAlpha`, `bfwScoreBeta`,
`bfwScoreP`, `bfwScoreQ`) with exact `HasDerivAt` identities and interior local-extremum
stationarity, all ten distinct second partial derivatives with mixed-partial symmetry, the
symmetric $4 \times 4$ observed information matrix `bfwObservedInfoMatrix` and asymptotic
covariance matrix `bfwAsymptoticCovMatrix`, Wald confidence intervals (`bfwWaldLower`,
`bfwWaldUpper`), and counterexamples for the missing $1 / x_i$ factors in Equations `\label{41}`
and `\label{44}`.

## Main declarations

* Sample likelihood and log-likelihood (`bfwLikelihood`, `bfwLogLikelihood`):
  `Papers.«arxiv-1703.05757».bfwLikelihood_def`,
  `Papers.«arxiv-1703.05757».bfwLikelihood_pos`,
  `Papers.«arxiv-1703.05757».bfwLikelihood_nonneg`,
  `Papers.«arxiv-1703.05757».bfwLogLikelihood_def`,
  `Papers.«arxiv-1703.05757».exp_bfwLogLikelihood_eq_bfwLikelihood`,
  `Papers.«arxiv-1703.05757».log_bfwLikelihood_eq_bfwLogLikelihood`.
* Score functions and first-order MLE stationarity (`bfwScoreAlpha`, `bfwScoreBeta`, `bfwScoreP`,
  `bfwScoreQ`):
  `Papers.«arxiv-1703.05757».hasDerivAt_bfwLogLikelihood_alpha`,
  `Papers.«arxiv-1703.05757».hasDerivAt_bfwLogLikelihood_beta`,
  `Papers.«arxiv-1703.05757».hasDerivAt_bfwLogLikelihood_p`,
  `Papers.«arxiv-1703.05757».hasDerivAt_bfwLogLikelihood_q`,
  `Papers.«arxiv-1703.05757».isLocalExtr_bfwLogLikelihood_scores_zero`,
  `Papers.«arxiv-1703.05757».isLocalMax_bfwLogLikelihood_scores_zero`,
  `Papers.«arxiv-1703.05757».isLocalMax_bfwLikelihood_scores_zero`.
* Second partial derivatives and mixed-partial symmetry (`bfwHessianAux`, `bfwHessAlphaAlpha`,
  `bfwHessAlphaBeta`, `bfwHessAlphaP`, `bfwHessAlphaQ`, `bfwHessBetaBeta`, `bfwHessBetaP`,
  `bfwHessBetaQ`, `bfwHessPP`, `bfwHessPQ`, `bfwHessQQ`):
  `Papers.«arxiv-1703.05757».bfwHessianAux_neg`,
  `Papers.«arxiv-1703.05757».hasDerivAt_bfwScoreAlpha_alpha`,
  `Papers.«arxiv-1703.05757».hasDerivAt_bfwScoreAlpha_beta`,
  `Papers.«arxiv-1703.05757».hasDerivAt_bfwScoreBeta_alpha`,
  `Papers.«arxiv-1703.05757».hasDerivAt_bfwScoreBeta_beta`,
  `Papers.«arxiv-1703.05757».hasDerivAt_bfwScoreP_p`,
  `Papers.«arxiv-1703.05757».hasDerivAt_bfwScoreP_q`,
  `Papers.«arxiv-1703.05757».hasDerivAt_bfwScoreQ_q`.
* Statement-discrepancy witnesses (`bfwPaperHessAlphaBeta`, `bfwPaperHessBetaBeta`):
  `Papers.«arxiv-1703.05757».bfwHessAlphaBeta_ne_bfwPaperHessAlphaBeta`,
  `Papers.«arxiv-1703.05757».bfwHessAlphaBeta_ne_bfwPaperHessAlphaBeta_witness`,
  `Papers.«arxiv-1703.05757».bfwHessBetaBeta_ne_bfwPaperHessBetaBeta`,
  `Papers.«arxiv-1703.05757».bfwHessBetaBeta_ne_bfwPaperHessBetaBeta_witness`.
* Observed information matrix, asymptotic covariance matrix, and Wald confidence bounds
  (`bfwObservedInfoMatrix`, `bfwAsymptoticCovMatrix`, `bfwAsymptoticVar`, `bfwWaldLower`,
  `bfwWaldUpper`):
  `Papers.«arxiv-1703.05757».bfwObservedInfoMatrix_isSymm`,
  `Papers.«arxiv-1703.05757».bfwAsymptoticCovMatrix_isSymm`,
  `Papers.«arxiv-1703.05757».bfwObservedInfoMatrix_mul_asymptoticCovMatrix`,
  `Papers.«arxiv-1703.05757».bfwWaldUpper_sub_bfwWaldLower`.

## Source correspondence

Cited from `BFWED.tex` (`arXiv:1703.05757v1`):
* `\label{33}`–`\label{34}`, Section 6.1, lines 482–496 (likelihood $L$ and log-likelihood
  $\mathcal{L}$): `bfwLikelihood`, `bfwLogLikelihood`, `exp_bfwLogLikelihood_eq_bfwLikelihood`,
  `log_bfwLikelihood_eq_bfwLogLikelihood`.
* `\label{35}`–`\label{38}`, Section 6.1, lines 502–514 (score equations
  $\partial\mathcal{L}/\partial\alpha = 0$, $\partial\mathcal{L}/\partial\beta = 0$,
  $\partial\mathcal{L}/\partial p = 0$, $\partial\mathcal{L}/\partial q = 0$): `bfwScoreAlpha`,
  `bfwScoreBeta`, `bfwScoreP`, `bfwScoreQ`, `hasDerivAt_bfwLogLikelihood_alpha`,
  `hasDerivAt_bfwLogLikelihood_beta`, `hasDerivAt_bfwLogLikelihood_p`,
  `hasDerivAt_bfwLogLikelihood_q`, `isLocalMax_bfwLogLikelihood_scores_zero`.
* `\label{39}`–`\label{49}` and lines 596–603, Section 6.2 (observed information matrix, inverse
  asymptotic covariance matrix $\mathbf{I}^{-1}$, second partial derivatives with $H_i$, and
  $(1-\lambda)100\%$ Wald confidence intervals): `bfwObservedInfoMatrix`,
  `bfwAsymptoticCovMatrix`, `bfwHessianAux`, `bfwHessAlphaAlpha`, `bfwHessAlphaBeta`,
  `bfwHessAlphaP`, `bfwHessAlphaQ`, `bfwHessBetaBeta`, `bfwHessBetaP`, `bfwHessBetaQ`,
  `bfwHessPP`, `bfwHessPQ`, `bfwHessQQ`, `bfwWaldLower`, `bfwWaldUpper`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_1703_05757

open Filter Function Matrix Set
open scoped BigOperators ENNReal Matrix Nat Topology

/-! ### Section 6.1: Sample Likelihood and Log-Likelihood (`\label{33}`, `\label{34}`) -/

/-- Sample likelihood function
$L(\alpha, \beta, p, q; x) = \prod_{i=1}^n f(x_i; \alpha, \beta, p, q)$
for a complete sample $x = (x_1, \dots, x_n)$ (Equation `\label{33}`). -/
def bfwLikelihood (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, bfwPDFReal α β p q (x i)

/-- Definitional expansion of `bfwLikelihood`. -/
theorem bfwLikelihood_def (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    bfwLikelihood α β p q x = ∏ i : Fin n, bfwPDFReal α β p q (x i) := by rfl

/-- Strict positivity of `bfwLikelihood` for positive parameters and positive sample entries. -/
theorem bfwLikelihood_pos {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q)
    {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    0 < bfwLikelihood α β p q x := by
  rw [bfwLikelihood_def]
  exact Finset.prod_pos fun i _ ↦ bfwPDFReal_pos hα hβ hp hq (hx i)

/-- Nonnegativity of `bfwLikelihood` for all real parameters and sample entries. -/
theorem bfwLikelihood_nonneg (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ bfwLikelihood α β p q x := by
  rw [bfwLikelihood_def]
  exact Finset.prod_nonneg fun i _ ↦ bfwPDFReal_nonneg α β p q (x i)

/-- Sample log-likelihood function $\mathcal{L}(\alpha, \beta, p, q; x)$ for a complete sample
$x = (x_1, \dots, x_n)$ (Equation `\label{34}`). -/
def bfwLogLikelihood (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ) * Real.log (Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)) +
    ∑ i : Fin n, Real.log (α + β / (x i) ^ 2) +
    ∑ i : Fin n, fwExponent α β (x i) -
    q * ∑ i : Fin n, Real.exp (fwExponent α β (x i)) +
    (p - 1) * ∑ i : Fin n, Real.log (1 - Real.exp (-Real.exp (fwExponent α β (x i))))

/-- Definitional expansion of `bfwLogLikelihood`. -/
theorem bfwLogLikelihood_def (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    bfwLogLikelihood α β p q x =
      (n : ℝ) * Real.log (Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)) +
        ∑ i : Fin n, Real.log (α + β / (x i) ^ 2) +
        ∑ i : Fin n, fwExponent α β (x i) -
        q * ∑ i : Fin n, Real.exp (fwExponent α β (x i)) +
        (p - 1) * ∑ i : Fin n,
          Real.log (1 - Real.exp (-Real.exp (fwExponent α β (x i)))) := by rfl

/-- Exponentiating `bfwLogLikelihood` recovers `bfwLikelihood` on positive parameters and positive
sample entries. -/
theorem exp_bfwLogLikelihood_eq_bfwLikelihood {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp : 0 < p) (hq : 0 < q) {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    Real.exp (bfwLogLikelihood α β p q x) = bfwLikelihood α β p q x := by
  let c : ℝ := Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)
  have hc : 0 < c := by
    dsimp only [c]
    have hGp := Real.Gamma_pos_of_pos hp
    have hGq := Real.Gamma_pos_of_pos hq
    have hGpq := Real.Gamma_pos_of_pos (add_pos hp hq)
    positivity
  have hsum : bfwLogLikelihood α β p q x =
      ∑ i : Fin n, (Real.log c + Real.log (α + β / (x i) ^ 2) + fwExponent α β (x i) -
        q * Real.exp (fwExponent α β (x i)) +
        (p - 1) * Real.log (1 - Real.exp (-Real.exp (fwExponent α β (x i))))) := by
    rw [bfwLogLikelihood_def]
    have hn : (n : ℝ) * Real.log c = ∑ _i : Fin n, Real.log c := by simp
    rw [hn, Finset.mul_sum, Finset.mul_sum]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [hsum, Real.exp_sum, bfwLikelihood_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hxi : 0 < x i := hx i
  have hdiv : 0 < α + β / (x i) ^ 2 := by positivity
  have hbase : 0 < 1 - Real.exp (-Real.exp (fwExponent α β (x i))) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.exp_pos _)))
  have hrpow : Real.exp ((p - 1) * Real.log (1 - Real.exp (-Real.exp (fwExponent α β (x i))))) =
      (1 - Real.exp (-Real.exp (fwExponent α β (x i)))) ^ (p - 1) := by
    rw [mul_comm, ← Real.rpow_def_of_pos hbase]
  rw [Real.exp_add, Real.exp_sub, Real.exp_add, Real.exp_add,
    Real.exp_log hc, Real.exp_log hdiv, hrpow,
    bfwPDFReal_of_pos hα hβ hp hq hxi, div_eq_mul_inv,
    ← Real.exp_neg (q * Real.exp (fwExponent α β (x i)))]
  dsimp only [c]
  ring

/-- Logarithm of `bfwLikelihood` equals `bfwLogLikelihood` on positive parameters and positive
sample entries. -/
theorem log_bfwLikelihood_eq_bfwLogLikelihood {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp : 0 < p) (hq : 0 < q) {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    Real.log (bfwLikelihood α β p q x) = bfwLogLikelihood α β p q x := by
  rw [← exp_bfwLogLikelihood_eq_bfwLikelihood hα hβ hp hq hx, Real.log_exp]

/-- Additive decomposition of `bfwLogLikelihood` as the sum of single-observation log-densities. -/
theorem bfwLogLikelihood_eq_sum_log_bfwPDFReal {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp : 0 < p) (hq : 0 < q) {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    bfwLogLikelihood α β p q x = ∑ i : Fin n, Real.log (bfwPDFReal α β p q (x i)) := by
  rw [← log_bfwLikelihood_eq_bfwLogLikelihood hα hβ hp hq hx, bfwLikelihood_def,
    Real.log_prod fun i _ ↦ (bfwPDFReal_pos hα hβ hp hq (hx i)).ne']

/-! ### Private Differentiation Building Blocks -/

private lemma hasDerivAt_fwExponent_alpha (α β y : ℝ) :
    HasDerivAt (fun a ↦ fwExponent a β y) y α := by
  rw [funext fun a ↦ fwExponent_def a β y]
  simpa using ((hasDerivAt_id α).mul_const y).sub_const (β / y)

private lemma hasDerivAt_fwExponent_beta (α β y : ℝ) :
    HasDerivAt (fun b ↦ fwExponent α b y) (-1 / y) β := by
  rw [funext fun b ↦ fwExponent_def α b y]
  refine ((hasDerivAt_const β (α * y)).fun_sub ((hasDerivAt_id β).div_const y)).congr_deriv ?_
  ring

private lemma hasDerivAt_log_add_div_sq_alpha {α β y : ℝ} (hα : 0 < α) (hβ : 0 < β) (hy : 0 < y) :
    HasDerivAt (fun a ↦ Real.log (a + β / y ^ 2)) (y ^ 2 / (β + α * y ^ 2)) α := by
  have hpos : 0 < α + β / y ^ 2 := by positivity
  have h1 : HasDerivAt (fun a ↦ a + β / y ^ 2) 1 α := (hasDerivAt_id α).add_const (β / y ^ 2)
  refine (h1.log hpos.ne').congr_deriv ?_
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy.ne'
  have hden : β + α * y ^ 2 ≠ 0 := by positivity
  field_simp [hy2, hden]
  ring

private lemma hasDerivAt_log_add_div_sq_beta {α β y : ℝ} (hα : 0 < α) (hβ : 0 < β) (hy : 0 < y) :
    HasDerivAt (fun b ↦ Real.log (α + b / y ^ 2)) (1 / (β + α * y ^ 2)) β := by
  have hpos : 0 < α + β / y ^ 2 := by positivity
  have h1 : HasDerivAt (fun b ↦ α + b / y ^ 2) (1 / y ^ 2) β := by
    simpa using (hasDerivAt_const β α).fun_add ((hasDerivAt_id β).div_const (y ^ 2))
  refine (h1.log hpos.ne').congr_deriv ?_
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy.ne'
  have hden : β + α * y ^ 2 ≠ 0 := by positivity
  field_simp [hy2, hden]
  ring

private lemma hasDerivAt_inv_add_mul_sq_alpha {α β y : ℝ} (hα : 0 < α) (hβ : 0 < β) (hy : 0 < y) :
    HasDerivAt (fun a ↦ 1 / (β + a * y ^ 2)) (-y ^ 2 / (β + α * y ^ 2) ^ 2) α := by
  have hden : β + α * y ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun a ↦ β + a * y ^ 2) (y ^ 2) α := by
    simpa using (hasDerivAt_const α β).fun_add ((hasDerivAt_id α).mul_const (y ^ 2))
  refine ((hasDerivAt_const α (1 : ℝ)).fun_div h1 hden).congr_deriv ?_
  ring

private lemma hasDerivAt_inv_add_mul_sq_beta {α β y : ℝ} (hα : 0 < α) (hβ : 0 < β) (hy : 0 < y) :
    HasDerivAt (fun b ↦ 1 / (b + α * y ^ 2)) (-1 / (β + α * y ^ 2) ^ 2) β := by
  have hden : β + α * y ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun b ↦ b + α * y ^ 2) 1 β := (hasDerivAt_id β).add_const (α * y ^ 2)
  refine ((hasDerivAt_const β (1 : ℝ)).fun_div h1 hden).congr_deriv ?_
  ring

private lemma exp_exp_sub_one_pos (u : ℝ) : 0 < Real.exp (Real.exp u) - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (Real.exp_pos u))

private lemma hasDerivAt_log_one_sub_exp_neg_exp (u : ℝ) :
    HasDerivAt (fun t ↦ Real.log (1 - Real.exp (-Real.exp t)))
      (Real.exp u / (Real.exp (Real.exp u) - 1)) u := by
  have hbase : 0 < 1 - Real.exp (-Real.exp u) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.exp_pos u)))
  have h1 : HasDerivAt (fun t ↦ 1 - Real.exp (-Real.exp t))
      (0 - Real.exp (-Real.exp u) * -Real.exp u) u :=
    (hasDerivAt_const u (1 : ℝ)).fun_sub ((Real.hasDerivAt_exp u).fun_neg.exp)
  refine (h1.log hbase.ne').congr_deriv ?_
  have hee : Real.exp (Real.exp u) ≠ 0 := (Real.exp_pos _).ne'
  have hden : Real.exp (Real.exp u) - 1 ≠ 0 := (exp_exp_sub_one_pos u).ne'
  rw [Real.exp_neg]
  field_simp [hee, hden]
  ring

private lemma hasDerivAt_exp_div_exp_exp_sub_one (u : ℝ) :
    HasDerivAt (fun t ↦ Real.exp t / (Real.exp (Real.exp t) - 1))
      (Real.exp u * (Real.exp (Real.exp u) * (1 - Real.exp u) - 1) /
        (Real.exp (Real.exp u) - 1) ^ 2) u := by
  have hden : Real.exp (Real.exp u) - 1 ≠ 0 := (exp_exp_sub_one_pos u).ne'
  have hnum : HasDerivAt (fun t ↦ Real.exp t) (Real.exp u) u := Real.hasDerivAt_exp u
  have hdenom : HasDerivAt (fun t ↦ Real.exp (Real.exp t) - 1)
      (Real.exp (Real.exp u) * Real.exp u) u :=
    ((Real.hasDerivAt_exp u).exp).sub_const 1
  refine (hnum.fun_div hdenom hden).congr_deriv ?_
  ring

private lemma hasDerivAt_log_Gamma_of_pos {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t ↦ Real.log (Real.Gamma t)) (Real.digamma z) z := by
  have hne : ∀ m : ℕ, z ≠ -(m : ℝ) := fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  exact Real.hasDerivAt_log_Gamma hne

private lemma hasDerivAt_digamma_of_pos {z : ℝ} (hz : 0 < z) :
    HasDerivAt Real.digamma (Real.polygamma 1 z) z := by
  have hne : ∀ k : ℕ, z + k ≠ 0 := fun k ↦ by positivity
  have hd : HasDerivAt (Real.polygamma 0) (deriv (Real.polygamma 0) z) z :=
    (Real.differentiableAt_polygamma 0 hne).hasDerivAt
  rw [funext Real.polygamma_zero, ← Real.polygamma_one] at hd
  exact hd

private lemma hasDerivAt_shift_right {f : ℝ → ℝ} {f' : ℝ} (q : ℝ) {p : ℝ}
    (hf : HasDerivAt f f' (p + q)) :
    HasDerivAt (fun r : ℝ ↦ f (r + q)) f' p := by
  have hc : HasDerivAt (fun r : ℝ ↦ r + q) 1 p := by
    simpa using (hasDerivAt_id p).fun_add (hasDerivAt_const p q)
  exact (hf.comp p hc).congr_deriv (mul_one f')

private lemma hasDerivAt_shift_left {f : ℝ → ℝ} {f' : ℝ} (p : ℝ) {q : ℝ}
    (hf : HasDerivAt f f' (p + q)) :
    HasDerivAt (fun s : ℝ ↦ f (p + s)) f' q := by
  have hc : HasDerivAt (fun s : ℝ ↦ p + s) 1 q := by
    simpa using (hasDerivAt_const q p).fun_add (hasDerivAt_id q)
  exact (hf.comp q hc).congr_deriv (mul_one f')

/-! ### Section 6.1: Score Functions and First Partial Derivatives (`\label{35}`–`\label{38}`) -/

/-- Score function $\partial\mathcal{L}/\partial\alpha$ with respect to $\alpha$
(Equation `\label{35}`). -/
def bfwScoreAlpha (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i) ^ 2 / (β + α * (x i) ^ 2) +
    ∑ i : Fin n, x i -
    q * ∑ i : Fin n, x i * Real.exp (fwExponent α β (x i)) +
    (p - 1) * ∑ i : Fin n,
      x i * Real.exp (fwExponent α β (x i)) /
        (Real.exp (Real.exp (fwExponent α β (x i))) - 1)

/-- Definitional expansion of `bfwScoreAlpha`. -/
theorem bfwScoreAlpha_def (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    bfwScoreAlpha α β p q x =
      ∑ i : Fin n, (x i) ^ 2 / (β + α * (x i) ^ 2) +
        ∑ i : Fin n, x i -
        q * ∑ i : Fin n, x i * Real.exp (fwExponent α β (x i)) +
        (p - 1) * ∑ i : Fin n,
          x i * Real.exp (fwExponent α β (x i)) /
            (Real.exp (Real.exp (fwExponent α β (x i))) - 1) := by rfl

/-- Score function $\partial\mathcal{L}/\partial\beta$ with respect to $\beta$
(Equation `\label{36}`). -/
def bfwScoreBeta (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, 1 / (β + α * (x i) ^ 2) -
    ∑ i : Fin n, 1 / x i +
    q * ∑ i : Fin n, (1 / x i) * Real.exp (fwExponent α β (x i)) -
    (p - 1) * ∑ i : Fin n,
      Real.exp (fwExponent α β (x i)) /
        (x i * (Real.exp (Real.exp (fwExponent α β (x i))) - 1))

/-- Definitional expansion of `bfwScoreBeta`. -/
theorem bfwScoreBeta_def (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    bfwScoreBeta α β p q x =
      ∑ i : Fin n, 1 / (β + α * (x i) ^ 2) -
        ∑ i : Fin n, 1 / x i +
        q * ∑ i : Fin n, (1 / x i) * Real.exp (fwExponent α β (x i)) -
        (p - 1) * ∑ i : Fin n,
          Real.exp (fwExponent α β (x i)) /
            (x i * (Real.exp (Real.exp (fwExponent α β (x i))) - 1)) := by rfl

/-- Score function $\partial\mathcal{L}/\partial p$ with respect to $p$
(Equation `\label{37}`). -/
def bfwScoreP (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ) * Real.digamma (p + q) - (n : ℝ) * Real.digamma p +
    ∑ i : Fin n, Real.log (1 - Real.exp (-Real.exp (fwExponent α β (x i))))

/-- Definitional expansion of `bfwScoreP`. -/
theorem bfwScoreP_def (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    bfwScoreP α β p q x =
      (n : ℝ) * Real.digamma (p + q) - (n : ℝ) * Real.digamma p +
        ∑ i : Fin n, Real.log (1 - Real.exp (-Real.exp (fwExponent α β (x i)))) := by rfl

/-- Score function $\partial\mathcal{L}/\partial q$ with respect to $q$
(Equation `\label{38}`). -/
def bfwScoreQ (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ) * Real.digamma (p + q) - (n : ℝ) * Real.digamma q -
    ∑ i : Fin n, Real.exp (fwExponent α β (x i))

/-- Definitional expansion of `bfwScoreQ`. -/
theorem bfwScoreQ_def (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    bfwScoreQ α β p q x =
      (n : ℝ) * Real.digamma (p + q) - (n : ℝ) * Real.digamma q -
        ∑ i : Fin n, Real.exp (fwExponent α β (x i)) := by rfl

/-- Partial derivative of `bfwLogLikelihood` with respect to $\alpha$ equals `bfwScoreAlpha`
(Equation `\label{35}`). -/
theorem hasDerivAt_bfwLogLikelihood_alpha {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun a ↦ bfwLogLikelihood a β p q x) (bfwScoreAlpha α β p q x) α := by
  have h1 : HasDerivAt (fun a ↦ ∑ i : Fin n, Real.log (a + β / (x i) ^ 2))
      (∑ i : Fin n, (x i) ^ 2 / (β + α * (x i) ^ 2)) α :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_log_add_div_sq_alpha hα hβ (hx i)
  have h2 : HasDerivAt (fun a ↦ ∑ i : Fin n, fwExponent a β (x i))
      (∑ i : Fin n, x i) α :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_fwExponent_alpha α β (x i)
  have h3 : HasDerivAt (fun a ↦ ∑ i : Fin n, Real.exp (fwExponent a β (x i)))
      (∑ i : Fin n, x i * Real.exp (fwExponent α β (x i))) α := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact ((hasDerivAt_fwExponent_alpha α β (x i)).exp).congr_deriv (mul_comm _ _)
  have h4 : HasDerivAt
      (fun a ↦ ∑ i : Fin n, Real.log (1 - Real.exp (-Real.exp (fwExponent a β (x i)))))
      (∑ i : Fin n, x i * Real.exp (fwExponent α β (x i)) /
        (Real.exp (Real.exp (fwExponent α β (x i))) - 1)) α := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    refine ((hasDerivAt_log_one_sub_exp_neg_exp (fwExponent α β (x i))).comp α
      (hasDerivAt_fwExponent_alpha α β (x i))).congr_deriv ?_
    ring
  rw [funext fun a ↦ bfwLogLikelihood_def a β p q x, bfwScoreAlpha_def]
  refine ((((hasDerivAt_const α _).fun_add h1).fun_add h2).fun_sub (h3.const_mul q)).fun_add
    (h4.const_mul (p - 1)) |>.congr_deriv ?_
  ring

/-- Partial derivative of `bfwLogLikelihood` with respect to $\beta$ equals `bfwScoreBeta`
(Equation `\label{36}`). -/
theorem hasDerivAt_bfwLogLikelihood_beta {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun b ↦ bfwLogLikelihood α b p q x) (bfwScoreBeta α β p q x) β := by
  have h1 : HasDerivAt (fun b ↦ ∑ i : Fin n, Real.log (α + b / (x i) ^ 2))
      (∑ i : Fin n, 1 / (β + α * (x i) ^ 2)) β :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_log_add_div_sq_beta hα hβ (hx i)
  have h2 : HasDerivAt (fun b ↦ ∑ i : Fin n, fwExponent α b (x i))
      (-∑ i : Fin n, 1 / x i) β := by
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact (hasDerivAt_fwExponent_beta α β (x i)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun b ↦ ∑ i : Fin n, Real.exp (fwExponent α b (x i)))
      (-∑ i : Fin n, (1 / x i) * Real.exp (fwExponent α β (x i))) β := by
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact ((hasDerivAt_fwExponent_beta α β (x i)).exp).congr_deriv (by ring)
  have h4 : HasDerivAt
      (fun b ↦ ∑ i : Fin n, Real.log (1 - Real.exp (-Real.exp (fwExponent α b (x i)))))
      (-∑ i : Fin n, Real.exp (fwExponent α β (x i)) /
        (x i * (Real.exp (Real.exp (fwExponent α β (x i))) - 1))) β := by
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    refine ((hasDerivAt_log_one_sub_exp_neg_exp (fwExponent α β (x i))).comp β
      (hasDerivAt_fwExponent_beta α β (x i))).congr_deriv ?_
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [funext fun b ↦ bfwLogLikelihood_def α b p q x, bfwScoreBeta_def]
  refine ((((hasDerivAt_const β _).fun_add h1).fun_add h2).fun_sub (h3.const_mul q)).fun_add
    (h4.const_mul (p - 1)) |>.congr_deriv ?_
  ring

/-- Partial derivative of `bfwLogLikelihood` with respect to $p$ equals `bfwScoreP`
(Equation `\label{37}`). -/
theorem hasDerivAt_bfwLogLikelihood_p {α β p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {n : ℕ} (x : Fin n → ℝ) :
    HasDerivAt (fun r ↦ bfwLogLikelihood α β r q x) (bfwScoreP α β p q x) p := by
  have hpq : 0 < p + q := add_pos hp hq
  have hGq : Real.Gamma q ≠ 0 := (Real.Gamma_pos_of_pos hq).ne'
  have hlog : ∀ᶠ r in 𝓝 p, Real.log (Real.Gamma (r + q) / (Real.Gamma r * Real.Gamma q)) =
      Real.log (Real.Gamma (r + q)) - Real.log (Real.Gamma r) - Real.log (Real.Gamma q) := by
    filter_upwards [eventually_gt_nhds hp] with r hr
    have hrp : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
    have hrpq : Real.Gamma (r + q) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hr hq)).ne'
    rw [Real.log_div hrpq (mul_ne_zero hrp hGq), Real.log_mul hrp hGq, sub_sub]
  have hd_pq : HasDerivAt (fun r ↦ Real.log (Real.Gamma (r + q))) (Real.digamma (p + q)) p :=
    hasDerivAt_shift_right q (hasDerivAt_log_Gamma_of_pos hpq)
  have hd_p : HasDerivAt (fun r ↦ Real.log (Real.Gamma r)) (Real.digamma p) p :=
    hasDerivAt_log_Gamma_of_pos hp
  have hd_const : HasDerivAt
      (fun r ↦ Real.log (Real.Gamma (r + q) / (Real.Gamma r * Real.Gamma q)))
      (Real.digamma (p + q) - Real.digamma p) p :=
    ((hd_pq.fun_sub hd_p).sub_const (Real.log (Real.Gamma q))).congr_of_eventuallyEq hlog
  have hd_mid : HasDerivAt
      (fun _ : ℝ ↦ ∑ i : Fin n, Real.log (α + β / (x i) ^ 2) +
        ∑ i : Fin n, fwExponent α β (x i) - q * ∑ i : Fin n, Real.exp (fwExponent α β (x i)))
      0 p :=
    hasDerivAt_const p _
  have hd_last : HasDerivAt
      (fun r ↦ (r - 1) * ∑ i : Fin n, Real.log (1 - Real.exp (-Real.exp (fwExponent α β (x i)))))
      (∑ i : Fin n, Real.log (1 - Real.exp (-Real.exp (fwExponent α β (x i))))) p := by
    simpa using ((hasDerivAt_id p).sub_const (1 : ℝ)).mul_const _
  rw [bfwScoreP_def]
  refine ((((hd_const.const_mul (n : ℝ)).fun_add hd_mid).fun_add hd_last).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ by rw [bfwLogLikelihood_def]; ring)).congr_deriv ?_
  ring

/-- Partial derivative of `bfwLogLikelihood` with respect to $q$ equals `bfwScoreQ`
(Equation `\label{38}`). -/
theorem hasDerivAt_bfwLogLikelihood_q {α β p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {n : ℕ} (x : Fin n → ℝ) :
    HasDerivAt (fun s ↦ bfwLogLikelihood α β p s x) (bfwScoreQ α β p q x) q := by
  have hpq : 0 < p + q := add_pos hp hq
  have hGp : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  have hlog : ∀ᶠ s in 𝓝 q, Real.log (Real.Gamma (p + s) / (Real.Gamma p * Real.Gamma s)) =
      Real.log (Real.Gamma (p + s)) - Real.log (Real.Gamma p) - Real.log (Real.Gamma s) := by
    filter_upwards [eventually_gt_nhds hq] with s hs
    have hsq : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
    have hspq : Real.Gamma (p + s) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hp hs)).ne'
    rw [Real.log_div hspq (mul_ne_zero hGp hsq), Real.log_mul hGp hsq, sub_sub]
  have hd_pq : HasDerivAt (fun s ↦ Real.log (Real.Gamma (p + s))) (Real.digamma (p + q)) q :=
    hasDerivAt_shift_left p (hasDerivAt_log_Gamma_of_pos hpq)
  have hd_q : HasDerivAt (fun s ↦ Real.log (Real.Gamma s)) (Real.digamma q) q :=
    hasDerivAt_log_Gamma_of_pos hq
  have hd_const : HasDerivAt
      (fun s ↦ Real.log (Real.Gamma (p + s) / (Real.Gamma p * Real.Gamma s)))
      (Real.digamma (p + q) - Real.digamma q) q :=
    ((hd_pq.sub_const (Real.log (Real.Gamma p))).fun_sub hd_q).congr_of_eventuallyEq hlog
  have hd_mid : HasDerivAt
      (fun _ : ℝ ↦ ∑ i : Fin n, Real.log (α + β / (x i) ^ 2) +
        ∑ i : Fin n, fwExponent α β (x i))
      0 q :=
    hasDerivAt_const q _
  have hd_qterm : HasDerivAt
      (fun s ↦ s * ∑ i : Fin n, Real.exp (fwExponent α β (x i)))
      (∑ i : Fin n, Real.exp (fwExponent α β (x i))) q := by
    simpa using (hasDerivAt_id q).mul_const _
  have hd_last : HasDerivAt
      (fun _ : ℝ ↦ (p - 1) *
        ∑ i : Fin n, Real.log (1 - Real.exp (-Real.exp (fwExponent α β (x i)))))
      0 q :=
    hasDerivAt_const q _
  rw [bfwScoreQ_def]
  refine (((((hd_const.const_mul (n : ℝ)).fun_add hd_mid).fun_sub hd_qterm).fun_add
    hd_last).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by rw [bfwLogLikelihood_def]; ring)).congr_deriv ?_
  ring

/-- First-order MLE stationarity: at any interior coordinatewise local extremum
$(\alpha, \beta, p, q)$ of `bfwLogLikelihood`, all four score functions vanish
(Equations `\label{35}`–`\label{38}`). -/
theorem isLocalExtr_bfwLogLikelihood_scores_zero {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp : 0 < p) (hq : 0 < q) {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (hα_extr : IsLocalExtr (fun a ↦ bfwLogLikelihood a β p q x) α)
    (hβ_extr : IsLocalExtr (fun b ↦ bfwLogLikelihood α b p q x) β)
    (hp_extr : IsLocalExtr (fun r ↦ bfwLogLikelihood α β r q x) p)
    (hq_extr : IsLocalExtr (fun s ↦ bfwLogLikelihood α β p s x) q) :
    bfwScoreAlpha α β p q x = 0 ∧ bfwScoreBeta α β p q x = 0 ∧
      bfwScoreP α β p q x = 0 ∧ bfwScoreQ α β p q x = 0 :=
  ⟨hα_extr.hasDerivAt_eq_zero (hasDerivAt_bfwLogLikelihood_alpha hα hβ hx),
   hβ_extr.hasDerivAt_eq_zero (hasDerivAt_bfwLogLikelihood_beta hα hβ hx),
   hp_extr.hasDerivAt_eq_zero (hasDerivAt_bfwLogLikelihood_p hp hq x),
   hq_extr.hasDerivAt_eq_zero (hasDerivAt_bfwLogLikelihood_q hp hq x)⟩

/-- At any interior coordinatewise local maximizer of `bfwLogLikelihood`, all four score functions
vanish. -/
theorem isLocalMax_bfwLogLikelihood_scores_zero {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp : 0 < p) (hq : 0 < q) {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (hα_max : IsLocalMax (fun a ↦ bfwLogLikelihood a β p q x) α)
    (hβ_max : IsLocalMax (fun b ↦ bfwLogLikelihood α b p q x) β)
    (hp_max : IsLocalMax (fun r ↦ bfwLogLikelihood α β r q x) p)
    (hq_max : IsLocalMax (fun s ↦ bfwLogLikelihood α β p s x) q) :
    bfwScoreAlpha α β p q x = 0 ∧ bfwScoreBeta α β p q x = 0 ∧
      bfwScoreP α β p q x = 0 ∧ bfwScoreQ α β p q x = 0 :=
  isLocalExtr_bfwLogLikelihood_scores_zero hα hβ hp hq hx
    (Or.inr hα_max) (Or.inr hβ_max) (Or.inr hp_max) (Or.inr hq_max)

/-- Partial derivative of `bfwLikelihood` with respect to $\alpha$ equals
`bfwLikelihood α β p q x * bfwScoreAlpha α β p q x`. -/
theorem hasDerivAt_bfwLikelihood_alpha {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp : 0 < p) (hq : 0 < q) {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun a ↦ bfwLikelihood a β p q x)
      (bfwLikelihood α β p q x * bfwScoreAlpha α β p q x) α := by
  have hev : (fun a ↦ bfwLikelihood a β p q x) =ᶠ[𝓝 α]
      (fun a ↦ Real.exp (bfwLogLikelihood a β p q x)) := by
    filter_upwards [eventually_gt_nhds hα] with a ha
    exact (exp_bfwLogLikelihood_eq_bfwLikelihood ha hβ hp hq hx).symm
  refine ((hasDerivAt_bfwLogLikelihood_alpha hα hβ hx).exp.congr_of_eventuallyEq
    hev).congr_deriv ?_
  rw [exp_bfwLogLikelihood_eq_bfwLikelihood hα hβ hp hq hx]

/-- Partial derivative of `bfwLikelihood` with respect to $\beta$ equals
`bfwLikelihood α β p q x * bfwScoreBeta α β p q x`. -/
theorem hasDerivAt_bfwLikelihood_beta {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp : 0 < p) (hq : 0 < q) {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun b ↦ bfwLikelihood α b p q x)
      (bfwLikelihood α β p q x * bfwScoreBeta α β p q x) β := by
  have hev : (fun b ↦ bfwLikelihood α b p q x) =ᶠ[𝓝 β]
      (fun b ↦ Real.exp (bfwLogLikelihood α b p q x)) := by
    filter_upwards [eventually_gt_nhds hβ] with b hb
    exact (exp_bfwLogLikelihood_eq_bfwLikelihood hα hb hp hq hx).symm
  refine ((hasDerivAt_bfwLogLikelihood_beta hα hβ hx).exp.congr_of_eventuallyEq
    hev).congr_deriv ?_
  rw [exp_bfwLogLikelihood_eq_bfwLikelihood hα hβ hp hq hx]

/-- Partial derivative of `bfwLikelihood` with respect to $p$ equals
`bfwLikelihood α β p q x * bfwScoreP α β p q x`. -/
theorem hasDerivAt_bfwLikelihood_p {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp : 0 < p) (hq : 0 < q) {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun r ↦ bfwLikelihood α β r q x)
      (bfwLikelihood α β p q x * bfwScoreP α β p q x) p := by
  have hev : (fun r ↦ bfwLikelihood α β r q x) =ᶠ[𝓝 p]
      (fun r ↦ Real.exp (bfwLogLikelihood α β r q x)) := by
    filter_upwards [eventually_gt_nhds hp] with r hr
    exact (exp_bfwLogLikelihood_eq_bfwLikelihood hα hβ hr hq hx).symm
  refine ((hasDerivAt_bfwLogLikelihood_p hp hq x).exp.congr_of_eventuallyEq
    hev).congr_deriv ?_
  rw [exp_bfwLogLikelihood_eq_bfwLikelihood hα hβ hp hq hx]

/-- Partial derivative of `bfwLikelihood` with respect to $q$ equals
`bfwLikelihood α β p q x * bfwScoreQ α β p q x`. -/
theorem hasDerivAt_bfwLikelihood_q {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp : 0 < p) (hq : 0 < q) {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun s ↦ bfwLikelihood α β p s x)
      (bfwLikelihood α β p q x * bfwScoreQ α β p q x) q := by
  have hev : (fun s ↦ bfwLikelihood α β p s x) =ᶠ[𝓝 q]
      (fun s ↦ Real.exp (bfwLogLikelihood α β p s x)) := by
    filter_upwards [eventually_gt_nhds hq] with s hs
    exact (exp_bfwLogLikelihood_eq_bfwLikelihood hα hβ hp hs hx).symm
  refine ((hasDerivAt_bfwLogLikelihood_q hp hq x).exp.congr_of_eventuallyEq
    hev).congr_deriv ?_
  rw [exp_bfwLogLikelihood_eq_bfwLikelihood hα hβ hp hq hx]

/-- At any interior coordinatewise local maximizer of `bfwLikelihood`, all four score functions
vanish. -/
theorem isLocalMax_bfwLikelihood_scores_zero {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp : 0 < p) (hq : 0 < q) {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (hα_max : IsLocalMax (fun a ↦ bfwLikelihood a β p q x) α)
    (hβ_max : IsLocalMax (fun b ↦ bfwLikelihood α b p q x) β)
    (hp_max : IsLocalMax (fun r ↦ bfwLikelihood α β r q x) p)
    (hq_max : IsLocalMax (fun s ↦ bfwLikelihood α β p s x) q) :
    bfwScoreAlpha α β p q x = 0 ∧ bfwScoreBeta α β p q x = 0 ∧
      bfwScoreP α β p q x = 0 ∧ bfwScoreQ α β p q x = 0 := by
  have hL : bfwLikelihood α β p q x ≠ 0 := (bfwLikelihood_pos hα hβ hp hq hx).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (mul_eq_zero.mp (hα_max.hasDerivAt_eq_zero
      (hasDerivAt_bfwLikelihood_alpha hα hβ hp hq hx))).resolve_left hL
  · exact (mul_eq_zero.mp (hβ_max.hasDerivAt_eq_zero
      (hasDerivAt_bfwLikelihood_beta hα hβ hp hq hx))).resolve_left hL
  · exact (mul_eq_zero.mp (hp_max.hasDerivAt_eq_zero
      (hasDerivAt_bfwLikelihood_p hα hβ hp hq hx))).resolve_left hL
  · exact (mul_eq_zero.mp (hq_max.hasDerivAt_eq_zero
      (hasDerivAt_bfwLikelihood_q hα hβ hp hq hx))).resolve_left hL

/-! ### Section 6.2: Second Partial Derivatives (`\label{40}`–`\label{49}`) -/

/-- Auxiliary observation quantity $H_i$ appearing in the second partial derivatives of the BFW
log-likelihood (Equation after `\label{49}`, line 592). -/
def bfwHessianAux (α β y : ℝ) : ℝ :=
  y * Real.exp (fwExponent α β y) *
    (Real.exp (Real.exp (fwExponent α β y)) * (1 - Real.exp (fwExponent α β y)) - 1) /
    (Real.exp (Real.exp (fwExponent α β y)) - 1) ^ 2

/-- Definitional expansion of `bfwHessianAux`. -/
theorem bfwHessianAux_def (α β y : ℝ) :
    bfwHessianAux α β y =
      y * Real.exp (fwExponent α β y) *
        (Real.exp (Real.exp (fwExponent α β y)) * (1 - Real.exp (fwExponent α β y)) - 1) /
        (Real.exp (Real.exp (fwExponent α β y)) - 1) ^ 2 := by rfl

/-- For every positive observation $y > 0$, `bfwHessianAux α β y` is strictly negative. -/
theorem bfwHessianAux_neg (α β : ℝ) {y : ℝ} (hy : 0 < y) :
    bfwHessianAux α β y < 0 := by
  let v : ℝ := Real.exp (fwExponent α β y)
  have hv : 0 < v := Real.exp_pos _
  have h1 : Real.exp v * (1 - v) - 1 < 0 := by
    rcases le_or_gt 1 v with hv1 | hv1
    · have hexp : 0 < Real.exp v := Real.exp_pos v
      nlinarith
    · have h1m : 0 < 1 - v := by linarith
      have hneg : 1 - v < Real.exp (-v) := by
        linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hv.ne')]
      have hmul : (1 - v) * Real.exp v < Real.exp (-v) * Real.exp v :=
        mul_lt_mul_of_pos_right hneg (Real.exp_pos v)
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
  have hnum : y * v * (Real.exp v * (1 - v) - 1) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hy hv) h1
  have hden : 0 < (Real.exp v - 1) ^ 2 := sq_pos_of_pos (exp_exp_sub_one_pos _)
  rw [bfwHessianAux_def]
  exact div_neg_of_neg_of_pos hnum hden

/-- For every positive observation $y > 0$, `bfwHessianAux α β y` is nonzero. -/
theorem bfwHessianAux_ne_zero (α β : ℝ) {y : ℝ} (hy : 0 < y) :
    bfwHessianAux α β y ≠ 0 :=
  (bfwHessianAux_neg α β hy).ne

/-- Second partial derivative $\partial^2\mathcal{L}/\partial\alpha^2$ (Equation `\label{40}`). -/
def bfwHessAlphaAlpha (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  -∑ i : Fin n, (x i) ^ 4 / (β + α * (x i) ^ 2) ^ 2 -
    q * ∑ i : Fin n, (x i) ^ 2 * Real.exp (fwExponent α β (x i)) +
    (p - 1) * ∑ i : Fin n, x i * bfwHessianAux α β (x i)

/-- Definitional expansion of `bfwHessAlphaAlpha`. -/
theorem bfwHessAlphaAlpha_def (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    bfwHessAlphaAlpha α β p q x =
      -∑ i : Fin n, (x i) ^ 4 / (β + α * (x i) ^ 2) ^ 2 -
        q * ∑ i : Fin n, (x i) ^ 2 * Real.exp (fwExponent α β (x i)) +
        (p - 1) * ∑ i : Fin n, x i * bfwHessianAux α β (x i) := by rfl

/-- Corrected mixed second partial derivative $\partial^2\mathcal{L}/\partial\alpha\partial\beta$
(repairing the missing $1 / x_i$ factor in Equation `\label{41}`). -/
def bfwHessAlphaBeta (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  -∑ i : Fin n, (x i) ^ 2 / (β + α * (x i) ^ 2) ^ 2 +
    q * ∑ i : Fin n, Real.exp (fwExponent α β (x i)) -
    (p - 1) * ∑ i : Fin n, bfwHessianAux α β (x i) / x i

/-- Definitional expansion of `bfwHessAlphaBeta`. -/
theorem bfwHessAlphaBeta_def (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    bfwHessAlphaBeta α β p q x =
      -∑ i : Fin n, (x i) ^ 2 / (β + α * (x i) ^ 2) ^ 2 +
        q * ∑ i : Fin n, Real.exp (fwExponent α β (x i)) -
        (p - 1) * ∑ i : Fin n, bfwHessianAux α β (x i) / x i := by rfl

/-- Mixed second partial derivative $\partial^2\mathcal{L}/\partial\alpha\partial p$
(Equation `\label{42}`). -/
def bfwHessAlphaP (α β _p _q : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n,
    x i * Real.exp (fwExponent α β (x i)) /
      (Real.exp (Real.exp (fwExponent α β (x i))) - 1)

/-- Definitional expansion of `bfwHessAlphaP`. -/
theorem bfwHessAlphaP_def (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    bfwHessAlphaP α β p q x =
      ∑ i : Fin n,
        x i * Real.exp (fwExponent α β (x i)) /
          (Real.exp (Real.exp (fwExponent α β (x i))) - 1) := by rfl

/-- Mixed second partial derivative $\partial^2\mathcal{L}/\partial\alpha\partial q$
(Equation `\label{43}`). -/
def bfwHessAlphaQ (α β _p _q : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  -∑ i : Fin n, x i * Real.exp (fwExponent α β (x i))

/-- Definitional expansion of `bfwHessAlphaQ`. -/
theorem bfwHessAlphaQ_def (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    bfwHessAlphaQ α β p q x = -∑ i : Fin n, x i * Real.exp (fwExponent α β (x i)) := by rfl

/-- Corrected second partial derivative $\partial^2\mathcal{L}/\partial\beta^2$
(repairing the missing $1 / x_i$ factor in Equation `\label{44}`). -/
def bfwHessBetaBeta (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  -∑ i : Fin n, 1 / (β + α * (x i) ^ 2) ^ 2 -
    q * ∑ i : Fin n, Real.exp (fwExponent α β (x i)) / (x i) ^ 2 +
    (p - 1) * ∑ i : Fin n, bfwHessianAux α β (x i) / (x i) ^ 3

/-- Definitional expansion of `bfwHessBetaBeta`. -/
theorem bfwHessBetaBeta_def (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    bfwHessBetaBeta α β p q x =
      -∑ i : Fin n, 1 / (β + α * (x i) ^ 2) ^ 2 -
        q * ∑ i : Fin n, Real.exp (fwExponent α β (x i)) / (x i) ^ 2 +
        (p - 1) * ∑ i : Fin n, bfwHessianAux α β (x i) / (x i) ^ 3 := by rfl

/-- Mixed second partial derivative $\partial^2\mathcal{L}/\partial\beta\partial p$
(Equation `\label{45}`). -/
def bfwHessBetaP (α β _p _q : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  -∑ i : Fin n,
    Real.exp (fwExponent α β (x i)) /
      (x i * (Real.exp (Real.exp (fwExponent α β (x i))) - 1))

/-- Definitional expansion of `bfwHessBetaP`. -/
theorem bfwHessBetaP_def (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    bfwHessBetaP α β p q x =
      -∑ i : Fin n,
        Real.exp (fwExponent α β (x i)) /
          (x i * (Real.exp (Real.exp (fwExponent α β (x i))) - 1)) := by rfl

/-- Mixed second partial derivative $\partial^2\mathcal{L}/\partial\beta\partial q$
(Equation `\label{46}`). -/
def bfwHessBetaQ (α β _p _q : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, Real.exp (fwExponent α β (x i)) / x i

/-- Definitional expansion of `bfwHessBetaQ`. -/
theorem bfwHessBetaQ_def (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    bfwHessBetaQ α β p q x = ∑ i : Fin n, Real.exp (fwExponent α β (x i)) / x i := by rfl

/-- Second partial derivative $\partial^2\mathcal{L}/\partial p^2$ (Equation `\label{47}`). -/
def bfwHessPP (_α _β p q : ℝ) {n : ℕ} (_x : Fin n → ℝ) : ℝ :=
  (n : ℝ) * Real.polygamma 1 (p + q) - (n : ℝ) * Real.polygamma 1 p

/-- Definitional expansion of `bfwHessPP`. -/
theorem bfwHessPP_def (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    bfwHessPP α β p q x = (n : ℝ) * Real.polygamma 1 (p + q) - (n : ℝ) * Real.polygamma 1 p := by
  rfl

/-- Mixed second partial derivative $\partial^2\mathcal{L}/\partial p\partial q$
(Equation `\label{48}`). -/
def bfwHessPQ (_α _β p q : ℝ) {n : ℕ} (_x : Fin n → ℝ) : ℝ :=
  (n : ℝ) * Real.polygamma 1 (p + q)

/-- Definitional expansion of `bfwHessPQ`. -/
theorem bfwHessPQ_def (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    bfwHessPQ α β p q x = (n : ℝ) * Real.polygamma 1 (p + q) := by rfl

/-- Second partial derivative $\partial^2\mathcal{L}/\partial q^2$ (Equation `\label{49}`). -/
def bfwHessQQ (_α _β p q : ℝ) {n : ℕ} (_x : Fin n → ℝ) : ℝ :=
  (n : ℝ) * Real.polygamma 1 (p + q) - (n : ℝ) * Real.polygamma 1 q

/-- Definitional expansion of `bfwHessQQ`. -/
theorem bfwHessQQ_def (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    bfwHessQQ α β p q x = (n : ℝ) * Real.polygamma 1 (p + q) - (n : ℝ) * Real.polygamma 1 q := by
  rfl

/-- Second partial derivative $\partial(\text{bfwScoreAlpha})/\partial\alpha =
\text{bfwHessAlphaAlpha}$ (Equation `\label{40}`). -/
theorem hasDerivAt_bfwScoreAlpha_alpha {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun a ↦ bfwScoreAlpha a β p q x) (bfwHessAlphaAlpha α β p q x) α := by
  have h1 : HasDerivAt (fun a ↦ ∑ i : Fin n, (x i) ^ 2 / (β + a * (x i) ^ 2))
      (-∑ i : Fin n, (x i) ^ 4 / (β + α * (x i) ^ 2) ^ 2) α := by
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hd := (hasDerivAt_inv_add_mul_sq_alpha hα hβ (hx i)).const_mul ((x i) ^ 2)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun a ↦ by ring)).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun a ↦ ∑ i : Fin n, x i * Real.exp (fwExponent a β (x i)))
      (∑ i : Fin n, (x i) ^ 2 * Real.exp (fwExponent α β (x i))) α := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact ((hasDerivAt_fwExponent_alpha α β (x i)).exp.const_mul (x i)).congr_deriv (by ring)
  have h3 : HasDerivAt
      (fun a ↦ ∑ i : Fin n, x i * Real.exp (fwExponent a β (x i)) /
        (Real.exp (Real.exp (fwExponent a β (x i))) - 1))
      (∑ i : Fin n, x i * bfwHessianAux α β (x i)) α := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hd := ((hasDerivAt_exp_div_exp_exp_sub_one (fwExponent α β (x i))).comp α
      (hasDerivAt_fwExponent_alpha α β (x i))).const_mul (x i)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun a ↦ by
      simp only [Function.comp_apply]; ring)).congr_deriv ?_
    rw [bfwHessianAux_def]
    ring
  rw [funext fun a ↦ bfwScoreAlpha_def a β p q x, bfwHessAlphaAlpha_def]
  refine (((h1.fun_add (hasDerivAt_const α _)).fun_sub (h2.const_mul q)).fun_add
    (h3.const_mul (p - 1))).congr_deriv ?_
  ring

/-- Mixed second partial derivative $\partial(\text{bfwScoreAlpha})/\partial\beta =
\text{bfwHessAlphaBeta}$. -/
theorem hasDerivAt_bfwScoreAlpha_beta {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun b ↦ bfwScoreAlpha α b p q x) (bfwHessAlphaBeta α β p q x) β := by
  have h1 : HasDerivAt (fun b ↦ ∑ i : Fin n, (x i) ^ 2 / (b + α * (x i) ^ 2))
      (-∑ i : Fin n, (x i) ^ 2 / (β + α * (x i) ^ 2) ^ 2) β := by
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hd := (hasDerivAt_inv_add_mul_sq_beta hα hβ (hx i)).const_mul ((x i) ^ 2)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun b ↦ by ring)).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun b ↦ ∑ i : Fin n, x i * Real.exp (fwExponent α b (x i)))
      (-∑ i : Fin n, Real.exp (fwExponent α β (x i))) β := by
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hxi : x i ≠ 0 := (hx i).ne'
    refine ((hasDerivAt_fwExponent_beta α β (x i)).exp.const_mul (x i)).congr_deriv ?_
    field_simp [hxi]
  have h3 : HasDerivAt
      (fun b ↦ ∑ i : Fin n, x i * Real.exp (fwExponent α b (x i)) /
        (Real.exp (Real.exp (fwExponent α b (x i))) - 1))
      (-∑ i : Fin n, bfwHessianAux α β (x i) / x i) β := by
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hxi : x i ≠ 0 := (hx i).ne'
    have hd := ((hasDerivAt_exp_div_exp_exp_sub_one (fwExponent α β (x i))).comp β
      (hasDerivAt_fwExponent_beta α β (x i))).const_mul (x i)
    refine (hd.congr_of_eventuallyEq
      (Eventually.of_forall fun b ↦ by simp only [Function.comp_apply]; ring)).congr_deriv ?_
    rw [bfwHessianAux_def]
    field_simp [hxi]
  rw [funext fun b ↦ bfwScoreAlpha_def α b p q x, bfwHessAlphaBeta_def]
  refine (((h1.fun_add (hasDerivAt_const β _)).fun_sub (h2.const_mul q)).fun_add
    (h3.const_mul (p - 1))).congr_deriv ?_
  ring

/-- Mixed second partial derivative $\partial(\text{bfwScoreAlpha})/\partial p =
\text{bfwHessAlphaP}$ (Equation `\label{42}`). -/
theorem hasDerivAt_bfwScoreAlpha_p (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    HasDerivAt (fun r ↦ bfwScoreAlpha α β r q x) (bfwHessAlphaP α β p q x) p := by
  rw [funext fun r ↦ bfwScoreAlpha_def α β r q x, bfwHessAlphaP_def]
  refine ((hasDerivAt_const p _).fun_add
    (((hasDerivAt_id p).sub_const (1 : ℝ)).mul_const _)).congr_deriv ?_
  ring

/-- Mixed second partial derivative $\partial(\text{bfwScoreAlpha})/\partial q =
\text{bfwHessAlphaQ}$ (Equation `\label{43}`). -/
theorem hasDerivAt_bfwScoreAlpha_q (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    HasDerivAt (fun s ↦ bfwScoreAlpha α β p s x) (bfwHessAlphaQ α β p q x) q := by
  rw [funext fun s ↦ bfwScoreAlpha_def α β p s x, bfwHessAlphaQ_def]
  refine (((hasDerivAt_const q _).fun_sub ((hasDerivAt_id q).mul_const _)).fun_add
    (hasDerivAt_const q _)).congr_deriv ?_
  ring

/-- Mixed second partial derivative $\partial(\text{bfwScoreBeta})/\partial\alpha =
\text{bfwHessAlphaBeta}$. -/
theorem hasDerivAt_bfwScoreBeta_alpha {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun a ↦ bfwScoreBeta a β p q x) (bfwHessAlphaBeta α β p q x) α := by
  have h1 : HasDerivAt (fun a ↦ ∑ i : Fin n, 1 / (β + a * (x i) ^ 2))
      (-∑ i : Fin n, (x i) ^ 2 / (β + α * (x i) ^ 2) ^ 2) α := by
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact (hasDerivAt_inv_add_mul_sq_alpha hα hβ (hx i)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun a ↦ ∑ i : Fin n, (1 / x i) * Real.exp (fwExponent a β (x i)))
      (∑ i : Fin n, Real.exp (fwExponent α β (x i))) α := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hxi : x i ≠ 0 := (hx i).ne'
    refine ((hasDerivAt_fwExponent_alpha α β (x i)).exp.const_mul (1 / x i)).congr_deriv ?_
    field_simp [hxi]
  have h3 : HasDerivAt
      (fun a ↦ ∑ i : Fin n, Real.exp (fwExponent a β (x i)) /
        (x i * (Real.exp (Real.exp (fwExponent a β (x i))) - 1)))
      (∑ i : Fin n, bfwHessianAux α β (x i) / x i) α := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hxi : x i ≠ 0 := (hx i).ne'
    have hd := ((hasDerivAt_exp_div_exp_exp_sub_one (fwExponent α β (x i))).comp α
      (hasDerivAt_fwExponent_alpha α β (x i))).const_mul (1 / x i)
    refine (hd.congr_of_eventuallyEq
      (Eventually.of_forall fun a ↦ by
        simp only [Function.comp_apply, div_eq_mul_inv, mul_inv]; ring)).congr_deriv ?_
    rw [bfwHessianAux_def]
    field_simp [hxi]
  rw [funext fun a ↦ bfwScoreBeta_def a β p q x, bfwHessAlphaBeta_def]
  refine (((h1.fun_sub (hasDerivAt_const α _)).fun_add (h2.const_mul q)).fun_sub
    (h3.const_mul (p - 1))).congr_deriv ?_
  ring

/-- Second partial derivative $\partial(\text{bfwScoreBeta})/\partial\beta =
\text{bfwHessBetaBeta}$. -/
theorem hasDerivAt_bfwScoreBeta_beta {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun b ↦ bfwScoreBeta α b p q x) (bfwHessBetaBeta α β p q x) β := by
  have h1 : HasDerivAt (fun b ↦ ∑ i : Fin n, 1 / (b + α * (x i) ^ 2))
      (-∑ i : Fin n, 1 / (β + α * (x i) ^ 2) ^ 2) β := by
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact (hasDerivAt_inv_add_mul_sq_beta hα hβ (hx i)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun b ↦ ∑ i : Fin n, (1 / x i) * Real.exp (fwExponent α b (x i)))
      (-∑ i : Fin n, Real.exp (fwExponent α β (x i)) / (x i) ^ 2) β := by
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    refine ((hasDerivAt_fwExponent_beta α β (x i)).exp.const_mul (1 / x i)).congr_deriv ?_
    ring
  have h3 : HasDerivAt
      (fun b ↦ ∑ i : Fin n, Real.exp (fwExponent α b (x i)) /
        (x i * (Real.exp (Real.exp (fwExponent α b (x i))) - 1)))
      (-∑ i : Fin n, bfwHessianAux α β (x i) / (x i) ^ 3) β := by
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hxi : x i ≠ 0 := (hx i).ne'
    have hd := ((hasDerivAt_exp_div_exp_exp_sub_one (fwExponent α β (x i))).comp β
      (hasDerivAt_fwExponent_beta α β (x i))).const_mul (1 / x i)
    refine (hd.congr_of_eventuallyEq
      (Eventually.of_forall fun b ↦ by
        simp only [Function.comp_apply, div_eq_mul_inv, mul_inv]; ring)).congr_deriv ?_
    rw [bfwHessianAux_def]
    field_simp [hxi]
  rw [funext fun b ↦ bfwScoreBeta_def α b p q x, bfwHessBetaBeta_def]
  refine (((h1.fun_sub (hasDerivAt_const β _)).fun_add (h2.const_mul q)).fun_sub
    (h3.const_mul (p - 1))).congr_deriv ?_
  ring

/-- Mixed second partial derivative $\partial(\text{bfwScoreBeta})/\partial p =
\text{bfwHessBetaP}$ (Equation `\label{45}`). -/
theorem hasDerivAt_bfwScoreBeta_p (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    HasDerivAt (fun r ↦ bfwScoreBeta α β r q x) (bfwHessBetaP α β p q x) p := by
  rw [funext fun r ↦ bfwScoreBeta_def α β r q x, bfwHessBetaP_def]
  refine ((hasDerivAt_const p _).fun_sub
    (((hasDerivAt_id p).sub_const (1 : ℝ)).mul_const _)).congr_deriv ?_
  ring

/-- Mixed second partial derivative $\partial(\text{bfwScoreBeta})/\partial q =
\text{bfwHessBetaQ}$ (Equation `\label{46}`). -/
theorem hasDerivAt_bfwScoreBeta_q (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    HasDerivAt (fun s ↦ bfwScoreBeta α β p s x) (bfwHessBetaQ α β p q x) q := by
  rw [funext fun s ↦ bfwScoreBeta_def α β p s x, bfwHessBetaQ_def]
  have heq : ∀ i : Fin n, (1 / x i) * Real.exp (fwExponent α β (x i)) =
      Real.exp (fwExponent α β (x i)) / x i := fun i ↦ by ring
  simp_rw [heq]
  refine (((hasDerivAt_const q _).fun_add ((hasDerivAt_id q).mul_const _)).fun_sub
    (hasDerivAt_const q _)).congr_deriv ?_
  ring

/-- Mixed second partial derivative $\partial(\text{bfwScoreP})/\partial\alpha =
\text{bfwHessAlphaP}$. -/
theorem hasDerivAt_bfwScoreP_alpha (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    HasDerivAt (fun a ↦ bfwScoreP a β p q x) (bfwHessAlphaP α β p q x) α := by
  have h1 : HasDerivAt
      (fun a ↦ ∑ i : Fin n, Real.log (1 - Real.exp (-Real.exp (fwExponent a β (x i)))))
      (bfwHessAlphaP α β p q x) α := by
    rw [bfwHessAlphaP_def]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    refine ((hasDerivAt_log_one_sub_exp_neg_exp (fwExponent α β (x i))).comp α
      (hasDerivAt_fwExponent_alpha α β (x i))).congr_deriv ?_
    ring
  rw [funext fun a ↦ bfwScoreP_def a β p q x]
  refine ((hasDerivAt_const α ((n : ℝ) * Real.digamma (p + q) - (n : ℝ) * Real.digamma p)).fun_add
    h1).congr_deriv ?_
  ring

/-- Mixed second partial derivative $\partial(\text{bfwScoreP})/\partial\beta =
\text{bfwHessBetaP}$. -/
theorem hasDerivAt_bfwScoreP_beta (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    HasDerivAt (fun b ↦ bfwScoreP α b p q x) (bfwHessBetaP α β p q x) β := by
  have h1 : HasDerivAt
      (fun b ↦ ∑ i : Fin n, Real.log (1 - Real.exp (-Real.exp (fwExponent α b (x i)))))
      (bfwHessBetaP α β p q x) β := by
    rw [bfwHessBetaP_def, ← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    refine ((hasDerivAt_log_one_sub_exp_neg_exp (fwExponent α β (x i))).comp β
      (hasDerivAt_fwExponent_beta α β (x i))).congr_deriv ?_
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [funext fun b ↦ bfwScoreP_def α b p q x]
  refine ((hasDerivAt_const β ((n : ℝ) * Real.digamma (p + q) - (n : ℝ) * Real.digamma p)).fun_add
    h1).congr_deriv ?_
  ring

/-- Second partial derivative $\partial(\text{bfwScoreP})/\partial p = \text{bfwHessPP}$
(Equation `\label{47}`). -/
theorem hasDerivAt_bfwScoreP_p (α β : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {n : ℕ} (x : Fin n → ℝ) :
    HasDerivAt (fun r ↦ bfwScoreP α β r q x) (bfwHessPP α β p q x) p := by
  have hd_pq : HasDerivAt (fun r ↦ Real.digamma (r + q)) (Real.polygamma 1 (p + q)) p :=
    hasDerivAt_shift_right q (hasDerivAt_digamma_of_pos (add_pos hp hq))
  have hd_p : HasDerivAt Real.digamma (Real.polygamma 1 p) p := hasDerivAt_digamma_of_pos hp
  rw [funext fun r ↦ bfwScoreP_def α β r q x, bfwHessPP_def]
  refine (((hd_pq.const_mul (n : ℝ)).fun_sub (hd_p.const_mul (n : ℝ))).fun_add
    (hasDerivAt_const p _)).congr_deriv ?_
  ring

/-- Mixed second partial derivative $\partial(\text{bfwScoreP})/\partial q = \text{bfwHessPQ}$
(Equation `\label{48}`). -/
theorem hasDerivAt_bfwScoreP_q (α β : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {n : ℕ} (x : Fin n → ℝ) :
    HasDerivAt (fun s ↦ bfwScoreP α β p s x) (bfwHessPQ α β p q x) q := by
  have hd_pq : HasDerivAt (fun s ↦ Real.digamma (p + s)) (Real.polygamma 1 (p + q)) q :=
    hasDerivAt_shift_left p (hasDerivAt_digamma_of_pos (add_pos hp hq))
  rw [funext fun s ↦ bfwScoreP_def α β p s x, bfwHessPQ_def]
  refine (((hd_pq.const_mul (n : ℝ)).fun_sub (hasDerivAt_const q _)).fun_add
    (hasDerivAt_const q _)).congr_deriv ?_
  ring

/-- Mixed second partial derivative $\partial(\text{bfwScoreQ})/\partial\alpha =
\text{bfwHessAlphaQ}$. -/
theorem hasDerivAt_bfwScoreQ_alpha (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    HasDerivAt (fun a ↦ bfwScoreQ a β p q x) (bfwHessAlphaQ α β p q x) α := by
  have h1 : HasDerivAt (fun a ↦ ∑ i : Fin n, Real.exp (fwExponent a β (x i)))
      (∑ i : Fin n, x i * Real.exp (fwExponent α β (x i))) α := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact ((hasDerivAt_fwExponent_alpha α β (x i)).exp).congr_deriv (mul_comm _ _)
  rw [funext fun a ↦ bfwScoreQ_def a β p q x, bfwHessAlphaQ_def]
  refine ((hasDerivAt_const α _).fun_sub h1).congr_deriv ?_
  ring

/-- Mixed second partial derivative $\partial(\text{bfwScoreQ})/\partial\beta =
\text{bfwHessBetaQ}$. -/
theorem hasDerivAt_bfwScoreQ_beta (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    HasDerivAt (fun b ↦ bfwScoreQ α b p q x) (bfwHessBetaQ α β p q x) β := by
  have h1 : HasDerivAt (fun b ↦ ∑ i : Fin n, Real.exp (fwExponent α b (x i)))
      (-bfwHessBetaQ α β p q x) β := by
    rw [bfwHessBetaQ_def, ← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact ((hasDerivAt_fwExponent_beta α β (x i)).exp).congr_deriv (by ring)
  rw [funext fun b ↦ bfwScoreQ_def α b p q x]
  refine ((hasDerivAt_const β _).fun_sub h1).congr_deriv ?_
  ring

/-- Mixed second partial derivative $\partial(\text{bfwScoreQ})/\partial p = \text{bfwHessPQ}$. -/
theorem hasDerivAt_bfwScoreQ_p (α β : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {n : ℕ} (x : Fin n → ℝ) :
    HasDerivAt (fun r ↦ bfwScoreQ α β r q x) (bfwHessPQ α β p q x) p := by
  have hd_pq : HasDerivAt (fun r ↦ Real.digamma (r + q)) (Real.polygamma 1 (p + q)) p :=
    hasDerivAt_shift_right q (hasDerivAt_digamma_of_pos (add_pos hp hq))
  rw [funext fun r ↦ bfwScoreQ_def α β r q x, bfwHessPQ_def]
  refine (((hd_pq.const_mul (n : ℝ)).fun_sub (hasDerivAt_const p _)).fun_sub
    (hasDerivAt_const p _)).congr_deriv ?_
  ring

/-- Second partial derivative $\partial(\text{bfwScoreQ})/\partial q = \text{bfwHessQQ}$
(Equation `\label{49}`). -/
theorem hasDerivAt_bfwScoreQ_q (α β : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {n : ℕ} (x : Fin n → ℝ) :
    HasDerivAt (fun s ↦ bfwScoreQ α β p s x) (bfwHessQQ α β p q x) q := by
  have hd_pq : HasDerivAt (fun s ↦ Real.digamma (p + s)) (Real.polygamma 1 (p + q)) q :=
    hasDerivAt_shift_left p (hasDerivAt_digamma_of_pos (add_pos hp hq))
  have hd_q : HasDerivAt Real.digamma (Real.polygamma 1 q) q := hasDerivAt_digamma_of_pos hq
  rw [funext fun s ↦ bfwScoreQ_def α β p s x, bfwHessQQ_def]
  refine (((hd_pq.const_mul (n : ℝ)).fun_sub (hd_q.const_mul (n : ℝ))).fun_sub
    (hasDerivAt_const q _)).congr_deriv ?_
  ring

/-! ### Missing $1 / x_i$ Factors in Equations `\label{41}` and `\label{44}` -/

/-- Formula for $\partial^2\mathcal{L}/\partial\alpha\partial\beta$ as printed in Equation
`\label{41}` of `arXiv:1703.05757v1` (omitting division by $x_i$ in the $H_i$ sum). -/
def bfwPaperHessAlphaBeta (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  -∑ i : Fin n, (x i) ^ 2 / (β + α * (x i) ^ 2) ^ 2 +
    q * ∑ i : Fin n, Real.exp (fwExponent α β (x i)) -
    (p - 1) * ∑ i : Fin n, bfwHessianAux α β (x i)

/-- Definitional expansion of `bfwPaperHessAlphaBeta`. -/
theorem bfwPaperHessAlphaBeta_def (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    bfwPaperHessAlphaBeta α β p q x =
      -∑ i : Fin n, (x i) ^ 2 / (β + α * (x i) ^ 2) ^ 2 +
        q * ∑ i : Fin n, Real.exp (fwExponent α β (x i)) -
        (p - 1) * ∑ i : Fin n, bfwHessianAux α β (x i) := by rfl

/-- Formula for $\partial^2\mathcal{L}/\partial\beta^2$ as printed in Equation `\label{44}` of
`arXiv:1703.05757v1` (dividing $H_i$ by $x_i^2$ rather than $x_i^3$). -/
def bfwPaperHessBetaBeta (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  -∑ i : Fin n, 1 / (β + α * (x i) ^ 2) ^ 2 -
    q * ∑ i : Fin n, Real.exp (fwExponent α β (x i)) / (x i) ^ 2 +
    (p - 1) * ∑ i : Fin n, bfwHessianAux α β (x i) / (x i) ^ 2

/-- Definitional expansion of `bfwPaperHessBetaBeta`. -/
theorem bfwPaperHessBetaBeta_def (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    bfwPaperHessBetaBeta α β p q x =
      -∑ i : Fin n, 1 / (β + α * (x i) ^ 2) ^ 2 -
        q * ∑ i : Fin n, Real.exp (fwExponent α β (x i)) / (x i) ^ 2 +
        (p - 1) * ∑ i : Fin n, bfwHessianAux α β (x i) / (x i) ^ 2 := by rfl

/-- Exact discrepancy between `bfwHessAlphaBeta` and the printed formula `bfwPaperHessAlphaBeta`
in Equation `\label{41}`. -/
theorem bfwHessAlphaBeta_sub_bfwPaperHessAlphaBeta (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    bfwHessAlphaBeta α β p q x - bfwPaperHessAlphaBeta α β p q x =
      (p - 1) * ∑ i : Fin n, bfwHessianAux α β (x i) * (1 - 1 / x i) := by
  have hsum : ∑ i : Fin n, bfwHessianAux α β (x i) - ∑ i : Fin n, bfwHessianAux α β (x i) / x i =
      ∑ i : Fin n, bfwHessianAux α β (x i) * (1 - 1 / x i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [bfwHessAlphaBeta_def, bfwPaperHessAlphaBeta_def, ← hsum]
  ring

/-- Whenever $p \neq 1$, the sample is nonempty, and all observations satisfy $x_i > 1$, the true
mixed partial derivative `bfwHessAlphaBeta` differs from Equation `\label{41}`. -/
theorem bfwHessAlphaBeta_ne_bfwPaperHessAlphaBeta {α β p q : ℝ} (hp : p ≠ 1)
    {n : ℕ} [Nonempty (Fin n)] {x : Fin n → ℝ} (hx : ∀ i, 1 < x i) :
    bfwHessAlphaBeta α β p q x ≠ bfwPaperHessAlphaBeta α β p q x := by
  rw [← sub_ne_zero, bfwHessAlphaBeta_sub_bfwPaperHessAlphaBeta]
  refine mul_ne_zero (sub_ne_zero.mpr hp) (ne_of_lt ?_)
  refine Finset.sum_neg (fun i _ ↦ ?_) Finset.univ_nonempty
  have hxi1 : 1 < x i := hx i
  have hxi0 : 0 < x i := zero_lt_one.trans hxi1
  have h1 : 0 < 1 - 1 / x i := sub_pos.mpr ((div_lt_one hxi0).mpr hxi1)
  exact mul_neg_of_neg_of_pos (bfwHessianAux_neg α β hxi0) h1

/-- Concrete counterexample to Equation `\label{41}` at $n = 1$, $x = (2)$,
$(\alpha, \beta, p, q) = (1, 1, 2, 1)$. -/
theorem bfwHessAlphaBeta_ne_bfwPaperHessAlphaBeta_witness :
    bfwHessAlphaBeta 1 1 2 1 ![2] ≠ bfwPaperHessAlphaBeta 1 1 2 1 ![2] := by
  refine bfwHessAlphaBeta_ne_bfwPaperHessAlphaBeta (by norm_num) fun i ↦ ?_
  fin_cases i
  norm_num

/-- Exact discrepancy between `bfwHessBetaBeta` and the printed formula `bfwPaperHessBetaBeta`
in Equation `\label{44}`. -/
theorem bfwHessBetaBeta_sub_bfwPaperHessBetaBeta (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    bfwHessBetaBeta α β p q x - bfwPaperHessBetaBeta α β p q x =
      (p - 1) * ∑ i : Fin n, bfwHessianAux α β (x i) * (1 - x i) / (x i) ^ 3 := by
  have hsum : ∑ i : Fin n, bfwHessianAux α β (x i) / (x i) ^ 3 -
      ∑ i : Fin n, bfwHessianAux α β (x i) / (x i) ^ 2 =
      ∑ i : Fin n, bfwHessianAux α β (x i) * (1 - x i) / (x i) ^ 3 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hxi : x i = 0
    · simp [hxi]
    · field_simp [hxi]
  rw [bfwHessBetaBeta_def, bfwPaperHessBetaBeta_def, ← hsum]
  ring

/-- Whenever $p \neq 1$, the sample is nonempty, and all observations satisfy $x_i > 1$, the true
second partial derivative `bfwHessBetaBeta` differs from Equation `\label{44}`. -/
theorem bfwHessBetaBeta_ne_bfwPaperHessBetaBeta {α β p q : ℝ} (hp : p ≠ 1)
    {n : ℕ} [Nonempty (Fin n)] {x : Fin n → ℝ} (hx : ∀ i, 1 < x i) :
    bfwHessBetaBeta α β p q x ≠ bfwPaperHessBetaBeta α β p q x := by
  rw [← sub_ne_zero, bfwHessBetaBeta_sub_bfwPaperHessBetaBeta]
  refine mul_ne_zero (sub_ne_zero.mpr hp) (ne_of_gt ?_)
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  have hxi1 : 1 < x i := hx i
  have hxi0 : 0 < x i := zero_lt_one.trans hxi1
  have h1 : 1 - x i < 0 := sub_neg.mpr hxi1
  exact div_pos (mul_pos_of_neg_of_neg (bfwHessianAux_neg α β hxi0) h1) (pow_pos hxi0 3)

/-- Concrete counterexample to Equation `\label{44}` at $n = 1$, $x = (2)$,
$(\alpha, \beta, p, q) = (1, 1, 2, 1)$. -/
theorem bfwHessBetaBeta_ne_bfwPaperHessBetaBeta_witness :
    bfwHessBetaBeta 1 1 2 1 ![2] ≠ bfwPaperHessBetaBeta 1 1 2 1 ![2] := by
  refine bfwHessBetaBeta_ne_bfwPaperHessBetaBeta (by norm_num) fun i ↦ ?_
  fin_cases i
  norm_num

/-! ### Section 6.2: Observed Information Matrix, Asymptotic Covariance, and Wald Bounds -/

/-- The $4 \times 4$ observed information matrix $I(\alpha, \beta, p, q; x) = -\nabla^2 \mathcal{L}$
(inverse of the asymptotic variance-covariance matrix in Equation `\label{39}`). -/
def bfwObservedInfoMatrix (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-bfwHessAlphaAlpha α β p q x, -bfwHessAlphaBeta α β p q x,
       -bfwHessAlphaP α β p q x, -bfwHessAlphaQ α β p q x;
     -bfwHessAlphaBeta α β p q x, -bfwHessBetaBeta α β p q x,
       -bfwHessBetaP α β p q x, -bfwHessBetaQ α β p q x;
     -bfwHessAlphaP α β p q x, -bfwHessBetaP α β p q x,
       -bfwHessPP α β p q x, -bfwHessPQ α β p q x;
     -bfwHessAlphaQ α β p q x, -bfwHessBetaQ α β p q x,
       -bfwHessPQ α β p q x, -bfwHessQQ α β p q x]

/-- Definitional expansion of `bfwObservedInfoMatrix`. -/
theorem bfwObservedInfoMatrix_def (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    bfwObservedInfoMatrix α β p q x =
      !![-bfwHessAlphaAlpha α β p q x, -bfwHessAlphaBeta α β p q x,
           -bfwHessAlphaP α β p q x, -bfwHessAlphaQ α β p q x;
         -bfwHessAlphaBeta α β p q x, -bfwHessBetaBeta α β p q x,
           -bfwHessBetaP α β p q x, -bfwHessBetaQ α β p q x;
         -bfwHessAlphaP α β p q x, -bfwHessBetaP α β p q x,
           -bfwHessPP α β p q x, -bfwHessPQ α β p q x;
         -bfwHessAlphaQ α β p q x, -bfwHessBetaQ α β p q x,
           -bfwHessPQ α β p q x, -bfwHessQQ α β p q x] := by rfl

/-- Symmetry of the observed information matrix `bfwObservedInfoMatrix`. -/
theorem bfwObservedInfoMatrix_isSymm (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    (bfwObservedInfoMatrix α β p q x).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Asymptotic variance-covariance matrix $\mathbf{I}^{-1}$ of the maximum likelihood estimator
(Equation `\label{39}`). -/
def bfwAsymptoticCovMatrix (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (bfwObservedInfoMatrix α β p q x)⁻¹

/-- Definitional expansion of `bfwAsymptoticCovMatrix`. -/
theorem bfwAsymptoticCovMatrix_def (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    bfwAsymptoticCovMatrix α β p q x = (bfwObservedInfoMatrix α β p q x)⁻¹ := by rfl

/-- Symmetry of the asymptotic covariance matrix `bfwAsymptoticCovMatrix`. -/
theorem bfwAsymptoticCovMatrix_isSymm (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    (bfwAsymptoticCovMatrix α β p q x).IsSymm := by
  rw [bfwAsymptoticCovMatrix_def, Matrix.IsSymm, Matrix.transpose_nonsing_inv,
    (bfwObservedInfoMatrix_isSymm α β p q x).eq]

/-- Right-inverse identity $I \cdot I^{-1} = 1$ whenever $\det(I)$ is a unit. -/
theorem bfwObservedInfoMatrix_mul_asymptoticCovMatrix {α β p q : ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hdet : IsUnit (bfwObservedInfoMatrix α β p q x).det) :
    bfwObservedInfoMatrix α β p q x * bfwAsymptoticCovMatrix α β p q x = 1 :=
  Matrix.mul_nonsing_inv _ hdet

/-- Left-inverse identity $I^{-1} \cdot I = 1$ whenever $\det(I)$ is a unit. -/
theorem asymptoticCovMatrix_mul_bfwObservedInfoMatrix {α β p q : ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hdet : IsUnit (bfwObservedInfoMatrix α β p q x).det) :
    bfwAsymptoticCovMatrix α β p q x * bfwObservedInfoMatrix α β p q x = 1 :=
  Matrix.nonsing_inv_mul _ hdet

/-- Asymptotic variance $\mathrm{var}(\hat{\theta}_k) = (I^{-1})_{k,k}$ of the $k$-th MLE
parameter ($k \in \{0, 1, 2, 3\}$ indexing $\hat{\alpha}, \hat{\beta}, \hat{p}, \hat{q}$). -/
def bfwAsymptoticVar (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) (k : Fin 4) : ℝ :=
  bfwAsymptoticCovMatrix α β p q x k k

/-- Definitional expansion of `bfwAsymptoticVar`. -/
theorem bfwAsymptoticVar_def (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) (k : Fin 4) :
    bfwAsymptoticVar α β p q x k = bfwAsymptoticCovMatrix α β p q x k k := by rfl

/-- Lower $(1 - \lambda)100\%$ Wald asymptotic confidence bound
$\hat{\theta}_k - Z_{\lambda/2}\sqrt{\mathrm{var}(\hat{\theta}_k)}$ (Equation after `\label{49}`,
line 598). -/
def bfwWaldLower (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) (zCrit : ℝ) (k : Fin 4) : ℝ :=
  ![α, β, p, q] k - zCrit * Real.sqrt (bfwAsymptoticVar α β p q x k)

/-- Definitional expansion of `bfwWaldLower`. -/
theorem bfwWaldLower_def (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) (zCrit : ℝ) (k : Fin 4) :
    bfwWaldLower α β p q x zCrit k =
      ![α, β, p, q] k - zCrit * Real.sqrt (bfwAsymptoticVar α β p q x k) := by rfl

/-- Upper $(1 - \lambda)100\%$ Wald asymptotic confidence bound
$\hat{\theta}_k + Z_{\lambda/2}\sqrt{\mathrm{var}(\hat{\theta}_k)}$ (Equation after `\label{49}`,
line 598). -/
def bfwWaldUpper (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) (zCrit : ℝ) (k : Fin 4) : ℝ :=
  ![α, β, p, q] k + zCrit * Real.sqrt (bfwAsymptoticVar α β p q x k)

/-- Definitional expansion of `bfwWaldUpper`. -/
theorem bfwWaldUpper_def (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) (zCrit : ℝ) (k : Fin 4) :
    bfwWaldUpper α β p q x zCrit k =
      ![α, β, p, q] k + zCrit * Real.sqrt (bfwAsymptoticVar α β p q x k) := by rfl

@[simp] theorem bfwWaldLower_zero (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) (zCrit : ℝ) :
    bfwWaldLower α β p q x zCrit 0 = α - zCrit * Real.sqrt (bfwAsymptoticVar α β p q x 0) := by
  rfl

@[simp] theorem bfwWaldLower_one (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) (zCrit : ℝ) :
    bfwWaldLower α β p q x zCrit 1 = β - zCrit * Real.sqrt (bfwAsymptoticVar α β p q x 1) := by
  rfl

@[simp] theorem bfwWaldLower_two (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) (zCrit : ℝ) :
    bfwWaldLower α β p q x zCrit 2 = p - zCrit * Real.sqrt (bfwAsymptoticVar α β p q x 2) := by
  rfl

@[simp] theorem bfwWaldLower_three (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) (zCrit : ℝ) :
    bfwWaldLower α β p q x zCrit 3 = q - zCrit * Real.sqrt (bfwAsymptoticVar α β p q x 3) := by
  rfl

@[simp] theorem bfwWaldUpper_zero (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) (zCrit : ℝ) :
    bfwWaldUpper α β p q x zCrit 0 = α + zCrit * Real.sqrt (bfwAsymptoticVar α β p q x 0) := by
  rfl

@[simp] theorem bfwWaldUpper_one (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) (zCrit : ℝ) :
    bfwWaldUpper α β p q x zCrit 1 = β + zCrit * Real.sqrt (bfwAsymptoticVar α β p q x 1) := by
  rfl

@[simp] theorem bfwWaldUpper_two (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) (zCrit : ℝ) :
    bfwWaldUpper α β p q x zCrit 2 = p + zCrit * Real.sqrt (bfwAsymptoticVar α β p q x 2) := by
  rfl

@[simp] theorem bfwWaldUpper_three (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) (zCrit : ℝ) :
    bfwWaldUpper α β p q x zCrit 3 = q + zCrit * Real.sqrt (bfwAsymptoticVar α β p q x 3) := by
  rfl

/-- Width of the Wald asymptotic confidence interval equals
$2 Z_{\lambda/2} \sqrt{\mathrm{var}(\hat{\theta}_k)}$. -/
theorem bfwWaldUpper_sub_bfwWaldLower (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) (zCrit : ℝ)
    (k : Fin 4) :
    bfwWaldUpper α β p q x zCrit k - bfwWaldLower α β p q x zCrit k =
      2 * zCrit * Real.sqrt (bfwAsymptoticVar α β p q x k) := by
  rw [bfwWaldUpper_def, bfwWaldLower_def]
  ring

/-- Ordering of the Wald asymptotic confidence bounds when $0 \le Z_{\lambda/2}$. -/
theorem bfwWaldLower_le_bfwWaldUpper (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) {zCrit : ℝ}
    (hz : 0 ≤ zCrit) (k : Fin 4) :
    bfwWaldLower α β p q x zCrit k ≤ bfwWaldUpper α β p q x zCrit k := by
  rw [bfwWaldLower_def, bfwWaldUpper_def]
  have hnn : 0 ≤ zCrit * Real.sqrt (bfwAsymptoticVar α β p q x k) :=
    mul_nonneg hz (Real.sqrt_nonneg _)
  linarith

/-- Midpoint of the Wald asymptotic confidence interval equals the point estimate
$\hat{\theta}_k$. -/
theorem bfwWaldMidpoint (α β p q : ℝ) {n : ℕ} (x : Fin n → ℝ) (zCrit : ℝ) (k : Fin 4) :
    (bfwWaldLower α β p q x zCrit k + bfwWaldUpper α β p q x zCrit k) / 2 = ![α, β, p, q] k := by
  rw [bfwWaldLower_def, bfwWaldUpper_def]
  ring

end Papers.arxiv_1703_05757
