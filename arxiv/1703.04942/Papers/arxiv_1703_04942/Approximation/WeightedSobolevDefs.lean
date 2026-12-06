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

public import Papers.arxiv_1703_04942.GeneralizedLaguerre.HilbertBasis

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Weighted Sobolev Spaces, Gamma-Ratio Estimates, and Approximation Predicates

Formalizes the Gamma-ratio bounds, weighted Sobolev spaces $A_{\nu,\lambda}^m(\mathbb{R}^+)$
and $B_{\nu,\lambda}^r(\mathbb{R}^+)$, GLF projections, regularity predicates, and half-line
integration-by-parts helpers for Section 3.2 (`L1321–L1513`) of Chen–Shen–Wang
(`arXiv:1703.04942v1`).

## Main declarations

* `stirling_robbins_formula`, `dCoeff`, `norm_ratio_neg_eq`, `norm_ratio_neg_le`,
  `deriv_ratio_neg_eq`, `deriv_ratio_neg_le`, `right_ratio_pos_eq`, `right_ratio_pos_le`.
* `weightedL2Norm`, `memLp_finset_sum_fun`, `coeFn_sum_smul_genLaguerreFunLp`,
  `glfCoeff_sum_smul_genLaguerreFunLp`, `glfCoeff_toLp_sum`, `genLaguerreFun_ne_zero`.
* `MemANuLam`, `seminormANuLam`, `normANuLam`, `seminormANuLam_le_normANuLam`,
  `MemBNuLam`, `seminormBNuLam`, `normBNuLam`, `seminormBNuLam_le_normBNuLam`,
  `glfProjNegFun`, `glfProjPosFun`.
* `temperedPrimitiveLeft`, `LocallyTemperedSmoothLeft`, `LocallyTemperedSmoothRight`.

## Source correspondence (`final_submitted.tex`, `arXiv:1703.04942v1`)

* Section 3.2.1 (`L1322–L1460`):
  - `\label{Soblev Sp1}` (`L1343–L1350`): `MemANuLam`, `seminormANuLam`, `normANuLam`.
  - `\label{stirlingfor}` (`L1439–L1443`): `stirling_robbins_formula`.
* Section 3.2.2 (`L1461–L1513`):
  - `\label{Soblev Sp2}` (`L1463–L1469`): `MemBNuLam`, `seminormBNuLam`, `normBNuLam`.

## Formalization notes

* In Eq. `(3.27)` (`L1468`), the semi-norm definition prints $|u|_{B_\nu^r} :=
  \|{}_x\mathrm{D}_\infty^{\nu + r, \lambda} u\|_{\omega^{\nu + r}}$ with derivative order
  $\nu + r$ instead of $r$ (the order $r$ used in Eq. `(3.26)` and Theorem 3.4, Eq. `(3.29)`,
  `L1481`). We use the consistent order $r$ in `seminormBNuLam`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped ContDiff ENNReal InnerProductSpace Nat Real Topology

namespace Papers.arxiv_1703_04942

section StirlingAndGammaRatios

/-- **Robbins–Stirling formula** for Euler's Gamma function on $(0, \infty)$: for every $x > 0$,
there exists $\theta \in (0, 1)$ such that
$\Gamma(x + 1) = \sqrt{2\pi}\, x^{x + 1/2} \exp(-x + \theta / (12 x))$. -/
theorem stirling_robbins_formula {x : ℝ} (hx : 0 < x) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ Real.Gamma (x + 1) =
      Real.sqrt (2 * Real.pi) * x ^ (x + 1 / 2) * Real.exp (-x + θ / (12 * x)) := by
  refine ⟨12 * x * Real.binetMu x, mul_pos (by positivity) (Real.binetMu_pos hx), ?_, ?_⟩
  · calc 12 * x * Real.binetMu x < 12 * x * (1 / (12 * x)) :=
          mul_lt_mul_of_pos_left (Real.binetMu_lt_inv_twelve_mul hx) (by positivity)
      _ = 1 := by field_simp [hx.ne']
  · have hlog : Real.log (Real.Gamma (x + 1)) = Real.log (Real.sqrt (2 * Real.pi)) +
        Real.log x * (x + 1 / 2) + (-x + (12 * x * Real.binetMu x) / (12 * x)) := by
      rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne',
        Real.log_Gamma_eq_binetMu hx, Real.log_sqrt (by positivity),
        show 12 * x * Real.binetMu x / (12 * x) = Real.binetMu x by field_simp [hx.ne']]; ring
    rw [← Real.exp_log (Real.Gamma_pos_of_pos (by linarith)), hlog, Real.exp_add, Real.exp_add,
      Real.exp_log (Real.sqrt_pos.mpr (by positivity)), ← Real.rpow_def_of_pos hx]

/-- Derivative normalization factor $d_{n, k}^{\nu, \lambda} := (2\lambda)^k h_n^{\nu, \nu}$
appearing in the left-sided GLF Sobolev error estimates. -/
def dCoeff (ν lam : ℝ) (n k : ℕ) : ℝ := (2 * lam) ^ k * hnab ν ν n

/-- Unapplied definitional expansion of `dCoeff`. -/
theorem dCoeff_def (ν lam : ℝ) (n : ℕ) :
    dCoeff ν lam n = fun k ↦ (2 * lam) ^ k * hnab ν ν n := by rfl

/-- Pointwise definitional expansion of `dCoeff`. -/
@[simp]
theorem dCoeff_apply (ν lam : ℝ) (n k : ℕ) :
    dCoeff ν lam n k = (2 * lam) ^ k * hnab ν ν n := by rfl

/-- Strict positivity of `dCoeff ν lam n k` for $\nu > -1$ and $\lambda > 0$. -/
theorem dCoeff_pos {ν lam : ℝ} (hν : -1 < ν) (hlam : 0 < lam) (n k : ℕ) :
    0 < dCoeff ν lam n k := by
  rw [dCoeff_apply, hnab_self]
  exact mul_pos (pow_pos (by positivity) k) (div_pos
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    (Nat.cast_pos.mpr (Nat.factorial_pos n)))

private lemma gamma_nat_sub_add_one {n m : ℕ} (hmn : m ≤ n) :
    Real.Gamma ((n : ℝ) + 1 - (m : ℝ)) = ((n - m)! : ℝ) := by
  rw [show (n : ℝ) + 1 - (m : ℝ) = ((n - m : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hmn]; ring,
    Real.Gamma_nat_eq_factorial]

/-- Exact closed-form Gamma-ratio identity for the $L^2_{\omega^{-\nu}}$ tail coefficient ratio:
for $\nu > -1$, $\lambda > 0$, and $m \le n$,
$\frac{\gamma_n^{\nu, \lambda}}{(d_{n,m}^{\nu,\lambda})^2 \gamma_{n-m}^{m,\lambda}} =
\frac{\Gamma(n + 1 - m)}{(2\lambda)^{\nu + m} \Gamma(n + 1 + \nu)}$. -/
theorem norm_ratio_neg_eq {ν lam : ℝ} (hν : -1 < ν) (hlam : 0 < lam) {n m : ℕ} (hmn : m ≤ n) :
    laguerreNormConst ν lam n / ((dCoeff ν lam n m) ^ 2 * laguerreNormConst m lam (n - m)) =
      Real.Gamma ((n : ℝ) + 1 - (m : ℝ)) /
        ((2 * lam) ^ (ν + (m : ℝ)) * Real.Gamma ((n : ℝ) + 1 + ν)) := by
  have h2lam : 0 < 2 * lam := by positivity
  have hGν : Real.Gamma ((n : ℝ) + ν + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hG_n : Real.Gamma (((n - m : ℕ) : ℝ) + (m : ℝ) + 1) = (n ! : ℝ) := by
    rw [Nat.cast_sub hmn, sub_add_cancel, Real.Gamma_nat_eq_factorial]
  rw [laguerreNormConst_def, laguerreNormConst_def, dCoeff_apply, hnab_self,
    gamma_nat_sub_add_one hmn, hG_n, show (n : ℝ) + 1 + ν = (n : ℝ) + ν + 1 by ring,
    Real.rpow_add h2lam, Real.rpow_add h2lam, Real.rpow_add h2lam, Real.rpow_one,
    ← Real.rpow_natCast (2 * lam) m]
  field_simp [hGν, (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne',
    (Nat.cast_pos.mpr (Nat.factorial_pos (n - m))).ne', h2lam.ne',
    (Real.rpow_pos_of_pos h2lam ν).ne', (Real.rpow_pos_of_pos h2lam (m : ℝ)).ne']

private lemma gamma_ratio_antitone_nat {a b : ℝ} {n₀ : ℕ} (ha : 0 < (n₀ : ℝ) + a) (hab : a ≤ b) :
    ∀ {n : ℕ}, n₀ ≤ n → Real.Gamma ((n : ℝ) + a) / Real.Gamma ((n : ℝ) + b) ≤
      Real.Gamma ((n₀ : ℝ) + a) / Real.Gamma ((n₀ : ℝ) + b) := by
  intro n hn
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hn; exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hn with rfl | hk
    · exact le_rfl
    · have hk' : n₀ ≤ k := Nat.lt_succ_iff.mp hk
      have hnk : (n₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'
      have hka : 0 < (k : ℝ) + a := by linarith
      have hkb : 0 < (k : ℝ) + b := by linarith
      have hstep : Real.Gamma ((k : ℝ) + a + 1) / Real.Gamma ((k : ℝ) + b + 1) ≤
          Real.Gamma ((k : ℝ) + a) / Real.Gamma ((k : ℝ) + b) := by
        rw [Real.Gamma_add_one hka.ne', Real.Gamma_add_one hkb.ne', mul_div_mul_comm]
        exact mul_le_of_le_one_left (div_nonneg (Real.Gamma_pos_of_pos hka).le
          (Real.Gamma_pos_of_pos hkb).le) ((div_le_one hkb).mpr (by linarith))
      rw [Nat.cast_succ, show (k : ℝ) + 1 + a = (k : ℝ) + a + 1 by ring,
        show (k : ℝ) + 1 + b = (k : ℝ) + b + 1 by ring]
      exact hstep.trans (ih hk')

/-- Exact monotonicity upper bound for the $L^2_{\omega^{-\nu}}$ tail coefficient ratio:
for $\nu > 0$, $\lambda > 0$, $m \le N + 1$, and $n \ge N + 1$,
$\frac{\gamma_n^{\nu, \lambda}}{(d_{n,m}^{\nu,\lambda})^2 \gamma_{n-m}^{m,\lambda}} \le
\frac{\Gamma(N + 2 - m)}{(2\lambda)^{\nu + m} \Gamma(N + 2 + \nu)}$. -/
theorem norm_ratio_neg_le {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) {m N n : ℕ}
    (hmN : m ≤ N + 1) (hn : N + 1 ≤ n) :
    laguerreNormConst ν lam n / ((dCoeff ν lam n m) ^ 2 * laguerreNormConst m lam (n - m)) ≤
      Real.Gamma ((N + 2 : ℝ) - (m : ℝ)) /
        ((2 * lam) ^ (ν + (m : ℝ)) * Real.Gamma ((N + 2 : ℝ) + ν)) := by
  have hden : 0 < (2 * lam) ^ (ν + (m : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
  rw [norm_ratio_neg_eq (by linarith) hlam (hmN.trans hn), mul_comm ((2 * lam) ^ (ν + (m : ℝ))),
    ← div_div, mul_comm ((2 * lam) ^ (ν + (m : ℝ))), ← div_div]
  have hm' : (m : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hmN
  have hmono := gamma_ratio_antitone_nat (n₀ := N + 1) (a := 1 - m) (b := 1 + ν)
    (by push_cast; linarith) (by linarith) hn
  rw [show (n : ℝ) + (1 - (m : ℝ)) = (n : ℝ) + 1 - (m : ℝ) by ring,
    show (n : ℝ) + (1 + ν) = (n : ℝ) + 1 + ν by ring,
    show ((N + 1 : ℕ) : ℝ) + (1 - (m : ℝ)) = (N + 2 : ℝ) - (m : ℝ) by push_cast; ring,
    show ((N + 1 : ℕ) : ℝ) + (1 + ν) = (N + 2 : ℝ) + ν by push_cast; ring] at hmono
  exact div_le_div_of_nonneg_right hmono hden.le

/-- Exact closed-form Gamma-ratio identity for the $L^2_{\omega^k}$ derivative tail ratio:
for $\nu > -1$, $\lambda > 0$, and $k \le m \le n$,
$\big(\frac{d_{n,k}^{\nu,\lambda}}{d_{n,m}^{\nu,\lambda}}\big)^2
\frac{\gamma_{n-k}^{k,\lambda}}{\gamma_{n-m}^{m,\lambda}} =
(2\lambda)^{k - m} \frac{\Gamma(n + 1 - m)}{\Gamma(n + 1 - k)}$. -/
theorem deriv_ratio_neg_eq {ν lam : ℝ} (hν : -1 < ν) (hlam : 0 < lam) {k m n : ℕ}
    (hkm : k ≤ m) (hmn : m ≤ n) :
    (dCoeff ν lam n k / dCoeff ν lam n m) ^ 2 *
        (laguerreNormConst k lam (n - k) / laguerreNormConst m lam (n - m)) =
      (2 * lam) ^ ((k : ℝ) - (m : ℝ)) *
        Real.Gamma ((n : ℝ) + 1 - (m : ℝ)) / Real.Gamma ((n : ℝ) + 1 - (k : ℝ)) := by
  have h2lam : 0 < 2 * lam := by positivity
  have hhnab : hnab ν ν n ≠ 0 := by
    rw [hnab_self]
    exact (div_pos (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne'
  have hG_nk : Real.Gamma (((n - k : ℕ) : ℝ) + (k : ℝ) + 1) = (n ! : ℝ) := by
    rw [Nat.cast_sub (hkm.trans hmn), sub_add_cancel, Real.Gamma_nat_eq_factorial]
  have hG_nm : Real.Gamma (((n - m : ℕ) : ℝ) + (m : ℝ) + 1) = (n ! : ℝ) := by
    rw [Nat.cast_sub hmn, sub_add_cancel, Real.Gamma_nat_eq_factorial]
  rw [dCoeff_apply, dCoeff_apply, laguerreNormConst_def, laguerreNormConst_def, hG_nk, hG_nm,
    gamma_nat_sub_add_one hmn, gamma_nat_sub_add_one (hkm.trans hmn), Real.rpow_sub h2lam,
    Real.rpow_add h2lam, Real.rpow_add h2lam, Real.rpow_one,
    ← Real.rpow_natCast (2 * lam) k, ← Real.rpow_natCast (2 * lam) m]
  field_simp [hhnab, (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne',
    (Nat.cast_pos.mpr (Nat.factorial_pos (n - k))).ne',
    (Nat.cast_pos.mpr (Nat.factorial_pos (n - m))).ne', h2lam.ne',
    (Real.rpow_pos_of_pos h2lam (k : ℝ)).ne', (Real.rpow_pos_of_pos h2lam (m : ℝ)).ne']

/-- Exact monotonicity upper bound for the $L^2_{\omega^k}$ derivative tail ratio:
for $\nu > -1$, $\lambda > 0$, $k \le m \le N + 1$, and $n \ge N + 1$,
$\big(\frac{d_{n,k}^{\nu,\lambda}}{d_{n,m}^{\nu,\lambda}}\big)^2
\frac{\gamma_{n-k}^{k,\lambda}}{\gamma_{n-m}^{m,\lambda}} \le
(2\lambda)^{k - m} \frac{\Gamma(N + 2 - m)}{\Gamma(N + 2 - k)}$. -/
theorem deriv_ratio_neg_le {ν lam : ℝ} (hν : -1 < ν) (hlam : 0 < lam) {k m N n : ℕ}
    (hkm : k ≤ m) (hmN : m ≤ N + 1) (hn : N + 1 ≤ n) :
    (dCoeff ν lam n k / dCoeff ν lam n m) ^ 2 *
        (laguerreNormConst k lam (n - k) / laguerreNormConst m lam (n - m)) ≤
      (2 * lam) ^ ((k : ℝ) - (m : ℝ)) *
        Real.Gamma ((N + 2 : ℝ) - (m : ℝ)) / Real.Gamma ((N + 2 : ℝ) - (k : ℝ)) := by
  have h2lam : 0 < 2 * lam := by positivity
  rw [deriv_ratio_neg_eq hν hlam hkm (hmN.trans hn), mul_div_assoc, mul_div_assoc]
  have hm' : (m : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hmN
  have hkm' : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
  have hmono := gamma_ratio_antitone_nat (n₀ := N + 1) (a := 1 - m) (b := 1 - k)
    (by push_cast; linarith) (by linarith) hn
  rw [show (n : ℝ) + (1 - (m : ℝ)) = (n : ℝ) + 1 - (m : ℝ) by ring,
    show (n : ℝ) + (1 - (k : ℝ)) = (n : ℝ) + 1 - (k : ℝ) by ring,
    show ((N + 1 : ℕ) : ℝ) + (1 - (m : ℝ)) = (N + 2 : ℝ) - (m : ℝ) by push_cast; ring,
    show ((N + 1 : ℕ) : ℝ) + (1 - (k : ℝ)) = (N + 2 : ℝ) - (k : ℝ) by push_cast; ring] at hmono
  exact mul_le_mul_of_nonneg_left hmono (Real.rpow_pos_of_pos h2lam _).le

/-- Exact closed-form Gamma-ratio identity for the right-sided $B_{\nu,\lambda}^r$ tail ratio:
for $\nu > -1$, $\lambda > 0$, $s, r \ge 0$, and $n \in \mathbb{N}$,
$(2\lambda)^{2s - 2r} \frac{\gamma_n^{\nu + s, \lambda}}{\gamma_n^{\nu + r, \lambda}} =
(2\lambda)^{s - r} \frac{\Gamma(n + \nu + s + 1)}{\Gamma(n + \nu + r + 1)}$. -/
theorem right_ratio_pos_eq {ν lam s r : ℝ} (hν : -1 < ν) (hlam : 0 < lam) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (n : ℕ) :
    (2 * lam) ^ (2 * s - 2 * r) *
        (laguerreNormConst (ν + s) lam n / laguerreNormConst (ν + r) lam n) =
      (2 * lam) ^ (s - r) *
        Real.Gamma ((n : ℝ) + ν + s + 1) / Real.Gamma ((n : ℝ) + ν + r + 1) := by
  have h2lam : 0 < 2 * lam := by positivity
  have hGs : Real.Gamma ((n : ℝ) + ν + s + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hGr : Real.Gamma ((n : ℝ) + ν + r + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  rw [laguerreNormConst_def, laguerreNormConst_def,
    show (n : ℝ) + (ν + s) + 1 = (n : ℝ) + ν + s + 1 by ring,
    show (n : ℝ) + (ν + r) + 1 = (n : ℝ) + ν + r + 1 by ring]
  have hpow : (2 * lam) ^ (2 * s - 2 * r) *
      ((2 * lam) ^ (ν + r + 1) / (2 * lam) ^ (ν + s + 1)) = (2 * lam) ^ (s - r) := by
    rw [mul_div_assoc', ← Real.rpow_add h2lam, ← Real.rpow_sub h2lam]; congr 1; ring
  have hrew : (2 * lam) ^ (2 * s - 2 * r) *
        (Real.Gamma ((n : ℝ) + ν + s + 1) / ((2 * lam) ^ (ν + s + 1) * (n ! : ℝ)) /
          (Real.Gamma ((n : ℝ) + ν + r + 1) / ((2 * lam) ^ (ν + r + 1) * (n ! : ℝ)))) =
      ((2 * lam) ^ (2 * s - 2 * r) * ((2 * lam) ^ (ν + r + 1) / (2 * lam) ^ (ν + s + 1))) *
        Real.Gamma ((n : ℝ) + ν + s + 1) / Real.Gamma ((n : ℝ) + ν + r + 1) := by
    field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos n)).ne', hGs, hGr,
      (Real.rpow_pos_of_pos h2lam (ν + s + 1)).ne',
      (Real.rpow_pos_of_pos h2lam (ν + r + 1)).ne']
  rw [hrew, hpow]

/-- Exact monotonicity upper bound for the right-sided $B_{\nu,\lambda}^r$ tail ratio:
for $\nu > -1$, $\lambda > 0$, $0 \le s \le r$, and $n \ge N + 1$,
$(2\lambda)^{2s - 2r} \frac{\gamma_n^{\nu + s, \lambda}}{\gamma_n^{\nu + r, \lambda}} \le
(2\lambda)^{s - r} \frac{\Gamma(N + \nu + s + 2)}{\Gamma(N + \nu + r + 2)}$. -/
theorem right_ratio_pos_le {ν lam s r : ℝ} (hν : -1 < ν) (hlam : 0 < lam) (hs : 0 ≤ s)
    (hsr : s ≤ r) {N n : ℕ} (hn : N + 1 ≤ n) :
    (2 * lam) ^ (2 * s - 2 * r) *
        (laguerreNormConst (ν + s) lam n / laguerreNormConst (ν + r) lam n) ≤
      (2 * lam) ^ (s - r) *
        Real.Gamma ((N : ℝ) + ν + s + 2) / Real.Gamma ((N : ℝ) + ν + r + 2) := by
  have h2lam : 0 < 2 * lam := by positivity
  rw [right_ratio_pos_eq hν hlam hs (hs.trans hsr) n, mul_div_assoc, mul_div_assoc]
  have hmono := gamma_ratio_antitone_nat (n₀ := N + 1) (a := ν + s + 1) (b := ν + r + 1)
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]) (by linarith) hn
  rw [show ((N + 1 : ℕ) : ℝ) + (ν + s + 1) = (N : ℝ) + ν + s + 2 by push_cast; ring,
    show ((N + 1 : ℕ) : ℝ) + (ν + r + 1) = (N : ℝ) + ν + r + 2 by push_cast; ring,
    show (n : ℝ) + (ν + s + 1) = (n : ℝ) + ν + s + 1 by ring,
    show (n : ℝ) + (ν + r + 1) = (n : ℝ) + ν + r + 1 by ring] at hmono
  exact mul_le_mul_of_nonneg_left hmono (Real.rpow_pos_of_pos h2lam _).le

end StirlingAndGammaRatios

section WeightedSobolevSpaces

/-- Weighted $L^2_{\omega^a}(\mathbb{R}^+)$ norm `(eLpNorm u 2 (laguerreWeight a)).toReal`. -/
def weightedL2Norm (a : ℝ) (u : ℝ → ℝ) : ℝ := (eLpNorm u 2 (laguerreWeight a)).toReal

/-- Unapplied definitional expansion of `weightedL2Norm`. -/
theorem weightedL2Norm_def (a : ℝ) :
    weightedL2Norm a = fun u ↦ (eLpNorm u 2 (laguerreWeight a)).toReal := by rfl

/-- Pointwise definitional expansion of `weightedL2Norm`. -/
@[simp]
theorem weightedL2Norm_apply (a : ℝ) (u : ℝ → ℝ) :
    weightedL2Norm a u = (eLpNorm u 2 (laguerreWeight a)).toReal := by rfl

/-- Nonnegativity of `weightedL2Norm`. -/
theorem weightedL2Norm_nonneg (a : ℝ) (u : ℝ → ℝ) : 0 ≤ weightedL2Norm a u :=
  ENNReal.toReal_nonneg

/-- For `hu : MemLp u 2 (laguerreWeight a)`, `weightedL2Norm a u` equals `‖hu.toLp u‖`. -/
theorem weightedL2Norm_eq_norm_toLp {a : ℝ} {u : ℝ → ℝ} (hu : MemLp u 2 (laguerreWeight a)) :
    weightedL2Norm a u = ‖hu.toLp u‖ := by rw [weightedL2Norm_apply, Lp.norm_toLp u hu]

/-- Congruence of `weightedL2Norm` under `laguerreWeight a`-a.e. equality. -/
theorem weightedL2Norm_congr_ae {a : ℝ} {u v : ℝ → ℝ} (h : u =ᵐ[laguerreWeight a] v) :
    weightedL2Norm a u = weightedL2Norm a v := by
  rw [weightedL2Norm_apply, weightedL2Norm_apply, eLpNorm_congr_ae h]

/-- Exact set-integral formula for the squared weighted $L^2_{\omega^a}$ norm of `hu : MemLp`. -/
theorem weightedL2Norm_sq_eq_setIntegral {a : ℝ} {u : ℝ → ℝ} (hu : MemLp u 2 (laguerreWeight a)) :
    (weightedL2Norm a u) ^ 2 = ∫ x in Ioi (0 : ℝ), u x ^ 2 * x ^ a := by
  rw [weightedL2Norm_eq_norm_toLp hu, hu.norm_toLp_sq, laguerreWeight_eq_Ioi_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_laguerreWeightDensity a).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_ae measurableSet_Ioi
    (Filter.Eventually.of_forall fun x (hx : 0 < x) ↦ ?_)
  rw [ENNReal.toReal_ofReal (laguerreWeightDensity_nonneg a x), laguerreWeightDensity_apply,
    ite_eq_left hx, smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_comm]

/-- For `hu : MemLp u 2 (laguerreWeight a)` and `hv : MemLp v 2 (laguerreWeight a)`,
`weightedL2Norm a (fun x ↦ u x - v x) = ‖hu.toLp u - hv.toLp v‖`. -/
theorem weightedL2Norm_sub_eq_norm_toLp_sub {a : ℝ} {u v : ℝ → ℝ}
    (hu : MemLp u 2 (laguerreWeight a)) (hv : MemLp v 2 (laguerreWeight a)) :
    weightedL2Norm a (fun x ↦ u x - v x) = ‖hu.toLp u - hv.toLp v‖ := by
  rw [weightedL2Norm_apply, Lp.norm_def]; congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hu.toLp u) (hv.toLp v), hu.coeFn_toLp, hv.coeFn_toLp] with x hs h1
    h2
  rw [hs, Pi.sub_apply, h1, h2]

/-- Pointwise finite-sum `MemLp` closure. -/
theorem memLp_finset_sum_fun {ι : Type*} (s : Finset ι) {p : ℝ≥0∞} {μ : Measure ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).ae_eq
      (.of_forall fun x ↦ by simp [Finset.sum_insert ha])

/-- Almost-everywhere identification of a pointwise linear combination of `genLaguerreFun` with
the corresponding `Lp` linear combination. -/
theorem coeFn_sum_smul_genLaguerreFunLp (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (s : Finset ℕ) (c : ℕ → ℝ) :
    (fun x : ℝ ↦ ∑ n ∈ s, c n * genLaguerreFun α lam n x) =ᵐ[laguerreWeight α]
      ⇑(∑ n ∈ s, c n • genLaguerreFunLp ℝ α hlam n) := by
  induction s using Finset.induction with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (laguerreWeight α)] with x hx
    simp only [Finset.sum_empty]; exact hx.symm
  | @insert a s ha ih =>
    filter_upwards [ih, Lp.coeFn_add (c a • genLaguerreFunLp ℝ α hlam a)
        (∑ n ∈ s, c n • genLaguerreFunLp ℝ α hlam n),
      Lp.coeFn_smul (c a) (genLaguerreFunLp ℝ α hlam a),
      coeFn_genLaguerreFunLp ℝ α hlam a] with x hx_ih hx_add hx_sm hx_coe
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hx_add, Pi.add_apply, hx_sm, Pi.smul_apply,
      hx_coe, smul_eq_mul, hx_ih]; rfl

/-- GLF coefficient of a finite linear combination in `Lp`. -/
theorem glfCoeff_sum_smul_genLaguerreFunLp (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (s : Finset ℕ) (c : ℕ → ℝ) (n : ℕ) :
    glfCoeff ℝ α hlam (∑ j ∈ s, c j • genLaguerreFunLp ℝ α hlam j) n =
      if n ∈ s then c n else 0 := by
  have hγ : 0 < laguerreNormConst |α| lam n :=
    laguerreNormConst_pos (by linarith [abs_nonneg α]) hlam n
  rw [glfCoeff_apply, Algebra.algebraMap_self, RingHom.id_apply, inner_sum,
    Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_smul_right, inner_genLaguerreFunLp, Algebra.algebraMap_self, RingHom.id_apply,
        mul_ite, mul_zero]]
  by_cases hn : n ∈ s
  · rw [ite_eq_left hn, Finset.sum_ite_eq_of_mem _ _ _ hn, mul_div_cancel_right₀ (c n) hγ.ne']
  · rw [ite_eq_right hn, Finset.sum_eq_zero fun j hj ↦ by
      simp [show n ≠ j from fun h ↦ hn (h ▸ hj)], zero_div]

/-- GLF coefficient of `hmem.toLp` for a finite linear combination of `genLaguerreFun`. -/
theorem glfCoeff_toLp_sum (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (s : Finset ℕ) (c : ℕ → ℝ)
    (hmem : MemLp (fun x ↦ ∑ j ∈ s, c j * genLaguerreFun α lam j x) 2 (laguerreWeight α))
    (n : ℕ) :
    glfCoeff ℝ α hlam (hmem.toLp (fun x ↦ ∑ j ∈ s, c j * genLaguerreFun α lam j x)) n =
      if n ∈ s then c n else 0 := by
  have hlp : hmem.toLp (fun x ↦ ∑ j ∈ s, c j * genLaguerreFun α lam j x) =
      ∑ j ∈ s, c j • genLaguerreFunLp ℝ α hlam j :=
    Lp.ext (hmem.coeFn_toLp.trans (coeFn_sum_smul_genLaguerreFunLp α hlam s c))
  rw [hlp, glfCoeff_sum_smul_genLaguerreFunLp]

/-- Nonvanishing of every generalized Laguerre function $\mathcal{L}_n^{(\alpha, \lambda)}$ for
$\lambda > 0$. -/
theorem genLaguerreFun_ne_zero {α lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    genLaguerreFun α lam n ≠ 0 := by
  intro h0
  have hlp : (memLp_genLaguerreFun ℝ α hlam n).toLp (genLaguerreFun α lam n) =
      genLaguerreFunLp ℝ α hlam n :=
    Lp.ext ((memLp_genLaguerreFun ℝ α hlam n).coeFn_toLp.trans
      (coeFn_genLaguerreFunLp ℝ α hlam n).symm)
  have hzero : genLaguerreFunLp ℝ α hlam n = 0 := by
    rw [← hlp]; apply Lp.ext
    refine (memLp_genLaguerreFun ℝ α hlam n).coeFn_toLp.trans ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (laguerreWeight α)] with x hx; rw [congrFun h0 x, hx]; rfl
  have hnorm := norm_sq_genLaguerreFunLp ℝ α hlam n
  rw [hzero, norm_zero, zero_pow two_ne_zero] at hnorm
  exact (laguerreNormConst_pos (by linarith [abs_nonneg α]) hlam n).ne hnorm

/-- Membership predicate for the non-uniformly weighted Sobolev space
$A_{\nu, \lambda}^m(\mathbb{R}^+) = \{u \in L^2_{\omega^{-\nu}}(\mathbb{R}^+) :
{}_0\mathrm{D}_x^{\nu + k, \lambda} u \in L^2_{\omega^k}(\mathbb{R}^+),\; 0 \le k \le m\}$. -/
structure MemANuLam (ν lam : ℝ) (m : ℕ) (u : ℝ → ℝ) : Prop where
  /-- Base $L^2_{\omega^{-\nu}}(\mathbb{R}^+)$ integrability of `u`. -/
  memBase : MemLp u 2 (laguerreWeight (-ν))
  /-- Weighted $L^2_{\omega^k}(\mathbb{R}^+)$ integrability of derivatives for $k \le m$. -/
  memDeriv : ∀ k ≤ m, MemLp
    (fun x ↦ temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0 u x)
    2 (laguerreWeight (k : ℝ))

/-- Equivalence unfolding `MemANuLam`. -/
@[simp]
theorem memANuLam_iff {ν lam : ℝ} {m : ℕ} {u : ℝ → ℝ} :
    MemANuLam ν lam m u ↔ MemLp u 2 (laguerreWeight (-ν)) ∧
      ∀ k ≤ m, MemLp (fun x ↦ temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0 u x)
        2 (laguerreWeight (k : ℝ)) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Weighted Sobolev semi-norm $|u|_{A_{\nu, \lambda}^m} :=
\|{}_0\mathrm{D}_x^{\nu + m, \lambda} u\|_{\omega^m}$. -/
def seminormANuLam (ν lam : ℝ) (m : ℕ) (u : ℝ → ℝ) : ℝ :=
  weightedL2Norm (m : ℝ)
    (fun x ↦ temperedDerivLeft (⌊ν + (m : ℝ)⌋₊ + 1) (ν + (m : ℝ)) lam 0 u x)

/-- Unapplied definitional expansion of `seminormANuLam`. -/
theorem seminormANuLam_def (ν lam : ℝ) (m : ℕ) :
    seminormANuLam ν lam m = fun u ↦ weightedL2Norm (m : ℝ)
      (fun x ↦ temperedDerivLeft (⌊ν + (m : ℝ)⌋₊ + 1) (ν + (m : ℝ)) lam 0 u x) := by rfl

/-- Pointwise definitional expansion of `seminormANuLam`. -/
@[simp]
theorem seminormANuLam_apply (ν lam : ℝ) (m : ℕ) (u : ℝ → ℝ) :
    seminormANuLam ν lam m u = weightedL2Norm (m : ℝ)
      (fun x ↦ temperedDerivLeft (⌊ν + (m : ℝ)⌋₊ + 1) (ν + (m : ℝ)) lam 0 u x) := by rfl

/-- Weighted Sobolev norm $\|u\|_{A_{\nu, \lambda}^m} :=
\big(\|u\|_{\omega^{-\nu}}^2 + \sum_{k = 0}^m
\|{}_0\mathrm{D}_x^{\nu + k, \lambda} u\|_{\omega^k}^2\big)^{1/2}$. -/
def normANuLam (ν lam : ℝ) (m : ℕ) (u : ℝ → ℝ) : ℝ :=
  Real.sqrt ((weightedL2Norm (-ν) u) ^ 2 + ∑ k ∈ Finset.range (m + 1),
    (weightedL2Norm (k : ℝ)
      (fun x ↦ temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0 u x)) ^ 2)

/-- Unapplied definitional expansion of `normANuLam`. -/
theorem normANuLam_def (ν lam : ℝ) (m : ℕ) :
    normANuLam ν lam m = fun u ↦ Real.sqrt ((weightedL2Norm (-ν) u) ^ 2 +
      ∑ k ∈ Finset.range (m + 1), (weightedL2Norm (k : ℝ)
        (fun x ↦ temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0 u x)) ^ 2) := by
  rfl

/-- Pointwise definitional expansion of `normANuLam`. -/
@[simp]
theorem normANuLam_apply (ν lam : ℝ) (m : ℕ) (u : ℝ → ℝ) :
    normANuLam ν lam m u = Real.sqrt ((weightedL2Norm (-ν) u) ^ 2 +
      ∑ k ∈ Finset.range (m + 1), (weightedL2Norm (k : ℝ)
        (fun x ↦ temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0 u x)) ^ 2) := by
  rfl

/-- Dominance `seminormANuLam ν lam m u ≤ normANuLam ν lam m u`. -/
theorem seminormANuLam_le_normANuLam (ν lam : ℝ) (m : ℕ) (u : ℝ → ℝ) :
    seminormANuLam ν lam m u ≤ normANuLam ν lam m u := by
  rw [seminormANuLam_apply, normANuLam_apply]
  refine Real.le_sqrt_of_sq_le ?_
  have hsingle := Finset.single_le_sum (s := Finset.range (m + 1))
    (f := fun k : ℕ ↦ (weightedL2Norm (k : ℝ)
      (fun x ↦ temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0 u x)) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  linarith [sq_nonneg (weightedL2Norm (-ν) u)]

/-- Membership predicate for the non-uniformly weighted Sobolev space
$B_{\nu, \lambda}^r(\mathbb{R}^+) = \{u \in L^2_{\omega^\nu}(\mathbb{R}^+) :
{}_x\mathrm{D}_\infty^{s, \lambda} u \in L^2_{\omega^{\nu + s}}(\mathbb{R}^+),\;
0 \le s \le r\}$. -/
structure MemBNuLam (ν lam r : ℝ) (u : ℝ → ℝ) : Prop where
  /-- Base $L^2_{\omega^\nu}(\mathbb{R}^+)$ integrability of `u`. -/
  memBase : MemLp u 2 (laguerreWeight ν)
  /-- Weighted $L^2_{\omega^{\nu + s}}(\mathbb{R}^+)$ integrability for $0 \le s \le r$. -/
  memDeriv : ∀ s : ℝ, 0 ≤ s → s ≤ r →
    MemLp (fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam u x) 2 (laguerreWeight (ν + s))

/-- Equivalence unfolding `MemBNuLam`. -/
@[simp]
theorem memBNuLam_iff {ν lam r : ℝ} {u : ℝ → ℝ} :
    MemBNuLam ν lam r u ↔ MemLp u 2 (laguerreWeight ν) ∧ ∀ s : ℝ, 0 ≤ s → s ≤ r →
      MemLp (fun x ↦ temperedDerivRightInf (⌊s⌋₊ + 1) s lam u x) 2 (laguerreWeight (ν + s)) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Weighted Sobolev semi-norm $|u|_{B_{\nu, \lambda}^r} :=
\|{}_x\mathrm{D}_\infty^{r, \lambda} u\|_{\omega^{\nu + r}}$. -/
def seminormBNuLam (ν lam r : ℝ) (u : ℝ → ℝ) : ℝ :=
  weightedL2Norm (ν + r) (fun x ↦ temperedDerivRightInf (⌊r⌋₊ + 1) r lam u x)

/-- Unapplied definitional expansion of `seminormBNuLam`. -/
theorem seminormBNuLam_def (ν lam r : ℝ) :
    seminormBNuLam ν lam r = fun u ↦
      weightedL2Norm (ν + r) (fun x ↦ temperedDerivRightInf (⌊r⌋₊ + 1) r lam u x) := by rfl

/-- Pointwise definitional expansion of `seminormBNuLam`. -/
@[simp]
theorem seminormBNuLam_apply (ν lam r : ℝ) (u : ℝ → ℝ) :
    seminormBNuLam ν lam r u =
      weightedL2Norm (ν + r) (fun x ↦ temperedDerivRightInf (⌊r⌋₊ + 1) r lam u x) := by rfl

/-- Weighted Sobolev norm $\|u\|_{B_{\nu, \lambda}^r} :=
\big(\|u\|_{\omega^\nu}^2 + |u|_{B_{\nu, \lambda}^r}^2\big)^{1/2}$. -/
def normBNuLam (ν lam r : ℝ) (u : ℝ → ℝ) : ℝ :=
  Real.sqrt ((weightedL2Norm ν u) ^ 2 + (seminormBNuLam ν lam r u) ^ 2)

/-- Unapplied definitional expansion of `normBNuLam`. -/
theorem normBNuLam_def (ν lam r : ℝ) :
    normBNuLam ν lam r = fun u ↦
      Real.sqrt ((weightedL2Norm ν u) ^ 2 + (seminormBNuLam ν lam r u) ^ 2) := by rfl

/-- Pointwise definitional expansion of `normBNuLam`. -/
@[simp]
theorem normBNuLam_apply (ν lam r : ℝ) (u : ℝ → ℝ) :
    normBNuLam ν lam r u =
      Real.sqrt ((weightedL2Norm ν u) ^ 2 + (seminormBNuLam ν lam r u) ^ 2) := by rfl

/-- Dominance `seminormBNuLam ν lam r u ≤ normBNuLam ν lam r u`. -/
theorem seminormBNuLam_le_normBNuLam (ν lam r : ℝ) (u : ℝ → ℝ) :
    seminormBNuLam ν lam r u ≤ normBNuLam ν lam r u := by
  rw [normBNuLam_apply]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (weightedL2Norm ν u)])

/-- Canonical smooth pointwise representative of the negative-index projection
$\pi_N^{-\nu, \lambda} u$:
$\sum_{n = 0}^N \hat{u}_n \mathcal{L}_n^{(-\nu, \lambda)}(x)$. -/
def glfProjNegFun (ν lam : ℝ) (hlam : 0 < lam) (N : ℕ)
    (u : Lp ℝ 2 (laguerreWeight (-ν))) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), glfCoeff ℝ (-ν) hlam u n * genLaguerreFun (-ν) lam n x

/-- Unapplied definitional expansion of `glfProjNegFun`. -/
theorem glfProjNegFun_def (ν lam : ℝ) (hlam : 0 < lam) (N : ℕ)
    (u : Lp ℝ 2 (laguerreWeight (-ν))) :
    glfProjNegFun ν lam hlam N u = fun x ↦
      ∑ n ∈ Finset.range (N + 1), glfCoeff ℝ (-ν) hlam u n * genLaguerreFun (-ν) lam n x := by
  rfl

/-- Pointwise definitional expansion of `glfProjNegFun`. -/
@[simp]
theorem glfProjNegFun_apply (ν lam : ℝ) (hlam : 0 < lam) (N : ℕ)
    (u : Lp ℝ 2 (laguerreWeight (-ν))) (x : ℝ) :
    glfProjNegFun ν lam hlam N u x =
      ∑ n ∈ Finset.range (N + 1), glfCoeff ℝ (-ν) hlam u n * genLaguerreFun (-ν) lam n x := by
  rfl

/-- `glfProjNegFun` belongs to $L^2_{\omega^{-\nu}}(\mathbb{R}^+)$. -/
theorem memLp_glfProjNegFun (ν lam : ℝ) (hlam : 0 < lam) (N : ℕ)
    (u : Lp ℝ 2 (laguerreWeight (-ν))) :
    MemLp (glfProjNegFun ν lam hlam N u) 2 (laguerreWeight (-ν)) :=
  memLp_finset_sum_fun _ fun n _ ↦ (memLp_genLaguerreFun ℝ (-ν) hlam n).const_mul _

/-- Almost-everywhere agreement of `glfProjNegFun` with `glfProjNeg ℝ ν hlam N u`. -/
theorem coeFn_glfProjNegFun (ν lam : ℝ) (hlam : 0 < lam) (N : ℕ)
    (u : Lp ℝ 2 (laguerreWeight (-ν))) :
    (glfProjNegFun ν lam hlam N u : ℝ → ℝ) =ᵐ[laguerreWeight (-ν)]
      ⇑(glfProjNeg ℝ ν hlam N u) := by
  rw [glfProjNegFun_def, glfProjNeg_apply, glfOrthogonalProj_eq_sum]
  exact coeFn_sum_smul_genLaguerreFunLp (-ν) hlam (Finset.range (N + 1)) (glfCoeff ℝ (-ν) hlam u)

/-- Canonical smooth pointwise representative of the nonnegative-index projection
$\Pi_N^{\nu, \lambda} u$:
$\sum_{n = 0}^N \hat{u}_n \mathcal{L}_n^{(\nu, \lambda)}(x)$. -/
def glfProjPosFun (ν lam : ℝ) (hlam : 0 < lam) (N : ℕ)
    (u : Lp ℝ 2 (laguerreWeight ν)) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), glfCoeff ℝ ν hlam u n * genLaguerreFun ν lam n x

/-- Unapplied definitional expansion of `glfProjPosFun`. -/
theorem glfProjPosFun_def (ν lam : ℝ) (hlam : 0 < lam) (N : ℕ)
    (u : Lp ℝ 2 (laguerreWeight ν)) :
    glfProjPosFun ν lam hlam N u = fun x ↦
      ∑ n ∈ Finset.range (N + 1), glfCoeff ℝ ν hlam u n * genLaguerreFun ν lam n x := by rfl

/-- Pointwise definitional expansion of `glfProjPosFun`. -/
@[simp]
theorem glfProjPosFun_apply (ν lam : ℝ) (hlam : 0 < lam) (N : ℕ)
    (u : Lp ℝ 2 (laguerreWeight ν)) (x : ℝ) :
    glfProjPosFun ν lam hlam N u x =
      ∑ n ∈ Finset.range (N + 1), glfCoeff ℝ ν hlam u n * genLaguerreFun ν lam n x := by rfl

/-- `glfProjPosFun` belongs to $L^2_{\omega^\nu}(\mathbb{R}^+)$. -/
theorem memLp_glfProjPosFun (ν lam : ℝ) (hlam : 0 < lam) (N : ℕ)
    (u : Lp ℝ 2 (laguerreWeight ν)) :
    MemLp (glfProjPosFun ν lam hlam N u) 2 (laguerreWeight ν) :=
  memLp_finset_sum_fun _ fun n _ ↦ (memLp_genLaguerreFun ℝ ν hlam n).const_mul _

/-- Almost-everywhere agreement of `glfProjPosFun` with `glfProjPos ℝ ν hlam N u`. -/
theorem coeFn_glfProjPosFun (ν lam : ℝ) (hlam : 0 < lam) (N : ℕ)
    (u : Lp ℝ 2 (laguerreWeight ν)) :
    (glfProjPosFun ν lam hlam N u : ℝ → ℝ) =ᵐ[laguerreWeight ν]
      ⇑(glfProjPos ℝ ν hlam N u) := by
  rw [glfProjPosFun_def, glfProjPos_apply, glfOrthogonalProj_eq_sum]
  exact coeFn_sum_smul_genLaguerreFunLp ν hlam (Finset.range (N + 1)) (glfCoeff ℝ ν hlam u)

end WeightedSobolevSpaces

section ApproximationPredicates

/-- Left-sided tempered fractional primitive
${}_0\mathrm{I}_x^{\lfloor \nu \rfloor_+ + 1 - \nu}(e^{\lambda \cdot} u)(x)$ appearing in the
differentiation and origin-compatibility conditions for $A_{\nu, \lambda}^m(\mathbb{R}^+)$. -/
def temperedPrimitiveLeft (ν lam : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  riemannLiouvilleIntegral ((⌊ν⌋₊ + 1 : ℕ) - ν) 0 (fun t ↦ Real.exp (lam * t) * u t) x

/-- Unapplied definitional expansion of `temperedPrimitiveLeft`. -/
theorem temperedPrimitiveLeft_def (ν lam : ℝ) (u : ℝ → ℝ) :
    temperedPrimitiveLeft ν lam u = fun x ↦
      riemannLiouvilleIntegral ((⌊ν⌋₊ + 1 : ℕ) - ν) 0
        (fun t ↦ Real.exp (lam * t) * u t) x := by rfl

/-- Pointwise definitional expansion of `temperedPrimitiveLeft`. -/
@[simp]
theorem temperedPrimitiveLeft_apply (ν lam : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    temperedPrimitiveLeft ν lam u x =
      riemannLiouvilleIntegral ((⌊ν⌋₊ + 1 : ℕ) - ν) 0
        (fun t ↦ Real.exp (lam * t) * u t) x := by rfl

/-- Order-invariance of the fractional integration exponent when `0 ≤ ν` and `k : ℕ`:
`((⌊ν + k⌋₊ + 1 : ℕ) : ℝ) - (ν + k) = ((⌊ν⌋₊ + 1 : ℕ) : ℝ) - ν`. -/
theorem floor_add_nat_sub_eq {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    ((⌊ν + (k : ℝ)⌋₊ + 1 : ℕ) : ℝ) - (ν + (k : ℝ)) = ((⌊ν⌋₊ + 1 : ℕ) : ℝ) - ν := by
  rw [Nat.floor_add_natCast hν]
  push_cast
  ring

/-- Local Riemann–Liouville integrability and smoothness hypothesis for `u` at order
`⌊ν + k⌋₊ + 1` on `(0, ∞)`, ensuring linearity and iterated differentiability of
`temperedDerivLeft` on `(0, ∞)`. -/
def LocallyTemperedSmoothLeft (ν lam : ℝ) (m : ℕ) (u : ℝ → ℝ) : Prop :=
  ∀ k ≤ m, ∀ x > 0,
    (∀ᶠ y in 𝓝 x,
      RiemannLiouvilleIntegrable ((⌊ν + (k : ℝ)⌋₊ + 1 : ℕ) - (ν + (k : ℝ))) 0
        (fun t ↦ Real.exp (lam * t) * u t) y) ∧
    ContDiffAt ℝ (⌊ν + (k : ℝ)⌋₊ + 1)
      (riemannLiouvilleIntegral ((⌊ν + (k : ℝ)⌋₊ + 1 : ℕ) - (ν + (k : ℝ))) 0
        (fun t ↦ Real.exp (lam * t) * u t)) x

/-- Equivalence unfolding `LocallyTemperedSmoothLeft`. -/
@[simp]
theorem locallyTemperedSmoothLeft_iff {ν lam : ℝ} {m : ℕ} {u : ℝ → ℝ} :
    LocallyTemperedSmoothLeft ν lam m u ↔
      ∀ k ≤ m, ∀ x > 0,
        (∀ᶠ y in 𝓝 x,
          RiemannLiouvilleIntegrable ((⌊ν + (k : ℝ)⌋₊ + 1 : ℕ) - (ν + (k : ℝ))) 0
            (fun t ↦ Real.exp (lam * t) * u t) y) ∧
        ContDiffAt ℝ (⌊ν + (k : ℝ)⌋₊ + 1)
          (riemannLiouvilleIntegral ((⌊ν + (k : ℝ)⌋₊ + 1 : ℕ) - (ν + (k : ℝ))) 0
            (fun t ↦ Real.exp (lam * t) * u t)) x := Iff.rfl

/-- Local right-sided improper Riemann–Liouville integrability and smoothness hypothesis for `u`
at order `⌊s⌋₊ + 1` on `(0, ∞)`, ensuring linearity and iterated differentiability of
`temperedDerivRightInf` on `(0, ∞)`. -/
def LocallyTemperedSmoothRight (lam s : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ x > 0,
    (∀ᶠ y in 𝓝 x, IntegrableOn (fun t : ℝ ↦
        ((t - y) ^ (((⌊s⌋₊ + 1 : ℕ) : ℝ) - s - 1) / Real.Gamma (((⌊s⌋₊ + 1 : ℕ) : ℝ) - s)) *
          (Real.exp (-(lam * t)) * u t)) (Ioi y)) ∧
    ContDiffAt ℝ (⌊s⌋₊ + 1) (riemannLiouvilleIntegralRightInf
      (((⌊s⌋₊ + 1 : ℕ) : ℝ) - s) (fun t ↦ Real.exp (-(lam * t)) * u t)) x

/-- Equivalence unfolding `LocallyTemperedSmoothRight`. -/
@[simp]
theorem locallyTemperedSmoothRight_iff {lam s : ℝ} {u : ℝ → ℝ} :
    LocallyTemperedSmoothRight lam s u ↔
      ∀ x > 0,
        (∀ᶠ y in 𝓝 x, IntegrableOn (fun t : ℝ ↦
            ((t - y) ^ (((⌊s⌋₊ + 1 : ℕ) : ℝ) - s - 1) /
              Real.Gamma (((⌊s⌋₊ + 1 : ℕ) : ℝ) - s)) *
              (Real.exp (-(lam * t)) * u t)) (Ioi y)) ∧
        ContDiffAt ℝ (⌊s⌋₊ + 1) (riemannLiouvilleIntegralRightInf
          (((⌊s⌋₊ + 1 : ℕ) : ℝ) - s) (fun t ↦ Real.exp (-(lam * t)) * u t)) x := Iff.rfl

end ApproximationPredicates

section HalfLineIntegrationByParts

/-- Almost-everywhere equality on `(0, ∞)` is equivalent to almost-everywhere equality under
`laguerreWeight α`. -/
theorem ae_restrict_Ioi_iff_ae_laguerreWeight (α : ℝ) {f g : ℝ → ℝ} :
    f =ᵐ[volume.restrict (Ioi 0)] g ↔ f =ᵐ[laguerreWeight α] g := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi, Filter.EventuallyEq,
    ae_laguerreWeight_iff_pos]
  simp_rw [Set.mem_Ioi]

/-- Differentiability of `iteratedDeriv j F` from `ContDiffAt ℝ (j + 1 : ℕ) F x`. -/
theorem differentiableAt_iteratedDeriv_of_contDiffAt {j : ℕ} {F : ℝ → ℝ} {x : ℝ}
    (hF : ContDiffAt ℝ (j + 1 : ℕ) F x) :
    DifferentiableAt ℝ (iteratedDeriv j F) x := by
  induction j generalizing F with
  | zero =>
    rw [iteratedDeriv_zero]
    exact hF.differentiableAt (by simp)
  | succ j ih =>
    rw [iteratedDeriv_succ']
    exact ih (hF.derivWithin (by norm_cast))

/-- `MemLp` of weighted exponential polynomials `x ^ a * exp (-lam * x) * Q(2 * lam * x)` on
`(0, ∞)` for `0 ≤ a` and `0 < lam`. -/
theorem memLp_rpow_mul_exp_neg_mul_poly {a lam : ℝ} (ha : 0 ≤ a) (hlam : 0 < lam)
    (Q : ℝ[X]) :
    MemLp (fun x : ℝ ↦ x ^ a * Real.exp (-lam * x) * Q.eval (2 * lam * x))
      2 (volume.restrict (Ioi 0)) := by
  have hsum : ∀ d : ℕ, MemLp (fun x : ℝ ↦ (Q.coeff d * (2 * lam) ^ d) *
      (x ^ (a + (d : ℝ)) * Real.exp (-lam * x))) 2 (volume.restrict (Ioi 0)) := fun d ↦ by
    refine MemLp.const_mul ?_ _
    have hm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (a + (d : ℝ)) * Real.exp (-lam * x))
        (volume.restrict (Ioi 0)) :=
      ((measurable_id.pow_const _).mul
        (measurable_const.mul measurable_id).exp).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hm]
    have hcongr : Set.EqOn (fun x : ℝ ↦ ‖x ^ (a + (d : ℝ)) * Real.exp (-lam * x)‖ ^ 2)
        (fun x : ℝ ↦ x ^ ((2 * (a + (d : ℝ)) + 1) - 1) * Real.exp (-(2 * lam * x)))
        (Ioi (0 : ℝ)) := fun x (hx : 0 < x) ↦ by
      dsimp only
      rw [Real.norm_eq_abs, sq_abs, mul_pow, ← Real.rpow_natCast (x ^ (a + (d : ℝ))) 2,
        ← Real.rpow_mul hx.le, ← Real.exp_nat_mul]
      congr 1 <;> [congr 1; congr 1] <;> push_cast <;> ring
    exact (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
      (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity : 0 < 2 * lam)).congr_fun
      hcongr.symm measurableSet_Ioi
  refine (memLp_finset_sum_fun (Finset.range (Q.natDegree + 1)) fun d _ ↦ hsum d).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [mul_pow, Real.rpow_add hx, Real.rpow_natCast]; ring

/-- Half-line fundamental theorem of calculus for integrable functions vanishing at `0⁺`:
if `H` has derivative `H'` on `(0, ∞)`, both `H` and `H'` are integrable on `(0, ∞)`, and
`H(x) → 0` as `x → 0⁺`, then `∫ x in Ioi 0, H' x = 0`. -/
theorem integral_Ioi_deriv_eq_zero {H H' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (H' x) x)
    (hH_int : IntegrableOn H (Ioi 0)) (hH'_int : IntegrableOn H' (Ioi 0))
    (hlim0 : Tendsto H (𝓝[>] 0) (𝓝 0)) :
    ∫ x in Ioi (0 : ℝ), H' x = 0 := by
  let L : ℝ := H 1 + ∫ x in Ioi (1 : ℝ), H' x
  have hH'_1 : IntegrableOn H' (Ioi (1 : ℝ)) :=
    hH'_int.mono_set (Ioi_subset_Ioi (by norm_num))
  have hlim_inf : Tendsto H atTop (𝓝 L) := by
    have h_ev : H =ᶠ[atTop] fun b : ℝ ↦ H 1 + ∫ x in (1 : ℝ)..b, H' x := by
      filter_upwards [Ici_mem_atTop (1 : ℝ)] with b (hb : 1 ≤ b)
      have hint_1b : IntervalIntegrable H' volume 1 b :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).mpr
          (hH'_int.mono_set (fun _ hx ↦ lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx.1.le))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1) (b := b)
        (fun x hx ↦ hderiv x
          (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (Set.uIcc_of_le hb ▸ hx).1)) hint_1b
      linarith
    have h_int : Tendsto (fun b : ℝ ↦ H 1 + ∫ x in (1 : ℝ)..b, H' x) atTop (𝓝 L) :=
      tendsto_const_nhds.add (intervalIntegral_tendsto_integral_Ioi 1 hH'_1 tendsto_id)
    exact h_int.congr' h_ev.symm
  have hL_zero : L = 0 := by
    let S : ℕ → ℝ := fun n ↦ ∫ x in (0 : ℝ)..(n : ℝ), H x
    have hint_0n : ∀ n : ℕ, IntervalIntegrable H volume 0 (n : ℝ) := fun n ↦
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (Nat.cast_nonneg n)).mpr
        (hH_int.mono_set Ioo_subset_Ioi_self)
    have hS_lim : Tendsto S atTop (𝓝 (∫ x in Ioi (0 : ℝ), H x)) :=
      intervalIntegral_tendsto_integral_Ioi 0 hH_int tendsto_natCast_atTop_atTop
    have hdiff_0 : Tendsto (fun n : ℕ ↦ S (n + 1) - S n) atTop (𝓝 0) := by
      simpa [sub_self] using (hS_lim.comp (tendsto_add_atTop_nat 1)).sub hS_lim
    have hdiff_eq : (fun n : ℕ ↦ S (n + 1) - S n) =
        fun n : ℕ ↦ ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), H x := _root_.funext fun n ↦
      intervalIntegral.integral_interval_sub_left (hint_0n (n + 1)) (hint_0n n)
    have hdiff_L : Tendsto (fun n : ℕ ↦ ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), H x) atTop (𝓝 L) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp hlim_inf (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := exists_nat_ge B
      refine ⟨N, fun n hn ↦ ?_⟩
      have hlen : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      have hsub : (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), H x) - L =
          ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (H x - L) := by
        rw [intervalIntegral.integral_sub (hint_0n (n + 1) |>.mono_set (by
            have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
            rw [Set.uIcc_of_le hn_le, Set.uIcc_of_le (Nat.cast_nonneg _)]
            exact Set.Icc_subset_Icc_left (Nat.cast_nonneg n))) intervalIntegrable_const,
          intervalIntegral.integral_const, hlen, one_smul]
      rw [Real.dist_eq, hsub]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (n : ℝ))
        (b := ((n + 1 : ℕ) : ℝ)) (f := fun x ↦ H x - L) (C := ε / 2) fun x hx ↦ by
        rw [uIoc_of_le (by push_cast; linarith)] at hx
        have hxn : B ≤ x := hN.trans (le_trans (Nat.cast_le.mpr hn) hx.1.le)
        exact le_of_lt (by simpa [Real.dist_eq] using hB x hxn)
      rw [Real.norm_eq_abs, hlen, abs_one, mul_one] at hle
      linarith
    have hdiff_0' : Tendsto (fun n : ℕ ↦ ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), H x) atTop (𝓝 0) := by
      rwa [← hdiff_eq]
    exact tendsto_nhds_unique hdiff_L hdiff_0'
  have hftc_a : ∀ a : ℝ, 0 < a → ∫ x in Ioi a, H' x = -H a := fun a ha ↦ by
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x hx ↦ hderiv x (lt_of_lt_of_le ha hx))
      (hH'_int.mono_set (Ioi_subset_Ioi ha.le)) (hL_zero ▸ hlim_inf)
    simpa [zero_sub] using h
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by dsimp [a]; positivity
  have ha_lim : Tendsto a atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      .of_forall ha_pos⟩
  have hrhs_lim : Tendsto (fun n : ℕ ↦ -H (a n)) atTop (𝓝 0) := by
    simpa using (hlim0.comp ha_lim).neg
  have hlhs_lim : Tendsto (fun n : ℕ ↦ ∫ x in Ioi (a n), H' x) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), H' x)) := by
    simp_rw [← integral_indicator measurableSet_Ioi]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖(Ioi (0 : ℝ)).indicator H' x‖) ?_
      (hH'_int.integrable_indicator measurableSet_Ioi).norm ?_ ?_
    · intro n
      have hcongr : (Ioi (a n)).indicator H' =
          (Ioi (a n)).indicator ((Ioi (0 : ℝ)).indicator H') := _root_.funext fun x ↦ by
        by_cases h1 : a n < x
        · simp [indicator, h1, (ha_pos n).trans h1]
        · simp [indicator, h1]
      rw [hcongr]
      exact (hH'_int.integrable_indicator measurableSet_Ioi).aestronglyMeasurable.indicator
        measurableSet_Ioi
    · intro n
      refine .of_forall fun x ↦ ?_
      by_cases h1 : a n < x
      · simp [indicator, h1, (ha_pos n).trans h1]
      · simp [indicator, h1]
    · refine .of_forall fun x ↦ ?_
      by_cases hx : 0 < x
      · obtain ⟨N, hN⟩ := exists_nat_gt x⁻¹
        have h_ev : ∀ᶠ n in atTop, (Ioi (a n)).indicator H' x = (Ioi (0 : ℝ)).indicator H' x := by
          filter_upwards [eventually_ge_atTop N] with n hn
          have hax : a n < x := by
            have hn1 : x⁻¹ < (n : ℝ) + 1 := by
              linarith [show (N : ℝ) ≤ n from by exact_mod_cast hn]
            simpa [a] using (inv_lt_comm₀ hx (by positivity : 0 < (n : ℝ) + 1)).mp hn1
          simp [indicator, hax, hx]
        exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)
      · have h_ev : ∀ n : ℕ, (Ioi (a n)).indicator H' x = (Ioi (0 : ℝ)).indicator H' x :=
          fun n ↦ by
            have h1 : ¬ a n < x := fun h ↦ hx ((ha_pos n).trans h)
            simp [indicator, h1, hx]
        simpa only [h_ev] using tendsto_const_nhds
  have hlhs_eq : (fun n : ℕ ↦ ∫ x in Ioi (a n), H' x) = fun n : ℕ ↦ -H (a n) :=
    _root_.funext fun n ↦ hftc_a (a n) (ha_pos n)
  exact tendsto_nhds_unique hlhs_lim (hlhs_eq ▸ hrhs_lim)

/-- Automatic vanishing at `0⁺` whenever `H` has integrable derivative `H'` on `(0, 1]` and
`x⁻¹ * H x` is integrable on `(0, 1)`. -/
theorem tendsto_nhdsWithin_zero_of_integrableOn_inv_mul {H H' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (H' x) x)
    (hH'_int : IntegrableOn H' (Set.Ioo 0 1))
    (hinv_int : IntegrableOn (fun x : ℝ ↦ x⁻¹ * H x) (Set.Ioo 0 1)) :
    Tendsto H (𝓝[>] 0) (𝓝 0) := by
  let L : ℝ := H 1 - ∫ t in Set.Ioo (0 : ℝ) 1, H' t
  have hlimL : Tendsto H (𝓝[>] 0) (𝓝 L) := by
    have h_ev : H =ᶠ[𝓝[>] 0] fun x : ℝ ↦ H 1 - ∫ t in x..(1 : ℝ), H' t := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x (hx : x ∈ Set.Ioo 0 1)
      have hint_x1 : IntervalIntegrable H' volume x 1 :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.2.le).mpr
          (hH'_int.mono_set fun _ ht ↦ ⟨hx.1.trans ht.1, ht.2⟩)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := 1)
        (fun t ht ↦ hderiv t (lt_of_lt_of_le hx.1 (Set.uIcc_of_le hx.2.le ▸ ht).1)) hint_x1
      linarith
    have hint_lim : Tendsto (fun x : ℝ ↦ ∫ t in x..(1 : ℝ), H' t) (𝓝[>] 0)
        (𝓝 (∫ t in Set.Ioo (0 : ℝ) 1, H' t)) := by
      have hind_lim : Tendsto (fun x : ℝ ↦ ∫ t in (Set.Ioo (0 : ℝ) 1),
            (Set.Ioo x 1).indicator H' t) (𝓝[>] 0) (𝓝 (∫ t in Set.Ioo (0 : ℝ) 1, H' t)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖H' t‖)
          (Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) fun x _ ↦
            (hH'_int.aestronglyMeasurable.indicator measurableSet_Ioo))
          (.of_forall fun x ↦ .of_forall fun t ↦ norm_indicator_le_norm_self _ _)
          hH'_int.norm ?_
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine .of_forall fun t (ht : t ∈ Set.Ioo (0 : ℝ) 1) ↦ ?_
        have h_ev_t : ∀ᶠ x in 𝓝[>] 0, (Set.Ioo x 1).indicator H' t = H' t := by
          filter_upwards [Ioo_mem_nhdsGT ht.1] with x (hx : x ∈ Set.Ioo 0 t)
          simp [Set.indicator, hx.2, ht.2]
        exact tendsto_const_nhds.congr' (h_ev_t.mono fun _ h ↦ h.symm)
      refine hind_lim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x (hx : x ∈ Set.Ioo 0 1)
      rw [intervalIntegral.integral_of_le hx.2.le, integral_Ioc_eq_integral_Ioo,
        ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1
      ext t
      by_cases htx : x < t
      · by_cases ht1 : t < 1
        · simp [Set.indicator_of_mem, hx.1.trans htx, htx, ht1]
        · simp [Set.indicator_of_notMem, ht1]
      · simp [Set.indicator_of_notMem, htx]
    exact (tendsto_const_nhds.sub hint_lim).congr' h_ev.symm
  suffices hL : L = 0 by simpa [hL] using hlimL
  by_contra hne
  have hpos : 0 < |L| / 2 := half_pos (abs_pos.mpr hne)
  obtain ⟨r, hr, hs_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlimL (|L| / 2) hpos
  set δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (by norm_num)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hint_inv_le : ∀ x ∈ Set.Ioo (0 : ℝ) δ, (|L| / 2) * x⁻¹ ≤ ‖x⁻¹ * H x‖ := fun x hx ↦ by
    have hdist_x : dist x 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hx.2.trans_le (min_le_left _ _ |>.trans (by linarith))
    have hdist := hs_lt hx.1 hdist_x
    rw [Real.dist_eq] at hdist
    have habs : |L| / 2 ≤ |H x| := by
      have h1 := abs_sub_abs_le_abs_sub L (H x)
      rw [abs_sub_comm L (H x)] at h1
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hx.1), mul_comm (|L| / 2)]
    exact mul_le_mul_of_nonneg_left habs (inv_pos.mpr hx.1).le
  have hint_inv_Ioo : IntegrableOn (fun x : ℝ ↦ (|L| / 2) * x⁻¹) (Set.Ioo 0 δ) :=
    (hinv_int.mono_set (Set.Ioo_subset_Ioo_right hδ_lt1.le)).norm.mono'
      ((continuousOn_const.mul
        (continuousOn_inv₀.mono fun x (hx : x ∈ Set.Ioo 0 δ) ↦ hx.1.ne')).aestronglyMeasurable
        measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun x hx ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg hpos.le (inv_pos.mpr hx.1).le)]
        exact hint_inv_le x hx))
  have hint_inv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioo 0 δ) :=
    IntegrableOn.congr_fun (hint_inv_Ioo.const_mul (|L| / 2)⁻¹)
      (fun x _ ↦ by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul])
      measurableSet_Ioo
  have hint_ivl : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ_pos.le).mpr hint_inv
  rw [intervalIntegrable_inv_iff] at hint_ivl
  rcases hint_ivl with h0 | h0
  · exact hδ_pos.ne h0
  · exact h0 Set.left_mem_uIcc

end HalfLineIntegrationByParts

end Papers.arxiv_1703_04942
