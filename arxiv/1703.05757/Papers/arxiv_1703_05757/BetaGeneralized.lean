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

public import Mathlib.RingTheory.Binomial
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import Mathlib.Analysis.Analytic.Binomial

/-!
# The Beta Generalized (BG) Distribution Family and Incomplete Beta Series

Formalization of Section 1 (Equations `(3)`–`(7)` and lines 115, 142) of `arXiv:1703.05757v1`:
Eugene, Lee, and Famoye's Beta Generalized (BG) distribution family (`incompleteBeta`,
`betaGenCDF`, `betaGenPDF`, `betaGenSurvival`, `betaGenHazard`), the Gamma–binomial identity,
and the infinite-series and positive-integer finite-sum representations of the incomplete beta
ratio, together with finite-truncation disproof witnesses for non-integer shape $q = 3/2$.

## Main declarations

* Beta Generalized generator and series (`incompleteBeta`, `betaGenCDF`, `betaGenPDF`,
  `betaGenSurvival`, `betaGenHazard`, `betaGenSeriesTerm`):
  `Papers.«arxiv-1703.05757».regularizedIncompleteBeta_eq_incompleteBeta_div_beta`,
  `Papers.«arxiv-1703.05757».hasDerivAt_betaGenCDF`,
  `Papers.«arxiv-1703.05757».gamma_div_factorial_mul_gamma_eq_choose`,
  `Papers.«arxiv-1703.05757».alt_gamma_div_factorial_mul_gamma_eq_choose`,
  `Papers.«arxiv-1703.05757».hasSum_regularizedIncompleteBeta_series`,
  `Papers.«arxiv-1703.05757».hasSum_betaGenCDF_series`,
  `Papers.«arxiv-1703.05757».regularizedIncompleteBeta_nat_eq_sum`,
  `Papers.«arxiv-1703.05757».betaGenCDF_nat_eq_sum`,
  `Papers.«arxiv-1703.05757».one_sub_rpow_ne_truncated_gamma_sum`,
  `Papers.«arxiv-1703.05757».regularizedIncompleteBeta_ne_truncated_series`.

## Source correspondence

Cited from `BFWED.tex` (`arXiv:1703.05757v1`):
* `\label{3}`–`\label{7}` and lines 115, 142 (BG family and incomplete-beta series, Section 1,
  lines 110–149): `incompleteBeta`, `betaGenCDF`, `betaGenPDF`, `betaGenSurvival`,
  `betaGenHazard`, `alt_gamma_div_factorial_mul_gamma_eq_choose`, `betaGenSeriesTerm`,
  `hasSum_regularizedIncompleteBeta_series`, `hasSum_betaGenCDF_series`, `betaGenCDF_nat_eq_sum`.
-/

public section

noncomputable section

namespace Papers.arxiv_1703_05757

open Filter Function MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal Nat Topology

/-- Unnormalized incomplete beta integral
$B_y(p, q) = \int_0^y u^{p-1} (1 - u)^{q-1}\,\mathrm{d}u$. -/
def incompleteBeta (p q y : ℝ) : ℝ := ∫ u in (0 : ℝ)..y, u ^ (p - 1) * (1 - u) ^ (q - 1)

/-- Definitional expansion of `incompleteBeta`. -/
theorem incompleteBeta_def (p q y : ℝ) :
    incompleteBeta p q y = ∫ u in (0 : ℝ)..y, u ^ (p - 1) * (1 - u) ^ (q - 1) := by rfl

@[simp, grind =] theorem incompleteBeta_zero_right (p q : ℝ) : incompleteBeta p q 0 = 0 := by
  simp [incompleteBeta_def]

@[simp, grind =] theorem incompleteBeta_one_right {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    incompleteBeta p q 1 = beta p q := TauCeti.integral_rpow_mul_one_sub_rpow hp hq

/-- On $y \in [0, 1]$ with $p, q > 0$, `TauCeti.regularizedIncompleteBeta p q y` equals the ratio
`incompleteBeta p q y / beta p q`. -/
theorem regularizedIncompleteBeta_eq_incompleteBeta_div_beta {p q y : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hy : y ∈ Icc 0 1) :
    TauCeti.regularizedIncompleteBeta p q y = incompleteBeta p q y / beta p q :=
  TauCeti.regularizedIncompleteBeta_def_of_mem_Icc hp hq hy

/-- Cumulative distribution function $F_{BG}(x; p, q) = I_{F(x)}(p, q)$ of the Beta Generalized
family applied to a baseline function $F$. -/
def betaGenCDF (F : ℝ → ℝ) (p q x : ℝ) : ℝ := TauCeti.regularizedIncompleteBeta p q (F x)

/-- Definitional expansion of `betaGenCDF`. -/
theorem betaGenCDF_def (F : ℝ → ℝ) (p q x : ℝ) :
    betaGenCDF F p q x = TauCeti.regularizedIncompleteBeta p q (F x) := by rfl

@[simp, grind =] theorem betaGenCDF_of_nonpos {F : ℝ → ℝ} {p q x : ℝ} (hp : p ≠ 0) (hF : F x ≤ 0) :
    betaGenCDF F p q x = 0 := TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos hp q hF

@[simp, grind =] theorem betaGenCDF_of_one_le {F : ℝ → ℝ} {p q x : ℝ} (hp : 0 ≤ p) (hq : 0 < q)
    (hF : 1 ≤ F x) : betaGenCDF F p q x = 1 :=
  TauCeti.regularizedIncompleteBeta_eq_one_of_one_le hp hq hF

/-- Probability density function
$f_{BG}(x; p, q) = \frac{f(x)}{B(p, q)} F(x)^{p-1} (1 - F(x))^{q-1}$ of the BG family. -/
def betaGenPDF (F f : ℝ → ℝ) (p q x : ℝ) : ℝ :=
  f x / beta p q * F x ^ (p - 1) * (1 - F x) ^ (q - 1)

/-- Definitional expansion of `betaGenPDF`. -/
theorem betaGenPDF_def (F f : ℝ → ℝ) (p q x : ℝ) :
    betaGenPDF F f p q x = f x / beta p q * F x ^ (p - 1) * (1 - F x) ^ (q - 1) := by rfl

@[simp, grind =] theorem betaGenPDF_of_f_eq_zero {F f : ℝ → ℝ} {p q x : ℝ} (hf : f x = 0) :
    betaGenPDF F f p q x = 0 := by simp [betaGenPDF_def, hf]

/-- Chain-rule derivative of `betaGenCDF F p q` wherever $p, q > 0$, $F(x) \in (0, 1)$, and $F$ has
derivative $f(x)$. -/
theorem hasDerivAt_betaGenCDF {F f : ℝ → ℝ} {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hF : F x ∈ Ioo 0 1) (hd : HasDerivAt F (f x) x) :
    HasDerivAt (betaGenCDF F p q) (betaGenPDF F f p q x) x := by
  refine ((TauCeti.hasDerivAt_regularizedIncompleteBeta hp hq hF.1 hF.2).comp x hd).congr_deriv ?_
  rw [betaGenPDF_def]; ring

/-- Reliability function $S_{BG}(x; p, q) = 1 - F_{BG}(x; p, q)$ of the Beta Generalized family. -/
def betaGenSurvival (F : ℝ → ℝ) (p q x : ℝ) : ℝ := 1 - betaGenCDF F p q x

/-- Definitional expansion of `betaGenSurvival`. -/
theorem betaGenSurvival_def (F : ℝ → ℝ) (p q x : ℝ) :
    betaGenSurvival F p q x = 1 - betaGenCDF F p q x := by rfl

@[simp, grind =] theorem betaGenSurvival_of_nonpos {F : ℝ → ℝ} {p q x : ℝ} (hp : p ≠ 0)
    (hF : F x ≤ 0) : betaGenSurvival F p q x = 1 := by
  rw [betaGenSurvival_def, betaGenCDF_of_nonpos hp hF, sub_zero]

/-- Failure rate $h_{BG}(x; p, q) = f_{BG}(x; p, q) / S_{BG}(x; p, q)$ of the BG family. -/
def betaGenHazard (F f : ℝ → ℝ) (p q x : ℝ) : ℝ := betaGenPDF F f p q x / betaGenSurvival F p q x

/-- Definitional expansion of `betaGenHazard`. -/
theorem betaGenHazard_def (F f : ℝ → ℝ) (p q x : ℝ) :
    betaGenHazard F f p q x = betaGenPDF F f p q x / betaGenSurvival F p q x := by rfl

@[simp, grind =] theorem betaGenHazard_of_f_eq_zero {F f : ℝ → ℝ} {p q x : ℝ} (hf : f x = 0) :
    betaGenHazard F f p q x = 0 := by rw [betaGenHazard_def, betaGenPDF_of_f_eq_zero hf, zero_div]

private lemma choose_succ_mul (a : ℝ) (i : ℕ) :
    ((i + 1 : ℕ) : ℝ) * Ring.choose a (i + 1) = Ring.choose a i * (a - i) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose a (i + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose a i
  rw [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, descPochhammer_succ_right, smeval_mul, h2,
    nsmul_eq_mul] at h1
  simp only [smeval_sub, smeval_X, smeval_natCast, pow_one, pow_zero, nsmul_one] at h1
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr i.factorial_ne_zero : (i.factorial : ℝ) ≠ 0)
  linear_combination -h1

/-- Universal Gamma–binomial identity: for every real $q > 0$ and every $i \in \mathbb{N}$,
$\Gamma(q) / (i!\,\Gamma(q - i)) = \binom{q - 1}{i}$. When $q$ is a positive integer and $i \ge q$,
both sides evaluate to `0` via $\Gamma(-(i - q)) = 0$ and $\binom{q - 1}{i} = 0$. -/
theorem gamma_div_factorial_mul_gamma_eq_choose {q : ℝ} (hq : 0 < q) (i : ℕ) :
    Real.Gamma q / ((i.factorial : ℝ) * Real.Gamma (q - i)) = Ring.choose (q - 1) i := by
  by_cases hneg : ∃ m : ℕ, q - (i : ℝ) = -(m : ℝ)
  · rcases hneg with ⟨m, hm⟩
    have hmi : m < i := by
      by_contra! him; linarith [show (i : ℝ) ≤ m from Nat.cast_le.mpr him]
    have hq_nat : q = ((i - m : ℕ) : ℝ) := by rw [Nat.cast_sub hmi.le]; linarith
    have hpos : 1 ≤ i - m := Nat.succ_le_of_lt (Nat.sub_pos_of_lt hmi)
    have hq1 : q - 1 = ((i - m - 1 : ℕ) : ℝ) := by rw [hq_nat, Nat.cast_sub hpos, Nat.cast_one]
    rw [hm, Real.Gamma_neg_nat_eq_zero, mul_zero, div_zero, hq1, Ring.choose_natCast,
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · revert hneg
    induction i with
    | zero =>
      intro _; simp [(Real.Gamma_pos_of_pos hq).ne']
    | succ i ih =>
      intro hneg
      push Not at hneg
      have hneg_i : ¬∃ m : ℕ, q - (i : ℝ) = -(m : ℝ) := by
        rintro ⟨m, hm⟩; refine hneg (m + 1) ?_; push_cast; linarith
      have ih_val := ih hneg_i
      have hqi1_ne : q - ((i + 1 : ℕ) : ℝ) ≠ 0 := by simpa using hneg 0
      have hG1_ne : Real.Gamma (q - ((i + 1 : ℕ) : ℝ)) ≠ 0 := Real.Gamma_ne_zero hneg
      have hGi_eq : Real.Gamma (q - (i : ℝ)) =
          (q - ((i + 1 : ℕ) : ℝ)) * Real.Gamma (q - ((i + 1 : ℕ) : ℝ)) := by
        have hshift : q - (i : ℝ) = q - ((i + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hshift, Real.Gamma_add_one hqi1_ne]
      have hrec := choose_succ_mul (q - 1) i
      have hsub : q - 1 - (i : ℝ) = q - ((i + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hsub, ← ih_val] at hrec
      have hi1_ne : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfi_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
      have hchoose : Ring.choose (q - 1) (i + 1) =
          Real.Gamma q / ((i.factorial : ℝ) * Real.Gamma (q - (i : ℝ))) *
            (q - ((i + 1 : ℕ) : ℝ)) / ((i + 1 : ℕ) : ℝ) := by
        rw [eq_div_iff hi1_ne]; linear_combination hrec
      rw [hchoose, hGi_eq, Nat.factorial_succ, Nat.cast_mul]
      field_simp [hi1_ne, hfi_ne, hqi1_ne, hG1_ne]

/-- Alternating Gamma–binomial identity $(-1)^i \Gamma(q) / (i!\,\Gamma(q - i)) =
(-1)^i \binom{q - 1}{i}$ valid for every real $q > 0$ and $i \in \mathbb{N}$. -/
theorem alt_gamma_div_factorial_mul_gamma_eq_choose {q : ℝ} (hq : 0 < q) (i : ℕ) :
    (-1 : ℝ) ^ i * Real.Gamma q / ((i.factorial : ℝ) * Real.Gamma (q - i)) =
      (-1 : ℝ) ^ i * Ring.choose (q - 1) i := by
  rw [mul_div_assoc, gamma_div_factorial_mul_gamma_eq_choose hq i]

/-- Individual $i$-th series term $(-1)^i y^{p+i} / (i!\,(p + i)\,\Gamma(q - i))$ of the incomplete
beta expansion. -/
def betaGenSeriesTerm (y p q : ℝ) (i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * y ^ (p + i) / ((i.factorial : ℝ) * (p + i) * Real.Gamma (q - i))

/-- Definitional expansion of `betaGenSeriesTerm`. -/
theorem betaGenSeriesTerm_def (y p q : ℝ) (i : ℕ) :
    betaGenSeriesTerm y p q i =
      (-1 : ℝ) ^ i * y ^ (p + i) / ((i.factorial : ℝ) * (p + i) * Real.Gamma (q - i)) := by rfl

@[simp, grind =]
theorem betaGenSeriesTerm_zero_left {p q : ℝ} (hp : 0 < p) (i : ℕ) :
    betaGenSeriesTerm 0 p q i = 0 := by
  have hpi : 0 < p + (i : ℝ) := by positivity
  simp [betaGenSeriesTerm_def, Real.zero_rpow hpi.ne']

@[simp, grind =]
theorem betaGenSeriesTerm_of_le {y p : ℝ} {q i : ℕ} (hqi : q ≤ i) :
    betaGenSeriesTerm y p (q : ℝ) i = 0 := by
  have hsub : (q : ℝ) - (i : ℝ) = -((i - q : ℕ) : ℝ) := by rw [Nat.cast_sub hqi]; ring
  rw [betaGenSeriesTerm_def, hsub, Real.Gamma_neg_nat_eq_zero, mul_zero, div_zero]

private lemma hasSum_one_sub_rpow_binomial {a u : ℝ} (hu : |u| < 1) :
    HasSum (fun i : ℕ ↦ (-1 : ℝ) ^ i * Ring.choose a i * u ^ i) ((1 - u) ^ a) := by
  have hmem : (-u : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_neg,
      ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hu
  have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum hmem
  have h0u : (1 : ℝ) + ((0 : ℝ) + -u) = 1 - u := by ring
  rw [h0u] at hs
  simp only [binomialSeries_apply, smul_eq_mul] at hs
  refine hs.congr_fun fun i ↦ ?_
  simp only [List.ofFn_const, List.prod_replicate]
  rw [neg_eq_neg_one_mul, mul_pow]; ring

private lemma summable_abs_choose_mul_pow (a : ℝ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Summable (fun i : ℕ ↦ |Ring.choose a i| * y ^ i) := by
  let r' : NNReal := ⟨y, hy0⟩
  have hr' : (r' : ℝ≥0∞) < (binomialSeries ℝ a).radius :=
    (ENNReal.coe_lt_one_iff.mpr hy1).trans_le binomialSeries_radius_ge_one
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
    ((binomialSeries ℝ a).summable_norm_mul_pow hr')
  have h1 : |Ring.choose a i| = ‖binomialSeries ℝ a i (fun _ ↦ (1 : ℝ))‖ := by
    simp [binomialSeries]
  rw [h1]
  have hle := (binomialSeries ℝ a i).le_opNorm (fun _ ↦ (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one, norm_one] at hle
  exact mul_le_mul_of_nonneg_right hle (pow_nonneg hy0 i)

/-- Convergent infinite-series representation of `TauCeti.regularizedIncompleteBeta p q y` for all
real $p > 0$, $q > 0$, and $y \in [0, 1)$. -/
theorem hasSum_regularizedIncompleteBeta_series {p q y : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hy : y ∈ Ico 0 1) :
    HasSum (fun i ↦ (Real.Gamma (p + q) / Real.Gamma p) * betaGenSeriesTerm y p q i)
      (TauCeti.regularizedIncompleteBeta p q y) := by
  rcases hy.1.eq_or_lt with rfl | hy0
  · rw [TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos hp.ne' q le_rfl]
    simp [betaGenSeriesTerm_zero_left hp]
  have hy1 : y < 1 := hy.2
  rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc hp hq ⟨hy0.le, hy1.le⟩]
  let F : ℕ → ℝ → ℝ := fun i u ↦ u ^ (p - 1) * ((-1 : ℝ) ^ i * Ring.choose (q - 1) i * u ^ i)
  let bound : ℕ → ℝ → ℝ := fun i u ↦ |Ring.choose (q - 1) i| * y ^ i * u ^ (p - 1)
  have hsum_abs := summable_abs_choose_mul_pow (q - 1) hy0.le hy1
  have hdom : HasSum (fun i ↦ ∫ u in (0 : ℝ)..y, F i u)
      (∫ u in (0 : ℝ)..y, u ^ (p - 1) * (1 - u) ^ (q - 1)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence bound
      (fun i ↦ (by fun_prop : Measurable (F i)).aestronglyMeasurable) ?_
      (ae_of_all _ fun u _ ↦ hsum_abs.mul_right (u ^ (p - 1))) ?_ ?_
    · intro i; refine ae_of_all _ fun u hu ↦ ?_
      rw [uIoc_of_le hy0.le] at hu
      have hu0 : 0 ≤ u := hu.1.le
      have hpow : u ^ i ≤ y ^ i := pow_le_pow_left₀ hu0 hu.2 i
      have hurpow : 0 ≤ u ^ (p - 1) := Real.rpow_nonneg hu0 _
      calc ‖F i u‖ = |Ring.choose (q - 1) i| * u ^ i * u ^ (p - 1) := by
            simp only [F, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg hu0, abs_of_nonneg hurpow]; ring
        _ ≤ |Ring.choose (q - 1) i| * y ^ i * u ^ (p - 1) := by gcongr
    · simp_rw [bound, tsum_mul_right]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul _
    · refine ae_of_all _ fun u hu ↦ ?_
      rw [uIoc_of_le hy0.le] at hu
      have habs : |u| < 1 := by rw [abs_of_pos hu.1]; exact hu.2.trans_lt hy1
      exact (hasSum_one_sub_rpow_binomial habs).mul_left (u ^ (p - 1))
  refine (hdom.div_const (beta p q)).congr_fun fun i ↦ ?_
  have hint_i : ∫ u in (0 : ℝ)..y, F i u =
      ((-1 : ℝ) ^ i * Ring.choose (q - 1) i) * (y ^ (p + i) / (p + i)) := by
    have hcongr : ∫ u in (0 : ℝ)..y, F i u =
        ((-1 : ℝ) ^ i * Ring.choose (q - 1) i) * ∫ u in (0 : ℝ)..y, u ^ (p + (i : ℝ) - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
      rw [uIoc_of_le hy0.le] at hu
      have hpow_eq : u ^ (p - 1) * u ^ i = u ^ (p + (i : ℝ) - 1) := by
        rw [← Real.rpow_natCast u i, ← Real.rpow_add hu.1]; congr 1; ring
      dsimp only [F]
      linear_combination ((-1 : ℝ) ^ i * Ring.choose (q - 1) i) * hpow_eq
    have hpi : 0 < p + (i : ℝ) := by positivity
    rw [hcongr, integral_rpow (Or.inl (by linarith : -1 < p + (i : ℝ) - 1)), sub_add_cancel,
      Real.zero_rpow hpi.ne', sub_zero]
  rw [hint_i, ← alt_gamma_div_factorial_mul_gamma_eq_choose hq i, ProbabilityTheory.beta,
    betaGenSeriesTerm_def]
  have hGp := (Real.Gamma_pos_of_pos hp).ne'
  have hGq := (Real.Gamma_pos_of_pos hq).ne'
  have hGpq := (Real.Gamma_pos_of_pos (add_pos hp hq)).ne'
  have hpi : p + (i : ℝ) ≠ 0 := by positivity
  have hfi : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  by_cases hGqi : Real.Gamma (q - (i : ℝ)) = 0
  · simp [hGqi]
  · field_simp [hGp, hGq, hGpq, hpi, hfi, hGqi]

/-- Convergent infinite-series representation of `betaGenCDF F p q x` whenever $p, q > 0$ and
$F(x) \in [0, 1)$. -/
theorem hasSum_betaGenCDF_series {F : ℝ → ℝ} {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hF : F x ∈ Ico 0 1) :
    HasSum (fun i ↦ (Real.Gamma (p + q) / Real.Gamma p) * betaGenSeriesTerm (F x) p q i)
      (betaGenCDF F p q x) :=
  hasSum_regularizedIncompleteBeta_series hp hq hF

/-- For positive integer second shape $q \ge 1$ and $p > 0$, `TauCeti.regularizedIncompleteBeta`
equals the finite sum of length $q$ across the entire closed unit interval $y \in [0, 1]$. -/
theorem regularizedIncompleteBeta_nat_eq_sum {p y : ℝ} {q : ℕ} (hp : 0 < p) (hq : 1 ≤ q)
    (hy : y ∈ Icc 0 1) :
    TauCeti.regularizedIncompleteBeta p q y =
      (Real.Gamma (p + q) / Real.Gamma p) * ∑ i ∈ Finset.range q, betaGenSeriesTerm y p q i := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hIco : ∀ z ∈ Ico (0 : ℝ) 1, TauCeti.regularizedIncompleteBeta p q z =
      (Real.Gamma (p + q) / Real.Gamma p) * ∑ i ∈ Finset.range q, betaGenSeriesTerm z p q i := by
    intro z hz
    refine (hasSum_regularizedIncompleteBeta_series hp hq_pos hz).unique ?_
    rw [Finset.mul_sum]
    refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    rw [betaGenSeriesTerm_of_le hi, mul_zero]
  rcases hy.2.lt_or_eq with hy1 | rfl
  · exact hIco y ⟨hy.1, hy1⟩
  · have hcont1 : Continuous (TauCeti.regularizedIncompleteBeta p q) :=
      TauCeti.continuous_regularizedIncompleteBeta hp.ne' q
    have hsum_cont : ∀ n : ℕ, Continuous fun z : ℝ ↦
        ∑ i ∈ Finset.range n, betaGenSeriesTerm z p q i := by
      intro n
      induction n with
      | zero => simpa using continuous_const
      | succ k ih =>
        simp only [Finset.sum_range_succ, betaGenSeriesTerm_def]
        exact ih.add
          ((continuous_const.mul (Real.continuous_rpow_const (by positivity))).div_const _)
    have hcont2 : Continuous fun z : ℝ ↦
        (Real.Gamma (p + q) / Real.Gamma p) * ∑ i ∈ Finset.range q, betaGenSeriesTerm z p q i :=
      continuous_const.mul (hsum_cont q)
    have hev : (fun z ↦ (Real.Gamma (p + q) / Real.Gamma p) *
        ∑ i ∈ Finset.range q, betaGenSeriesTerm z p q i) =ᶠ[𝓝[<] (1 : ℝ)]
        TauCeti.regularizedIncompleteBeta p q := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz using (hIco z ⟨hz.1.le, hz.2⟩).symm
    exact tendsto_nhds_unique hcont1.continuousWithinAt
      (Tendsto.congr' hev hcont2.continuousWithinAt)

/-- Finite-sum representation of `betaGenCDF F p q x` for positive integer $q \ge 1$, $p > 0$, and
$F(x) \in [0, 1]$. -/
theorem betaGenCDF_nat_eq_sum {F : ℝ → ℝ} {p x : ℝ} {q : ℕ} (hp : 0 < p) (hq : 1 ≤ q)
    (hF : F x ∈ Icc 0 1) :
    betaGenCDF F p q x =
      (Real.Gamma (p + q) / Real.Gamma p) * ∑ i ∈ Finset.range q, betaGenSeriesTerm (F x) p q i :=
  regularizedIncompleteBeta_nat_eq_sum hp hq hF

private lemma natFloor_three_halves : ⌊(3 / 2 : ℝ)⌋₊ = 1 := by
  rw [Nat.floor_eq_iff (by norm_num)]; norm_num

/-- Statement-discrepancy witness for the truncated binomial sum at non-integer $q = 3 / 2 > 0$
and $u = 1 / 2$ ($|u| < 1$). -/
theorem one_sub_rpow_ne_truncated_gamma_sum :
    (1 - (1 / 2 : ℝ)) ^ ((3 / 2 : ℝ) - 1) ≠
      ∑ i ∈ Finset.range ⌊(3 / 2 : ℝ)⌋₊,
        (-1 : ℝ) ^ i * Real.Gamma (3 / 2) / ((i.factorial : ℝ) * Real.Gamma ((3 / 2 : ℝ) - i)) *
          (1 / 2 : ℝ) ^ i := by
  rw [natFloor_three_halves, Finset.sum_range_one]
  have hG : Real.Gamma (3 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hrhs : (-1 : ℝ) ^ 0 * Real.Gamma (3 / 2) /
      (((0 : ℕ).factorial : ℝ) * Real.Gamma ((3 / 2 : ℝ) - (0 : ℕ))) * (1 / 2 : ℝ) ^ 0 = 1 := by
    simp [hG]
  rw [hrhs]
  exact (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)).ne

/-- Statement-discrepancy witness for the truncated incomplete-beta series at $p = 1$,
$q = 3 / 2$, $y = 1 / 2$. -/
theorem regularizedIncompleteBeta_ne_truncated_series :
    TauCeti.regularizedIncompleteBeta 1 (3 / 2) (1 / 2) ≠
      (Real.Gamma (1 + 3 / 2) / Real.Gamma 1) *
        ∑ i ∈ Finset.range ⌊(3 / 2 : ℝ)⌋₊, betaGenSeriesTerm (1 / 2) 1 (3 / 2) i := by
  rw [TauCeti.regularizedIncompleteBeta_one_left (by norm_num) (by norm_num) (by norm_num),
    natFloor_three_halves, Finset.sum_range_one, betaGenSeriesTerm_def]
  have hG : Real.Gamma (3 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG5 : Real.Gamma (1 + (3 / 2 : ℝ)) = (3 / 2 : ℝ) * Real.Gamma (3 / 2) := by
    rw [add_comm, Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  rw [hG5, Real.Gamma_one]
  simp only [pow_zero, Nat.cast_zero, add_zero, Real.rpow_one, Nat.factorial_zero, Nat.cast_one,
    mul_one, one_mul, sub_zero, div_one]
  have hrhs : (3 / 2 : ℝ) * Real.Gamma (3 / 2) * (1 / 2 / Real.Gamma (3 / 2)) = 3 / 4 := by
    field_simp [hG]; ring
  rw [hrhs]
  intro heq
  have hsq : ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = (1 / 4 : ℝ) ^ (2 : ℕ) :=
    congrArg (fun t : ℝ ↦ t ^ (2 : ℕ)) (by linarith : (1 / 2 : ℝ) ^ (3 / 2 : ℝ) = 1 / 4)
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)] at hsq
  norm_num at hsq

end Papers.arxiv_1703_05757
