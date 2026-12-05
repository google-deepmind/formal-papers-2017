/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Kowalenko, "Generalized Cosecant
   Numbers and the Hurwitz Zeta Function", arXiv:1702.04090 (submitted 2017-02-14, updated
   2018-08-09), https://arxiv.org/abs/1702.04090. Original paper copyright (c) 2017 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_1702_04090.CentralCosecant
public import Papers.arxiv_1702_04090.SymmetricSumsLowOrder

import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic.NormNum

/-!
# Hurwitz Zeta Values, Generalized Harmonic Numbers, and Cosecant Ratios

This module formalizes Section 4 (Eqs. (45)–(50)) of Victor Kowalenko, *Generalized Cosecant
Numbers and the Hurwitz Zeta Function* (`arXiv:1702.04090`, submitted 2017-02-14, updated
2018-08-09), expressing even-integer Hurwitz zeta differences $\zeta(2m) - \zeta(2m, v)$ and
generalized harmonic numbers $H_{v-1, 2m} = \sum_{k=1}^{v-1} k^{-2m}$ in terms of ratios
$c_{2v, v-\ell} / c_{2v, v-1}$, and deriving the corresponding $v \to \infty$ Riemann zeta limits,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1702_04090.riemannZeta_six`,
  `Papers.arxiv_1702_04090.riemannZeta_eight`,
  `Papers.arxiv_1702_04090.riemannZeta_ten`: exact evaluations $\zeta(6) = \pi^6 / 945$,
  $\zeta(8) = \pi^8 / 9450$, $\zeta(10) = \pi^{10} / 93555$.
- `Papers.arxiv_1702_04090.genHarmonic_two_mul_eq_zeta_sub`,
  `Papers.arxiv_1702_04090.tendsto_hurwitzZetaShift_nat_atTop`: link between
  `Harmonic.genHarmonic (v - 1) (2 * m)`, `riemannZeta (2 * m)`, and `hurwitzZetaShift (2 * m) v`,
  together with $\lim_{v \to \infty} \zeta(k, v) = 0$ for $k \ge 2$.
- `Papers.arxiv_1702_04090.genCosecant_sub_div_central_eq_quadEsymm`: ratio identity relating
  $c_{2v, v-\ell} / c_{2v, v-1}$ to $s(v, v - \ell) / \Gamma(v)^2$ for $1 \le \ell \le v$.
- `Papers.arxiv_1702_04090.quadEsymm_sub_six`: explicit Hurwitz-zeta expansion of $s(v, v - 6)$
  for $v \ge 6$.
- `Papers.arxiv_1702_04090.hurwitzZeta_two_eq_cosecant_ratio`,
  `Papers.arxiv_1702_04090.hurwitzZeta_four_eq_cosecant_ratio`,
  `Papers.arxiv_1702_04090.hurwitzZeta_six_eq_cosecant_ratio`,
  `Papers.arxiv_1702_04090.hurwitzZeta_eight_eq_cosecant_ratio`,
  `Papers.arxiv_1702_04090.hurwitzZeta_ten_eq_cosecant_ratio`: Eqs. (45)–(49) in both `ℝ` (with
  `Harmonic.genHarmonic` and $\pi^{2m}$) and `ℂ` (with
  `riemannZeta (2 * m) - hurwitzZetaShift (2 * m) v`).
- `Papers.arxiv_1702_04090.tendsto_cosecant_ratio_two_atTop`,
  `Papers.arxiv_1702_04090.tendsto_cosecant_ratio_four_atTop`,
  `Papers.arxiv_1702_04090.tendsto_cosecant_ratio_six_atTop`,
  `Papers.arxiv_1702_04090.tendsto_cosecant_ratio_eight_atTop`,
  `Papers.arxiv_1702_04090.tendsto_cosecant_ratio_ten_atTop`: Eq. (50) for $\zeta(4) = \pi^4 / 90$
  and the analogous $\zeta(2), \zeta(6), \zeta(8), \zeta(10)$ limits.
- `Papers.arxiv_1702_04090.wolstenholme_two`,
  `Papers.arxiv_1702_04090.wolstenholme_three`,
  `Papers.arxiv_1702_04090.hurwitzZeta_cosecant_joint_sanity`: concrete rational verifications for
  `Harmonic.genHarmonic` and joint intended-domain check at $v = 6$.

## Source correspondence

Compiled manuscript `main.tex` (Section 4, lines 670–722):
- Eq. (45): `hurwitzZeta_two_eq_cosecant_ratio`, `complex_hurwitzZeta_two_eq_cosecant_ratio`.
- Eq. (46): `hurwitzZeta_four_eq_cosecant_ratio`, `complex_hurwitzZeta_four_eq_cosecant_ratio`.
- Eq. (47): `hurwitzZeta_six_eq_cosecant_ratio`, `complex_hurwitzZeta_six_eq_cosecant_ratio`.
- Eq. (48): `hurwitzZeta_eight_eq_cosecant_ratio`, `complex_hurwitzZeta_eight_eq_cosecant_ratio`.
- Eq. (49): `hurwitzZeta_ten_eq_cosecant_ratio`, `complex_hurwitzZeta_ten_eq_cosecant_ratio`.
- Eq. (50): `tendsto_cosecant_ratio_four_atTop` (and `two`, `six`, `eight`, `ten`).
- Generalized harmonic / Wolstenholme numbers: `genHarmonic_two_mul_eq_zeta_sub`,
  `wolstenholme_two`, `wolstenholme_three`.

## Implementation notes

Prose on lines 674 and 703 of `main.tex` states $v > 2, 3, \dots$, while Eqs. (45)–(49) already
hold from the sharp thresholds $v \ge 2, 3, 4, 5, 6$ respectively; all theorems below are proved
under these sharp thresholds $v \ge \ell$.
-/

@[expose] public section

namespace Papers.arxiv_1702_04090

open Filter Topology

/-! ### 1. Exact Riemann Zeta Evaluations $\zeta(6), \zeta(8), \zeta(10)$ -/

private lemma bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  have h := sum_bernoulli 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide : 1 < 3),
    show (5 : ℕ) ≠ 1 by decide, ↓reduceIte] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four_eq,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide : 1 < 3),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide : 1 < 5),
    show (7 : ℕ) ≠ 1 by decide, ↓reduceIte] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_eight_eq : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four_eq, bernoulli_six_eq,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide : 1 < 3),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide : 1 < 5),
    bernoulli_eq_zero_of_odd (by decide : Odd 7) (by decide : 1 < 7),
    show (9 : ℕ) ≠ 1 by decide, ↓reduceIte] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_ten_eq : bernoulli 10 = 5 / 66 := by
  have h := sum_bernoulli 11
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four_eq, bernoulli_six_eq,
    bernoulli_eight_eq,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide : 1 < 3),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide : 1 < 5),
    bernoulli_eq_zero_of_odd (by decide : Odd 7) (by decide : 1 < 7),
    bernoulli_eq_zero_of_odd (by decide : Odd 9) (by decide : 1 < 9),
    show (11 : ℕ) ≠ 1 by decide, ↓reduceIte] at h
  norm_num [Nat.choose] at h
  linarith

/-- Exact evaluation $\zeta(6) = \pi^6 / 945$. -/
theorem riemannZeta_six : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by decide)
  norm_num [Nat.factorial, bernoulli_six_eq] at h ⊢
  rw [h]; ring

/-- Exact evaluation $\zeta(8) = \pi^8 / 9450$. -/
theorem riemannZeta_eight : riemannZeta 8 = (Real.pi : ℂ) ^ 8 / 9450 := by
  have h := riemannZeta_two_mul_nat (k := 4) (by decide)
  norm_num [Nat.factorial, bernoulli_eight_eq] at h ⊢
  rw [h]; ring

/-- Exact evaluation $\zeta(10) = \pi^{10} / 93555$. -/
theorem riemannZeta_ten : riemannZeta 10 = (Real.pi : ℂ) ^ 10 / 93555 := by
  have h := riemannZeta_two_mul_nat (k := 5) (by decide)
  norm_num [Nat.factorial, bernoulli_ten_eq] at h ⊢
  rw [h]; ring

/-! ### 2. Generalized Harmonic Numbers, Hurwitz Zeta Shift, and $\zeta(k, v) \to 0$ -/

/-- Exact bridge between generalized harmonic numbers `Harmonic.genHarmonic (v - 1) (2 * m)`,
the partial sum $\sum_{k=1}^{v-1} k^{-2m}$, and `riemannZeta (2 * m) - hurwitzZetaShift (2 * m) v`
for all $1 \le v$ and $m \in \mathbb{N}$. -/
theorem genHarmonic_two_mul_eq_zeta_sub {v : ℕ} (hv : 1 ≤ v) (m : ℕ) :
    ((Harmonic.genHarmonic (v - 1) (2 * m : ℕ) : ℝ) : ℂ) =
      riemannZeta ((2 * m : ℕ) : ℂ) - hurwitzZetaShift ((2 * m : ℕ) : ℂ) (v : ℝ) := by
  rw [Harmonic.genHarmonic_natCast]
  have hz := invEvenPowSum_eq_zeta_sub hv m
  rw [invEvenPowSum_def] at hz
  push_cast at hz ⊢
  exact hz

/-- Real-valued bridge between `Harmonic.genHarmonic (v - 1) (2 * m)` and the real part of
`riemannZeta (2 * m) - hurwitzZetaShift (2 * m) v` for $1 \le v$. -/
theorem genHarmonic_two_mul_eq_re_zeta_sub {v : ℕ} (hv : 1 ≤ v) (m : ℕ) :
    Harmonic.genHarmonic (v - 1) (2 * m : ℕ) =
      (riemannZeta ((2 * m : ℕ) : ℂ)).re -
        (hurwitzZetaShift ((2 * m : ℕ) : ℂ) (v : ℝ)).re := by
  have h := congrArg Complex.re (genHarmonic_two_mul_eq_zeta_sub hv m)
  simpa using h

/-- For every integer $k \ge 2$, the shifted Hurwitz zeta function satisfies
$\lim_{v \to \infty} \zeta(k, v) = 0$. -/
theorem tendsto_hurwitzZetaShift_nat_atTop {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun v : ℕ ↦ hurwitzZetaShift (k : ℂ) (v : ℝ)) atTop (𝓝 0) := by
  have hk_re : (1 : ℝ) < ((k : ℂ)).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < k)
  have hsum : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) : ℂ) ^ (k : ℂ)) (riemannZeta (k : ℂ)) := by
    simpa [hurwitzZetaShift_one] using hasSum_hurwitzZetaShift_of_one_lt_re zero_lt_one hk_re
  have ht_range : Tendsto (fun v : ℕ ↦ ∑ n ∈ Finset.range v, 1 / ((n + 1 : ℝ) : ℂ) ^ (k : ℂ))
      atTop (𝓝 (riemannZeta (k : ℂ))) := hsum.tendsto_sum_nat
  have ht_sub : Tendsto (fun v : ℕ ↦ ∑ n ∈ Finset.range (v - 1), 1 / ((n + 1 : ℝ) : ℂ) ^ (k : ℂ))
      atTop (𝓝 (riemannZeta (k : ℂ))) :=
    ht_range.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun v hv ↦ by omega⟩)
  have hev : ∀ᶠ v : ℕ in atTop,
      riemannZeta (k : ℂ) - hurwitzZetaShift (k : ℂ) (v : ℝ) =
        ∑ n ∈ Finset.range (v - 1), 1 / ((n + 1 : ℝ) : ℂ) ^ (k : ℂ) := by
    filter_upwards [eventually_ge_atTop 1] with v hv
    rw [riemannZeta_sub_hurwitzZetaShift_nat hv]
    refine Finset.sum_bij (s := Finset.Ico 1 v) (t := Finset.range (v - 1))
        (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
    · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
    · intro n hn; rw [Finset.mem_range] at hn
      exact ⟨n + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Ico] at hj
      have hj1 : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
        rw [Nat.cast_sub hj.1]; push_cast; ring
      rw [hj1, Complex.ofReal_natCast, Complex.cpow_natCast]
  have hdiff : Tendsto (fun v : ℕ ↦ riemannZeta (k : ℂ) - hurwitzZetaShift (k : ℂ) (v : ℝ))
      atTop (𝓝 (riemannZeta (k : ℂ))) := ht_sub.congr' (hev.mono fun _ h ↦ h.symm)
  have hsub := tendsto_const_nhds (x := riemannZeta (k : ℂ)) |>.sub hdiff
  simpa using hsub

/-! ### 3. Cosecant Ratio to Quadratic Symmetric Polynomials & $s(v, v - 6)$ -/

private lemma gamma_nat_ne_zero {v : ℕ} (hv : 1 ≤ v) : Complex.Gamma (v : ℂ) ≠ 0 := by
  have hvC : (v : ℂ) = ((v - 1 : ℕ) : ℂ) + 1 := by
    rw [Nat.cast_sub hv]; push_cast; ring
  rw [hvC, Complex.Gamma_nat_eq_factorial]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

/-- Exact ratio relating $c_{2v, v-\ell} / c_{2v, v-1}$ to $s(v, v-\ell) / \Gamma(v)^2$
for all $1 \le \ell \le v$:
$$\frac{c_{2v, v-\ell}}{c_{2v, v-1}} =
  \frac{(2\ell - 1)!}{4^{\ell - 1}}\, \frac{s(v, v - \ell)}{\Gamma(v)^2}.$$ -/
theorem genCosecant_sub_div_central_eq_quadEsymm {v ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓv : ℓ ≤ v) :
    (genCosecant (2 * (v : ℚ)) (v - ℓ) : ℂ) / (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ) =
      (((Nat.factorial (2 * ℓ - 1) : ℕ) : ℂ) / (4 : ℂ) ^ (ℓ - 1)) *
        ((quadEsymm v (v - ℓ) : ℂ) / Complex.Gamma (v : ℂ) ^ 2) := by
  have hv1 : 1 ≤ v := hℓ1.trans hℓv
  have hnum := genCosecant_two_mul_eq_complex_gamma_quadEsymm (v := v) (i := v - ℓ) (by omega)
  have hden := genCosecant_two_mul_eq_complex_gamma_quadEsymm (v := v) (i := v - 1) (by omega)
  have hq1 : (quadEsymm v (v - 1) : ℂ) = Complex.Gamma (v : ℂ) ^ 2 := by
    have hR := congrArg ((↑) : ℝ → ℂ) (quadEsymm_sub_one hv1)
    have hgam : ((Real.Gamma (v : ℝ) : ℂ)) = Complex.Gamma (v : ℂ) := by
      simpa using (Complex.Gamma_ofReal (v : ℝ)).symm
    simpa [hgam] using hR
  have hmap : ∀ i : ℕ, genCosecant (2 * (v : ℂ)) i = (genCosecant (2 * (v : ℚ)) i : ℂ) :=
    fun i ↦ by rw [Rat.cast_natCast]
  rw [← hmap (v - ℓ), ← hmap (v - 1), hnum, hden, hq1]
  have h2l : 2 * (v : ℂ) - 2 * ((v - ℓ : ℕ) : ℂ) = ((2 * ℓ - 1 : ℕ) : ℂ) + 1 := by
    rw [Nat.cast_sub hℓv, Nat.cast_sub (by omega : 1 ≤ 2 * ℓ)]; push_cast; ring
  have h21 : 2 * (v : ℂ) - 2 * ((v - 1 : ℕ) : ℂ) = 2 := by
    rw [Nat.cast_sub hv1]; push_cast; ring
  rw [h2l, h21, Complex.Gamma_nat_eq_factorial, show Complex.Gamma 2 = 1 by simp]
  have hgam_v_ne : Complex.Gamma (v : ℂ) ≠ 0 := gamma_nat_ne_zero hv1
  have hgam_2v_ne : Complex.Gamma (2 * (v : ℂ)) ≠ 0 := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using gamma_nat_ne_zero (by omega : 1 ≤ 2 * v)
  have hpow : (2 : ℂ) ^ (2 * (v - 1)) = (2 : ℂ) ^ (2 * (v - ℓ)) * (4 : ℂ) ^ (ℓ - 1) := by
    have heq : 2 * (v - 1) = 2 * (v - ℓ) + 2 * (ℓ - 1) := by omega
    rw [heq, pow_add, show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [hpow]
  have h2vl_ne : (2 : ℂ) ^ (2 * (v - ℓ)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h4l_ne : (4 : ℂ) ^ (ℓ - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hgam_v_ne, hgam_2v_ne, h2vl_ne, h4l_ne]

private lemma invEvenPowSum_eq_zeta_sub_ofNat {v : ℕ} (hv1 : 1 ≤ v) (r : ℕ) :
    ((invEvenPowSum v r : ℚ) : ℂ) =
      riemannZeta ((2 * r : ℕ) : ℂ) - hurwitzZetaShift ((2 * r : ℕ) : ℂ) (v : ℝ) := by
  have hz := invEvenPowSum_eq_zeta_sub hv1 r
  simpa [Nat.cast_mul, Nat.cast_ofNat] using hz

private lemma gamma_nat_sq_cast {v : ℕ} (hv1 : 1 ≤ v) :
    ((v - 1).factorial : ℂ) ^ 2 = Complex.Gamma (v : ℂ) ^ 2 := by
  have hvC : (v : ℂ) = ((v - 1 : ℕ) : ℂ) + 1 := by
    rw [Nat.cast_sub hv1]; push_cast; ring
  rw [hvC, Complex.Gamma_nat_eq_factorial]

private lemma partitionMultFinset_five_eq :
    partitionMultFinset 5 =
      {![5, 0, 0, 0, 0], ![3, 1, 0, 0, 0], ![2, 0, 1, 0, 0], ![1, 2, 0, 0, 0],
       ![1, 0, 0, 1, 0], ![0, 1, 1, 0, 0], ![0, 0, 0, 0, 1]} := by
  ext m
  simp only [mem_partitionMultFinset_iff_sum, Fin.sum_univ_five, Fin.isValue, Finset.mem_insert,
    Finset.mem_singleton]
  have hm_iff : ∀ a b c d e : ℕ, m = ![a, b, c, d, e] ↔
      m 0 = a ∧ m 1 = b ∧ m 2 = c ∧ m 3 = d ∧ m 4 = e := fun a b c d e ↦
    ⟨by rintro rfl; simp, fun ⟨h0, h1, h2, h3, h4⟩ ↦ by ext i; fin_cases i <;> assumption⟩
  rw [hm_iff 5 0 0 0 0, hm_iff 3 1 0 0 0, hm_iff 2 0 1 0 0, hm_iff 1 2 0 0 0,
    hm_iff 1 0 0 1 0, hm_iff 0 1 1 0 0, hm_iff 0 0 0 0 1]
  change (0 + 1) * m 0 + (1 + 1) * m 1 + (2 + 1) * m 2 + (3 + 1) * m 3 + (4 + 1) * m 4 = 5 ↔ _
  constructor
  · intro h
    have hsum : m 0 + 2 * m 1 + 3 * m 2 + 4 * m 3 + 5 * m 4 = 5 := by omega
    rcases (by omega : m 4 = 0 ∨ m 4 = 1) with h4 | h4
    · rcases (by omega : m 3 = 0 ∨ m 3 = 1) with h3 | h3
      · rcases (by omega : m 2 = 0 ∨ m 2 = 1) with h2 | h2
        · rcases (by omega : m 1 = 0 ∨ m 1 = 1 ∨ m 1 = 2) with h1 | h1 | h1
          · left; omega
          · right; left; omega
          · right; right; right; left; omega
        · rcases (by omega : m 1 = 0 ∨ m 1 = 1) with h1 | h1
          · right; right; left; omega
          · right; right; right; right; right; left; omega
      · right; right; right; right; left; omega
    · right; right; right; right; right; right; omega
  · rintro (⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ |
      ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ |
      ⟨h0, h1, h2, h3, h4⟩) <;> simp [h0, h1, h2, h3, h4]

/-- Closed-form expression for $s(v, v - 6)$ in terms of $\zeta(2k) - \zeta(2k, v)$
($k = 1, \dots, 5$) for $6 \le v$. -/
theorem quadEsymm_sub_six {v : ℕ} (hv : 6 ≤ v) :
    (quadEsymm v (v - 6) : ℂ) =
      (Complex.Gamma (v : ℂ) ^ 2 / 120) *
        ((riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ)) ^ 5 -
          10 * (riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ)) ^ 3 *
            (riemannZeta 4 - hurwitzZetaShift 4 (v : ℝ)) +
          15 * (riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ)) *
            (riemannZeta 4 - hurwitzZetaShift 4 (v : ℝ)) ^ 2 +
          20 * (riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ)) ^ 2 *
            (riemannZeta 6 - hurwitzZetaShift 6 (v : ℝ)) -
          20 * (riemannZeta 4 - hurwitzZetaShift 4 (v : ℝ)) *
            (riemannZeta 6 - hurwitzZetaShift 6 (v : ℝ)) -
          30 * (riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ)) *
            (riemannZeta 8 - hurwitzZetaShift 8 (v : ℝ)) +
          24 * (riemannZeta 10 - hurwitzZetaShift 10 (v : ℝ))) := by
  have hv1 : 1 ≤ v := by omega
  have hrat := quadEsymm_sub_eq_sum_partitionMult (v := v) (ℓ := 6) (by decide) hv
  rw [show 6 - 1 = 5 by decide, partitionMultFinset_five_eq,
    Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h | h | h | h) <;> exact absurd (congrFun h 0) (by decide)),
    Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h | h | h) <;> exact absurd (congrFun h 0) (by decide)),
    Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h | h) <;> exact absurd (congrFun h 0) (by decide)),
    Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;> exact absurd (congrFun h 1) (by decide)),
    Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> exact absurd (congrFun h 0) (by decide)),
    Finset.sum_insert (by
      simp only [Finset.mem_singleton]
      intro h; exact absurd (congrFun h 1) (by decide)),
    Finset.sum_singleton] at hrat
  simp only [partitionLength_def, Fin.sum_univ_five, Fin.prod_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hrat
  have hC := congrArg ((↑) : ℚ → ℂ) hrat
  push_cast at hC
  have hz1 : ((invEvenPowSum v (↑(0 : Fin 5) + 1) : ℚ) : ℂ) =
      riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ) := by
    simpa using invEvenPowSum_eq_zeta_sub_ofNat hv1 1
  have hz2 : ((invEvenPowSum v (↑(1 : Fin 5) + 1) : ℚ) : ℂ) =
      riemannZeta 4 - hurwitzZetaShift 4 (v : ℝ) := by
    simpa using invEvenPowSum_eq_zeta_sub_ofNat hv1 2
  have hz3 : ((invEvenPowSum v (↑(2 : Fin 5) + 1) : ℚ) : ℂ) =
      riemannZeta 6 - hurwitzZetaShift 6 (v : ℝ) := by
    simpa using invEvenPowSum_eq_zeta_sub_ofNat hv1 3
  have hz4 : ((invEvenPowSum v (↑(3 : Fin 5) + 1) : ℚ) : ℂ) =
      riemannZeta 8 - hurwitzZetaShift 8 (v : ℝ) := by
    simpa using invEvenPowSum_eq_zeta_sub_ofNat hv1 4
  have hz5 : ((invEvenPowSum v (↑(4 : Fin 5) + 1) : ℚ) : ℂ) =
      riemannZeta 10 - hurwitzZetaShift 10 (v : ℝ) := by
    simpa using invEvenPowSum_eq_zeta_sub_ofNat hv1 5
  rw [hC, hz1, hz2, hz3, hz4, hz5, gamma_nat_sq_cast hv1]
  norm_num [Nat.factorial]
  ring

/-! ### 4. Hurwitz Zeta & Generalized Harmonic Ratios (Eqs. (45)–(49)) -/

private lemma genCosecant_ratio_cast (v ℓ : ℕ) :
    ((genCosecant (2 * (v : ℝ)) (v - ℓ) / genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) =
      (genCosecant (2 * (v : ℚ)) (v - ℓ) : ℂ) / (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ) := by
  have hc : ∀ i : ℕ, ((genCosecant (2 * (v : ℝ)) i : ℝ) : ℂ) =
      (genCosecant (2 * (v : ℚ)) i : ℂ) := fun i ↦ by
    change (Complex.ofRealHom (genCosecant (2 * (v : ℝ)) i)) =
      genCosecant (2 * ((v : ℚ) : ℂ)) i
    rw [map_genCosecant Complex.ofRealHom]
    simp
  rw [Complex.ofReal_div, hc (v - ℓ), hc (v - 1)]

/-- Complex form of Eq. (45): for $v \ge 2$,
$$\zeta(2) - \zeta(2, v) = \frac{2}{3} \frac{c_{2v, v-2}}{c_{2v, v-1}}.$$ -/
theorem complex_hurwitzZeta_two_eq_cosecant_ratio {v : ℕ} (hv : 2 ≤ v) :
    riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ) =
      (2 / 3 : ℂ) * ((genCosecant (2 * (v : ℚ)) (v - 2) : ℂ) /
        (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) := by
  rw [genCosecant_sub_div_central_eq_quadEsymm (by decide) hv, quadEsymm_sub_two hv]
  have hgam_ne : Complex.Gamma (v : ℂ) ≠ 0 := gamma_nat_ne_zero (by omega : 1 ≤ v)
  norm_num [Nat.factorial]
  field_simp [hgam_ne]

/-- Eq. (45) (in $\mathbb{R}$, with `Harmonic.genHarmonic` and $\pi^2 / 6$):
for $v \ge 2$,
$$\sum_{k=1}^{v-1} \frac{1}{k^2} = \frac{\pi^2}{6} - \mathrm{Re}(\zeta(2, v)) =
  \frac{2}{3} \frac{c_{2v, v-2}}{c_{2v, v-1}}.$$ -/
theorem hurwitzZeta_two_eq_cosecant_ratio {v : ℕ} (hv : 2 ≤ v) :
    Harmonic.genHarmonic (v - 1) (2 : ℕ) =
        Real.pi ^ 2 / 6 - (hurwitzZetaShift 2 (v : ℝ)).re ∧
      Real.pi ^ 2 / 6 - (hurwitzZetaShift 2 (v : ℝ)).re =
        (2 / 3 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 2) /
          genCosecant (2 * (v : ℝ)) (v - 1)) := by
  have hC := complex_hurwitzZeta_two_eq_cosecant_ratio hv
  rw [← genCosecant_ratio_cast v 2] at hC
  have hre := congrArg Complex.re hC
  have hpi : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
    rw [riemannZeta_two]; norm_cast
  have hGH := genHarmonic_two_mul_eq_re_zeta_sub (by omega : 1 ≤ v) 1
  norm_num [hpi] at hGH hre
  exact ⟨hGH, hre⟩

/-- Complex form of Eq. (46): for $v \ge 3$,
$$\zeta(4) - \zeta(4, v) = \frac{4}{9} \Bigl(\frac{c_{2v, v-2}}{c_{2v, v-1}}\Bigr)^2 -
  \frac{4}{15} \frac{c_{2v, v-3}}{c_{2v, v-1}}.$$ -/
theorem complex_hurwitzZeta_four_eq_cosecant_ratio {v : ℕ} (hv : 3 ≤ v) :
    riemannZeta 4 - hurwitzZetaShift 4 (v : ℝ) =
      (4 / 9 : ℂ) * ((genCosecant (2 * (v : ℚ)) (v - 2) : ℂ) /
          (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) ^ 2 -
        (4 / 15 : ℂ) * ((genCosecant (2 * (v : ℚ)) (v - 3) : ℂ) /
          (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) := by
  have hz2 := complex_hurwitzZeta_two_eq_cosecant_ratio (by omega : 2 ≤ v)
  have h3 := genCosecant_sub_div_central_eq_quadEsymm (by decide) hv
  rw [quadEsymm_sub_three hv] at h3
  set r2 := (genCosecant (2 * (v : ℚ)) (v - 2) : ℂ) / (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)
  have hr2 : r2 = (3 / 2 : ℂ) * (riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ)) := by
    rw [hz2]; ring
  have hgam_ne : Complex.Gamma (v : ℂ) ≠ 0 := gamma_nat_ne_zero (by omega : 1 ≤ v)
  rw [h3, hr2]
  norm_num [Nat.factorial]
  field_simp [hgam_ne]
  ring

/-- Eq. (46) (in $\mathbb{R}$, with `Harmonic.genHarmonic` and $\pi^4 / 90$):
for $v \ge 3$,
$$\sum_{k=1}^{v-1} \frac{1}{k^4} = \frac{\pi^4}{90} - \mathrm{Re}(\zeta(4, v)) =
  \frac{4}{9} \Bigl(\frac{c_{2v, v-2}}{c_{2v, v-1}}\Bigr)^2 -
    \frac{4}{15} \frac{c_{2v, v-3}}{c_{2v, v-1}}.$$ -/
theorem hurwitzZeta_four_eq_cosecant_ratio {v : ℕ} (hv : 3 ≤ v) :
    Harmonic.genHarmonic (v - 1) (4 : ℕ) =
        Real.pi ^ 4 / 90 - (hurwitzZetaShift 4 (v : ℝ)).re ∧
      Real.pi ^ 4 / 90 - (hurwitzZetaShift 4 (v : ℝ)).re =
        (4 / 9 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 2) /
            genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 -
          (4 / 15 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 3) /
            genCosecant (2 * (v : ℝ)) (v - 1)) := by
  have hC := complex_hurwitzZeta_four_eq_cosecant_ratio hv
  rw [← genCosecant_ratio_cast v 2, ← genCosecant_ratio_cast v 3] at hC
  have hrhs :
      (4 / 9 : ℂ) * ((genCosecant (2 * (v : ℝ)) (v - 2) /
          genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) ^ 2 -
        (4 / 15 : ℂ) * ((genCosecant (2 * (v : ℝ)) (v - 3) /
          genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) =
      (((4 / 9 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 2) /
          genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 -
        (4 / 15 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 3) /
          genCosecant (2 * (v : ℝ)) (v - 1)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hrhs] at hC
  have hpi : (riemannZeta 4).re = Real.pi ^ 4 / 90 := by
    rw [riemannZeta_four]; norm_cast
  have hGH : Harmonic.genHarmonic (v - 1) (4 : ℕ) =
      Real.pi ^ 4 / 90 - (hurwitzZetaShift 4 (v : ℝ)).re := by
    have h1 := genHarmonic_two_mul_eq_re_zeta_sub (by omega : 1 ≤ v) 2
    norm_num [hpi] at h1
    exact h1
  have hre := congrArg Complex.re hC
  rw [Complex.sub_re, hpi, Complex.ofReal_re] at hre
  exact ⟨hGH, hre⟩

private noncomputable def rRatio (v ℓ : ℕ) : ℂ :=
  (genCosecant (2 * (v : ℚ)) (v - ℓ) : ℂ) / (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)

private lemma cosecantRatio_two_eq {v : ℕ} (hv : 2 ≤ v) :
    rRatio v 2 = (3 / 2 : ℂ) * (riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ)) := by
  have hz2 := complex_hurwitzZeta_two_eq_cosecant_ratio hv
  dsimp [rRatio] at *
  rw [hz2]; ring

private lemma cosecantRatio_three_eq {v : ℕ} (hv : 3 ≤ v) :
    rRatio v 3 = (15 / 4 : ℂ) * ((riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ)) ^ 2 -
      (riemannZeta 4 - hurwitzZetaShift 4 (v : ℝ))) := by
  have hz4 := complex_hurwitzZeta_four_eq_cosecant_ratio hv
  have hr2 := cosecantRatio_two_eq (by omega : 2 ≤ v)
  dsimp [rRatio] at hz4 hr2 ⊢
  rw [hz4, hr2]; ring

/-- Complex form of Eq. (47): for $v \ge 4$. -/
theorem complex_hurwitzZeta_six_eq_cosecant_ratio {v : ℕ} (hv : 4 ≤ v) :
    riemannZeta 6 - hurwitzZetaShift 6 (v : ℝ) =
      (4 / 105 : ℂ) * ((genCosecant (2 * (v : ℚ)) (v - 4) : ℂ) /
          (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) -
        (4 / 15 : ℂ) * ((genCosecant (2 * (v : ℚ)) (v - 3) : ℂ) /
            (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) *
          ((genCosecant (2 * (v : ℚ)) (v - 2) : ℂ) /
            (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) +
        (8 / 27 : ℂ) * ((genCosecant (2 * (v : ℚ)) (v - 2) : ℂ) /
            (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) ^ 3 := by
  change _ = (4 / 105 : ℂ) * rRatio v 4 - (4 / 15 : ℂ) * rRatio v 3 * rRatio v 2 +
    (8 / 27 : ℂ) * rRatio v 2 ^ 3
  have hr4 : rRatio v 4 = (((Nat.factorial 7 : ℕ) : ℂ) / (4 : ℂ) ^ 3) *
      ((quadEsymm v (v - 4) : ℂ) / Complex.Gamma (v : ℂ) ^ 2) :=
    genCosecant_sub_div_central_eq_quadEsymm (by decide) hv
  rw [quadEsymm_sub_four hv] at hr4
  have hgam_ne : Complex.Gamma (v : ℂ) ≠ 0 := gamma_nat_ne_zero (by omega : 1 ≤ v)
  rw [hr4, cosecantRatio_two_eq (by omega), cosecantRatio_three_eq (by omega)]
  norm_num [Nat.factorial]
  field_simp [hgam_ne]
  ring

private lemma cosecantRatio_four_eq {v : ℕ} (hv : 4 ≤ v) :
    rRatio v 4 = (105 / 8 : ℂ) * ((riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ)) ^ 3 -
      3 * (riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ)) *
        (riemannZeta 4 - hurwitzZetaShift 4 (v : ℝ)) +
      2 * (riemannZeta 6 - hurwitzZetaShift 6 (v : ℝ))) := by
  have hz6 := complex_hurwitzZeta_six_eq_cosecant_ratio hv
  have hr2 := cosecantRatio_two_eq (by omega : 2 ≤ v)
  have hr3 := cosecantRatio_three_eq (by omega : 3 ≤ v)
  dsimp [rRatio] at hz6 hr2 hr3 ⊢
  rw [hz6, hr2, hr3]; ring

/-- Eq. (47) (in $\mathbb{R}$, with `Harmonic.genHarmonic` and $\pi^6 / 945$):
for $v \ge 4$. -/
theorem hurwitzZeta_six_eq_cosecant_ratio {v : ℕ} (hv : 4 ≤ v) :
    Harmonic.genHarmonic (v - 1) (6 : ℕ) =
        Real.pi ^ 6 / 945 - (hurwitzZetaShift 6 (v : ℝ)).re ∧
      Real.pi ^ 6 / 945 - (hurwitzZetaShift 6 (v : ℝ)).re =
        (4 / 105 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 4) /
            genCosecant (2 * (v : ℝ)) (v - 1)) -
          (4 / 15 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 3) /
              genCosecant (2 * (v : ℝ)) (v - 1)) *
            (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) +
          (8 / 27 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) ^ 3 := by
  have hC := complex_hurwitzZeta_six_eq_cosecant_ratio hv
  rw [← genCosecant_ratio_cast v 2, ← genCosecant_ratio_cast v 3,
    ← genCosecant_ratio_cast v 4] at hC
  have hpi : (riemannZeta 6).re = Real.pi ^ 6 / 945 := by
    rw [riemannZeta_six]; norm_cast
  have hGH : Harmonic.genHarmonic (v - 1) (6 : ℕ) =
      Real.pi ^ 6 / 945 - (hurwitzZetaShift 6 (v : ℝ)).re := by
    have h1 := genHarmonic_two_mul_eq_re_zeta_sub (by omega : 1 ≤ v) 3
    norm_num [hpi] at h1
    exact h1
  have hre := congrArg Complex.re hC
  rw [Complex.sub_re, hpi] at hre
  have hrhs :
      ((4 / 105 : ℂ) * ((genCosecant (2 * (v : ℝ)) (v - 4) /
          genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) -
        (4 / 15 : ℂ) * ((genCosecant (2 * (v : ℝ)) (v - 3) /
            genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) *
          ((genCosecant (2 * (v : ℝ)) (v - 2) /
            genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) +
        (8 / 27 : ℂ) * ((genCosecant (2 * (v : ℝ)) (v - 2) /
            genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) ^ 3).re =
      (4 / 105 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 4) /
          genCosecant (2 * (v : ℝ)) (v - 1)) -
        (4 / 15 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 3) /
            genCosecant (2 * (v : ℝ)) (v - 1)) *
          (genCosecant (2 * (v : ℝ)) (v - 2) /
            genCosecant (2 * (v : ℝ)) (v - 1)) +
        (8 / 27 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 2) /
            genCosecant (2 * (v : ℝ)) (v - 1)) ^ 3 := by
    have hreal :
        (4 / 105 : ℂ) * ((genCosecant (2 * (v : ℝ)) (v - 4) /
            genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) -
          (4 / 15 : ℂ) * ((genCosecant (2 * (v : ℝ)) (v - 3) /
              genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) *
            ((genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) +
          (8 / 27 : ℂ) * ((genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) ^ 3 =
        (((4 / 105 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 4) /
            genCosecant (2 * (v : ℝ)) (v - 1)) -
          (4 / 15 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 3) /
              genCosecant (2 * (v : ℝ)) (v - 1)) *
            (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) +
          (8 / 27 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) ^ 3 : ℝ) : ℂ) := by
      push_cast; norm_num
    rw [hreal, Complex.ofReal_re]
  rw [hrhs] at hre
  exact ⟨hGH, hre⟩

/-- Complex form of Eq. (48): for $v \ge 5$. -/
theorem complex_hurwitzZeta_eight_eq_cosecant_ratio {v : ℕ} (hv : 5 ≤ v) :
    riemannZeta 8 - hurwitzZetaShift 8 (v : ℝ) =
      (8 / 14175 : ℂ) *
        (350 * ((genCosecant (2 * (v : ℚ)) (v - 2) : ℂ) /
            (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) ^ 4 -
          420 * ((genCosecant (2 * (v : ℚ)) (v - 3) : ℂ) /
              (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) *
            ((genCosecant (2 * (v : ℚ)) (v - 2) : ℂ) /
              (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) ^ 2 +
          63 * ((genCosecant (2 * (v : ℚ)) (v - 3) : ℂ) /
              (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) ^ 2 +
          60 * ((genCosecant (2 * (v : ℚ)) (v - 4) : ℂ) /
              (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) *
            ((genCosecant (2 * (v : ℚ)) (v - 2) : ℂ) /
              (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) -
          5 * ((genCosecant (2 * (v : ℚ)) (v - 5) : ℂ) /
              (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ))) := by
  change _ = (8 / 14175 : ℂ) * (350 * rRatio v 2 ^ 4 - 420 * rRatio v 3 * rRatio v 2 ^ 2 +
    63 * rRatio v 3 ^ 2 + 60 * rRatio v 4 * rRatio v 2 - 5 * rRatio v 5)
  have hr5 : rRatio v 5 = (((Nat.factorial 9 : ℕ) : ℂ) / (4 : ℂ) ^ 4) *
      ((quadEsymm v (v - 5) : ℂ) / Complex.Gamma (v : ℂ) ^ 2) :=
    genCosecant_sub_div_central_eq_quadEsymm (by decide) hv
  rw [quadEsymm_sub_five hv] at hr5
  have hgam_ne : Complex.Gamma (v : ℂ) ≠ 0 := gamma_nat_ne_zero (by omega : 1 ≤ v)
  rw [hr5, cosecantRatio_two_eq (by omega), cosecantRatio_three_eq (by omega),
    cosecantRatio_four_eq (by omega)]
  norm_num [Nat.factorial]
  field_simp [hgam_ne]
  ring

private lemma cosecantRatio_five_eq {v : ℕ} (hv : 5 ≤ v) :
    rRatio v 5 = (945 / 16 : ℂ) * ((riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ)) ^ 4 -
      6 * (riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ)) ^ 2 *
        (riemannZeta 4 - hurwitzZetaShift 4 (v : ℝ)) +
      3 * (riemannZeta 4 - hurwitzZetaShift 4 (v : ℝ)) ^ 2 +
      8 * (riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ)) *
        (riemannZeta 6 - hurwitzZetaShift 6 (v : ℝ)) -
      6 * (riemannZeta 8 - hurwitzZetaShift 8 (v : ℝ))) := by
  have hz8 := complex_hurwitzZeta_eight_eq_cosecant_ratio hv
  have hr2 := cosecantRatio_two_eq (by omega : 2 ≤ v)
  have hr3 := cosecantRatio_three_eq (by omega : 3 ≤ v)
  have hr4 := cosecantRatio_four_eq (by omega : 4 ≤ v)
  dsimp [rRatio] at hz8 hr2 hr3 hr4 ⊢
  rw [hz8, hr2, hr3, hr4]; ring

/-- Eq. (48) (in $\mathbb{R}$, with `Harmonic.genHarmonic` and $\pi^8 / 9450$):
for $v \ge 5$. -/
theorem hurwitzZeta_eight_eq_cosecant_ratio {v : ℕ} (hv : 5 ≤ v) :
    Harmonic.genHarmonic (v - 1) (8 : ℕ) =
        Real.pi ^ 8 / 9450 - (hurwitzZetaShift 8 (v : ℝ)).re ∧
      Real.pi ^ 8 / 9450 - (hurwitzZetaShift 8 (v : ℝ)).re =
        (8 / 14175 : ℝ) *
          (350 * (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) ^ 4 -
            420 * (genCosecant (2 * (v : ℝ)) (v - 3) /
                genCosecant (2 * (v : ℝ)) (v - 1)) *
              (genCosecant (2 * (v : ℝ)) (v - 2) /
                genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 +
            63 * (genCosecant (2 * (v : ℝ)) (v - 3) /
                genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 +
            60 * (genCosecant (2 * (v : ℝ)) (v - 4) /
                genCosecant (2 * (v : ℝ)) (v - 1)) *
              (genCosecant (2 * (v : ℝ)) (v - 2) /
                genCosecant (2 * (v : ℝ)) (v - 1)) -
            5 * (genCosecant (2 * (v : ℝ)) (v - 5) /
                genCosecant (2 * (v : ℝ)) (v - 1))) := by
  have hC := complex_hurwitzZeta_eight_eq_cosecant_ratio hv
  rw [← genCosecant_ratio_cast v 2, ← genCosecant_ratio_cast v 3,
    ← genCosecant_ratio_cast v 4, ← genCosecant_ratio_cast v 5] at hC
  have hpi : (riemannZeta 8).re = Real.pi ^ 8 / 9450 := by
    rw [riemannZeta_eight]; norm_cast
  have hGH : Harmonic.genHarmonic (v - 1) (8 : ℕ) =
      Real.pi ^ 8 / 9450 - (hurwitzZetaShift 8 (v : ℝ)).re := by
    have h1 := genHarmonic_two_mul_eq_re_zeta_sub (by omega : 1 ≤ v) 4
    norm_num [hpi] at h1
    exact h1
  have hre := congrArg Complex.re hC
  rw [Complex.sub_re, hpi] at hre
  have hrhs :
      ((8 / 14175 : ℂ) *
        (350 * ((genCosecant (2 * (v : ℝ)) (v - 2) /
            genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) ^ 4 -
          420 * ((genCosecant (2 * (v : ℝ)) (v - 3) /
              genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) *
            ((genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) ^ 2 +
          63 * ((genCosecant (2 * (v : ℝ)) (v - 3) /
              genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) ^ 2 +
          60 * ((genCosecant (2 * (v : ℝ)) (v - 4) /
              genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) *
            ((genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) -
          5 * ((genCosecant (2 * (v : ℝ)) (v - 5) /
              genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ))).re =
      (8 / 14175 : ℝ) *
        (350 * (genCosecant (2 * (v : ℝ)) (v - 2) /
            genCosecant (2 * (v : ℝ)) (v - 1)) ^ 4 -
          420 * (genCosecant (2 * (v : ℝ)) (v - 3) /
              genCosecant (2 * (v : ℝ)) (v - 1)) *
            (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 +
          63 * (genCosecant (2 * (v : ℝ)) (v - 3) /
              genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 +
          60 * (genCosecant (2 * (v : ℝ)) (v - 4) /
              genCosecant (2 * (v : ℝ)) (v - 1)) *
            (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) -
          5 * (genCosecant (2 * (v : ℝ)) (v - 5) /
              genCosecant (2 * (v : ℝ)) (v - 1))) := by
    have hreal :
        (8 / 14175 : ℂ) *
          (350 * ((genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) ^ 4 -
            420 * ((genCosecant (2 * (v : ℝ)) (v - 3) /
                genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) *
              ((genCosecant (2 * (v : ℝ)) (v - 2) /
                genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) ^ 2 +
            63 * ((genCosecant (2 * (v : ℝ)) (v - 3) /
                genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) ^ 2 +
            60 * ((genCosecant (2 * (v : ℝ)) (v - 4) /
                genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) *
              ((genCosecant (2 * (v : ℝ)) (v - 2) /
                genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) -
            5 * ((genCosecant (2 * (v : ℝ)) (v - 5) /
                genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ)) =
        (((8 / 14175 : ℝ) *
          (350 * (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) ^ 4 -
            420 * (genCosecant (2 * (v : ℝ)) (v - 3) /
                genCosecant (2 * (v : ℝ)) (v - 1)) *
              (genCosecant (2 * (v : ℝ)) (v - 2) /
                genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 +
            63 * (genCosecant (2 * (v : ℝ)) (v - 3) /
                genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 +
            60 * (genCosecant (2 * (v : ℝ)) (v - 4) /
                genCosecant (2 * (v : ℝ)) (v - 1)) *
              (genCosecant (2 * (v : ℝ)) (v - 2) /
                genCosecant (2 * (v : ℝ)) (v - 1)) -
            5 * (genCosecant (2 * (v : ℝ)) (v - 5) /
                genCosecant (2 * (v : ℝ)) (v - 1))) : ℝ) : ℂ) := by
      push_cast; norm_num
    rw [hreal, Complex.ofReal_re]
  rw [hrhs] at hre
  exact ⟨hGH, hre⟩

/-- Complex form of Eq. (49): for $v \ge 6$. -/
theorem complex_hurwitzZeta_ten_eq_cosecant_ratio {v : ℕ} (hv : 6 ≤ v) :
    riemannZeta 10 - hurwitzZetaShift 10 (v : ℝ) =
      (4 / 93555 : ℂ) *
        (3080 * ((genCosecant (2 * (v : ℚ)) (v - 2) : ℂ) /
            (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) ^ 5 -
          4620 * ((genCosecant (2 * (v : ℚ)) (v - 3) : ℂ) /
              (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) *
            ((genCosecant (2 * (v : ℚ)) (v - 2) : ℂ) /
              (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) ^ 3 +
          1386 * ((genCosecant (2 * (v : ℚ)) (v - 3) : ℂ) /
              (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) ^ 2 *
            ((genCosecant (2 * (v : ℚ)) (v - 2) : ℂ) /
              (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) +
          660 * ((genCosecant (2 * (v : ℚ)) (v - 4) : ℂ) /
              (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) *
            ((genCosecant (2 * (v : ℚ)) (v - 2) : ℂ) /
              (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) ^ 2 -
          198 * ((genCosecant (2 * (v : ℚ)) (v - 4) : ℂ) /
              (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) *
            ((genCosecant (2 * (v : ℚ)) (v - 3) : ℂ) /
              (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) -
          55 * ((genCosecant (2 * (v : ℚ)) (v - 5) : ℂ) /
              (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) *
            ((genCosecant (2 * (v : ℚ)) (v - 2) : ℂ) /
              (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ)) +
          3 * ((genCosecant (2 * (v : ℚ)) (v - 6) : ℂ) /
              (genCosecant (2 * (v : ℚ)) (v - 1) : ℂ))) := by
  change _ = (4 / 93555 : ℂ) * (3080 * rRatio v 2 ^ 5 - 4620 * rRatio v 3 * rRatio v 2 ^ 3 +
    1386 * rRatio v 3 ^ 2 * rRatio v 2 + 660 * rRatio v 4 * rRatio v 2 ^ 2 -
    198 * rRatio v 4 * rRatio v 3 - 55 * rRatio v 5 * rRatio v 2 + 3 * rRatio v 6)
  have hr6 : rRatio v 6 = (((Nat.factorial 11 : ℕ) : ℂ) / (4 : ℂ) ^ 5) *
      ((quadEsymm v (v - 6) : ℂ) / Complex.Gamma (v : ℂ) ^ 2) :=
    genCosecant_sub_div_central_eq_quadEsymm (by decide) hv
  rw [quadEsymm_sub_six hv] at hr6
  have hgam_ne : Complex.Gamma (v : ℂ) ≠ 0 := gamma_nat_ne_zero (by omega : 1 ≤ v)
  rw [hr6, cosecantRatio_two_eq (by omega), cosecantRatio_three_eq (by omega),
    cosecantRatio_four_eq (by omega), cosecantRatio_five_eq (by omega)]
  norm_num [Nat.factorial]
  field_simp [hgam_ne]
  ring

/-- Eq. (49) (in $\mathbb{R}$, with `Harmonic.genHarmonic` and $\pi^{10} / 93555$):
for $v \ge 6$. -/
theorem hurwitzZeta_ten_eq_cosecant_ratio {v : ℕ} (hv : 6 ≤ v) :
    Harmonic.genHarmonic (v - 1) (10 : ℕ) =
        Real.pi ^ 10 / 93555 - (hurwitzZetaShift 10 (v : ℝ)).re ∧
      Real.pi ^ 10 / 93555 - (hurwitzZetaShift 10 (v : ℝ)).re =
        (4 / 93555 : ℝ) *
          (3080 * (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) ^ 5 -
            4620 * (genCosecant (2 * (v : ℝ)) (v - 3) /
                genCosecant (2 * (v : ℝ)) (v - 1)) *
              (genCosecant (2 * (v : ℝ)) (v - 2) /
                genCosecant (2 * (v : ℝ)) (v - 1)) ^ 3 +
            1386 * (genCosecant (2 * (v : ℝ)) (v - 3) /
                genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 *
              (genCosecant (2 * (v : ℝ)) (v - 2) /
                genCosecant (2 * (v : ℝ)) (v - 1)) +
            660 * (genCosecant (2 * (v : ℝ)) (v - 4) /
                genCosecant (2 * (v : ℝ)) (v - 1)) *
              (genCosecant (2 * (v : ℝ)) (v - 2) /
                genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 -
            198 * (genCosecant (2 * (v : ℝ)) (v - 4) /
                genCosecant (2 * (v : ℝ)) (v - 1)) *
              (genCosecant (2 * (v : ℝ)) (v - 3) /
                genCosecant (2 * (v : ℝ)) (v - 1)) -
            55 * (genCosecant (2 * (v : ℝ)) (v - 5) /
                genCosecant (2 * (v : ℝ)) (v - 1)) *
              (genCosecant (2 * (v : ℝ)) (v - 2) /
                genCosecant (2 * (v : ℝ)) (v - 1)) +
            3 * (genCosecant (2 * (v : ℝ)) (v - 6) /
                genCosecant (2 * (v : ℝ)) (v - 1))) := by
  have hC := complex_hurwitzZeta_ten_eq_cosecant_ratio hv
  rw [← genCosecant_ratio_cast v 2, ← genCosecant_ratio_cast v 3,
    ← genCosecant_ratio_cast v 4, ← genCosecant_ratio_cast v 5,
    ← genCosecant_ratio_cast v 6] at hC
  have hpi : (riemannZeta 10).re = Real.pi ^ 10 / 93555 := by
    rw [riemannZeta_ten]; norm_cast
  have hGH : Harmonic.genHarmonic (v - 1) (10 : ℕ) =
      Real.pi ^ 10 / 93555 - (hurwitzZetaShift 10 (v : ℝ)).re := by
    have h1 := genHarmonic_two_mul_eq_re_zeta_sub (by omega : 1 ≤ v) 5
    norm_num [hpi] at h1
    exact h1
  have hre := congrArg Complex.re hC
  rw [Complex.sub_re, hpi] at hre
  have hrhs :
      ((4 / 93555 : ℂ) *
        (3080 * ((genCosecant (2 * (v : ℝ)) (v - 2) /
            genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) ^ 5 -
          4620 * ((genCosecant (2 * (v : ℝ)) (v - 3) /
              genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) *
            ((genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) ^ 3 +
          1386 * ((genCosecant (2 * (v : ℝ)) (v - 3) /
              genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) ^ 2 *
            ((genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) +
          660 * ((genCosecant (2 * (v : ℝ)) (v - 4) /
              genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) *
            ((genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) ^ 2 -
          198 * ((genCosecant (2 * (v : ℝ)) (v - 4) /
              genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) *
            ((genCosecant (2 * (v : ℝ)) (v - 3) /
              genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) -
          55 * ((genCosecant (2 * (v : ℝ)) (v - 5) /
              genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) *
            ((genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) +
          3 * ((genCosecant (2 * (v : ℝ)) (v - 6) /
              genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ))).re =
      (4 / 93555 : ℝ) *
        (3080 * (genCosecant (2 * (v : ℝ)) (v - 2) /
            genCosecant (2 * (v : ℝ)) (v - 1)) ^ 5 -
          4620 * (genCosecant (2 * (v : ℝ)) (v - 3) /
              genCosecant (2 * (v : ℝ)) (v - 1)) *
            (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) ^ 3 +
          1386 * (genCosecant (2 * (v : ℝ)) (v - 3) /
              genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 *
            (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) +
          660 * (genCosecant (2 * (v : ℝ)) (v - 4) /
              genCosecant (2 * (v : ℝ)) (v - 1)) *
            (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 -
          198 * (genCosecant (2 * (v : ℝ)) (v - 4) /
              genCosecant (2 * (v : ℝ)) (v - 1)) *
            (genCosecant (2 * (v : ℝ)) (v - 3) /
              genCosecant (2 * (v : ℝ)) (v - 1)) -
          55 * (genCosecant (2 * (v : ℝ)) (v - 5) /
              genCosecant (2 * (v : ℝ)) (v - 1)) *
            (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) +
          3 * (genCosecant (2 * (v : ℝ)) (v - 6) /
              genCosecant (2 * (v : ℝ)) (v - 1))) := by
    have hreal :
        ((4 / 93555 : ℂ) *
          (3080 * ((genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) ^ 5 -
            4620 * ((genCosecant (2 * (v : ℝ)) (v - 3) /
                genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) *
              ((genCosecant (2 * (v : ℝ)) (v - 2) /
                genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) ^ 3 +
            1386 * ((genCosecant (2 * (v : ℝ)) (v - 3) /
                genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) ^ 2 *
              ((genCosecant (2 * (v : ℝ)) (v - 2) /
                genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) +
            660 * ((genCosecant (2 * (v : ℝ)) (v - 4) /
                genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) *
              ((genCosecant (2 * (v : ℝ)) (v - 2) /
                genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) ^ 2 -
            198 * ((genCosecant (2 * (v : ℝ)) (v - 4) /
                genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) *
              ((genCosecant (2 * (v : ℝ)) (v - 3) /
                genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) -
            55 * ((genCosecant (2 * (v : ℝ)) (v - 5) /
                genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) *
              ((genCosecant (2 * (v : ℝ)) (v - 2) /
                genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ) +
            3 * ((genCosecant (2 * (v : ℝ)) (v - 6) /
                genCosecant (2 * (v : ℝ)) (v - 1) : ℝ) : ℂ))) =
        (((4 / 93555 : ℝ) *
          (3080 * (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) ^ 5 -
            4620 * (genCosecant (2 * (v : ℝ)) (v - 3) /
                genCosecant (2 * (v : ℝ)) (v - 1)) *
              (genCosecant (2 * (v : ℝ)) (v - 2) /
                genCosecant (2 * (v : ℝ)) (v - 1)) ^ 3 +
            1386 * (genCosecant (2 * (v : ℝ)) (v - 3) /
                genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 *
              (genCosecant (2 * (v : ℝ)) (v - 2) /
                genCosecant (2 * (v : ℝ)) (v - 1)) +
            660 * (genCosecant (2 * (v : ℝ)) (v - 4) /
                genCosecant (2 * (v : ℝ)) (v - 1)) *
              (genCosecant (2 * (v : ℝ)) (v - 2) /
                genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 -
            198 * (genCosecant (2 * (v : ℝ)) (v - 4) /
                genCosecant (2 * (v : ℝ)) (v - 1)) *
              (genCosecant (2 * (v : ℝ)) (v - 3) /
                genCosecant (2 * (v : ℝ)) (v - 1)) -
            55 * (genCosecant (2 * (v : ℝ)) (v - 5) /
                genCosecant (2 * (v : ℝ)) (v - 1)) *
              (genCosecant (2 * (v : ℝ)) (v - 2) /
                genCosecant (2 * (v : ℝ)) (v - 1)) +
            3 * (genCosecant (2 * (v : ℝ)) (v - 6) /
                genCosecant (2 * (v : ℝ)) (v - 1))) : ℝ) : ℂ) := by
      push_cast; norm_num
    rw [hreal, Complex.ofReal_re]
  rw [hrhs] at hre
  exact ⟨hGH, hre⟩

/-! ### 5. Riemann Zeta Limits Eq. (50) and Wolstenholme Checks -/

private lemma tendsto_hurwitzZetaShift_nat_re_atTop {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun v : ℕ ↦ (hurwitzZetaShift (k : ℂ) (v : ℝ)).re) atTop (𝓝 0) :=
  (Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_hurwitzZetaShift_nat_atTop hk))

/-- Limit formula Eq. (50) for $\zeta(4) = \pi^4 / 90$:
$$\lim_{v \to \infty} \Bigl(\frac{4}{9} \Bigl(\frac{c_{2v, v-2}}{c_{2v, v-1}}\Bigr)^2 -
  \frac{4}{15} \frac{c_{2v, v-3}}{c_{2v, v-1}}\Bigr) = \frac{\pi^4}{90}.$$ -/
theorem tendsto_cosecant_ratio_four_atTop :
    Tendsto (fun v : ℕ ↦
      (4 / 9 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 2) /
          genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 -
        (4 / 15 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 3) /
          genCosecant (2 * (v : ℝ)) (v - 1)))
      atTop (𝓝 (Real.pi ^ 4 / 90)) := by
  have hev : ∀ᶠ v : ℕ in atTop,
      (4 / 9 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 2) /
          genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 -
        (4 / 15 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 3) /
          genCosecant (2 * (v : ℝ)) (v - 1)) =
        Real.pi ^ 4 / 90 - (hurwitzZetaShift 4 (v : ℝ)).re := by
    filter_upwards [eventually_ge_atTop 3] with v hv
    exact (hurwitzZeta_four_eq_cosecant_ratio hv).2.symm
  rw [tendsto_congr' hev]
  simpa using tendsto_const_nhds.sub (tendsto_hurwitzZetaShift_nat_re_atTop (k := 4) (by decide))

/-- Limit formula for $\zeta(2) = \pi^2 / 6$:
$\lim_{v \to \infty} \frac{2}{3} \frac{c_{2v, v-2}}{c_{2v, v-1}} = \frac{\pi^2}{6}$. -/
theorem tendsto_cosecant_ratio_two_atTop :
    Tendsto (fun v : ℕ ↦
      (2 / 3 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 2) /
        genCosecant (2 * (v : ℝ)) (v - 1)))
      atTop (𝓝 (Real.pi ^ 2 / 6)) := by
  have hev : ∀ᶠ v : ℕ in atTop,
      (2 / 3 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 2) /
        genCosecant (2 * (v : ℝ)) (v - 1)) =
        Real.pi ^ 2 / 6 - (hurwitzZetaShift 2 (v : ℝ)).re := by
    filter_upwards [eventually_ge_atTop 2] with v hv
    exact (hurwitzZeta_two_eq_cosecant_ratio hv).2.symm
  rw [tendsto_congr' hev]
  simpa using tendsto_const_nhds.sub (tendsto_hurwitzZetaShift_nat_re_atTop (k := 2) (by decide))

/-- Limit formula for $\zeta(6) = \pi^6 / 945$ from Eq. (47). -/
theorem tendsto_cosecant_ratio_six_atTop :
    Tendsto (fun v : ℕ ↦
      (4 / 105 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 4) /
          genCosecant (2 * (v : ℝ)) (v - 1)) -
        (4 / 15 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 3) /
            genCosecant (2 * (v : ℝ)) (v - 1)) *
          (genCosecant (2 * (v : ℝ)) (v - 2) /
            genCosecant (2 * (v : ℝ)) (v - 1)) +
        (8 / 27 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 2) /
            genCosecant (2 * (v : ℝ)) (v - 1)) ^ 3)
      atTop (𝓝 (Real.pi ^ 6 / 945)) := by
  have hev : ∀ᶠ v : ℕ in atTop,
      (4 / 105 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 4) /
          genCosecant (2 * (v : ℝ)) (v - 1)) -
        (4 / 15 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 3) /
            genCosecant (2 * (v : ℝ)) (v - 1)) *
          (genCosecant (2 * (v : ℝ)) (v - 2) /
            genCosecant (2 * (v : ℝ)) (v - 1)) +
        (8 / 27 : ℝ) * (genCosecant (2 * (v : ℝ)) (v - 2) /
            genCosecant (2 * (v : ℝ)) (v - 1)) ^ 3 =
        Real.pi ^ 6 / 945 - (hurwitzZetaShift 6 (v : ℝ)).re := by
    filter_upwards [eventually_ge_atTop 4] with v hv
    exact (hurwitzZeta_six_eq_cosecant_ratio hv).2.symm
  rw [tendsto_congr' hev]
  simpa using tendsto_const_nhds.sub (tendsto_hurwitzZetaShift_nat_re_atTop (k := 6) (by decide))

/-- Limit formula for $\zeta(8) = \pi^8 / 9450$ from Eq. (48). -/
theorem tendsto_cosecant_ratio_eight_atTop :
    Tendsto (fun v : ℕ ↦
      (8 / 14175 : ℝ) *
        (350 * (genCosecant (2 * (v : ℝ)) (v - 2) /
            genCosecant (2 * (v : ℝ)) (v - 1)) ^ 4 -
          420 * (genCosecant (2 * (v : ℝ)) (v - 3) /
              genCosecant (2 * (v : ℝ)) (v - 1)) *
            (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 +
          63 * (genCosecant (2 * (v : ℝ)) (v - 3) /
              genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 +
          60 * (genCosecant (2 * (v : ℝ)) (v - 4) /
              genCosecant (2 * (v : ℝ)) (v - 1)) *
            (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) -
          5 * (genCosecant (2 * (v : ℝ)) (v - 5) /
              genCosecant (2 * (v : ℝ)) (v - 1))))
      atTop (𝓝 (Real.pi ^ 8 / 9450)) := by
  have hev : ∀ᶠ v : ℕ in atTop,
      (8 / 14175 : ℝ) *
        (350 * (genCosecant (2 * (v : ℝ)) (v - 2) /
            genCosecant (2 * (v : ℝ)) (v - 1)) ^ 4 -
          420 * (genCosecant (2 * (v : ℝ)) (v - 3) /
              genCosecant (2 * (v : ℝ)) (v - 1)) *
            (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 +
          63 * (genCosecant (2 * (v : ℝ)) (v - 3) /
              genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 +
          60 * (genCosecant (2 * (v : ℝ)) (v - 4) /
              genCosecant (2 * (v : ℝ)) (v - 1)) *
            (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) -
          5 * (genCosecant (2 * (v : ℝ)) (v - 5) /
              genCosecant (2 * (v : ℝ)) (v - 1))) =
        Real.pi ^ 8 / 9450 - (hurwitzZetaShift 8 (v : ℝ)).re := by
    filter_upwards [eventually_ge_atTop 5] with v hv
    exact (hurwitzZeta_eight_eq_cosecant_ratio hv).2.symm
  rw [tendsto_congr' hev]
  simpa using tendsto_const_nhds.sub (tendsto_hurwitzZetaShift_nat_re_atTop (k := 8) (by decide))

/-- Limit formula for $\zeta(10) = \pi^{10} / 93555$ from Eq. (49). -/
theorem tendsto_cosecant_ratio_ten_atTop :
    Tendsto (fun v : ℕ ↦
      (4 / 93555 : ℝ) *
        (3080 * (genCosecant (2 * (v : ℝ)) (v - 2) /
            genCosecant (2 * (v : ℝ)) (v - 1)) ^ 5 -
          4620 * (genCosecant (2 * (v : ℝ)) (v - 3) /
              genCosecant (2 * (v : ℝ)) (v - 1)) *
            (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) ^ 3 +
          1386 * (genCosecant (2 * (v : ℝ)) (v - 3) /
              genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 *
            (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) +
          660 * (genCosecant (2 * (v : ℝ)) (v - 4) /
              genCosecant (2 * (v : ℝ)) (v - 1)) *
            (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 -
          198 * (genCosecant (2 * (v : ℝ)) (v - 4) /
              genCosecant (2 * (v : ℝ)) (v - 1)) *
            (genCosecant (2 * (v : ℝ)) (v - 3) /
              genCosecant (2 * (v : ℝ)) (v - 1)) -
          55 * (genCosecant (2 * (v : ℝ)) (v - 5) /
              genCosecant (2 * (v : ℝ)) (v - 1)) *
            (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) +
          3 * (genCosecant (2 * (v : ℝ)) (v - 6) /
              genCosecant (2 * (v : ℝ)) (v - 1))))
      atTop (𝓝 (Real.pi ^ 10 / 93555)) := by
  have hev : ∀ᶠ v : ℕ in atTop,
      (4 / 93555 : ℝ) *
        (3080 * (genCosecant (2 * (v : ℝ)) (v - 2) /
            genCosecant (2 * (v : ℝ)) (v - 1)) ^ 5 -
          4620 * (genCosecant (2 * (v : ℝ)) (v - 3) /
              genCosecant (2 * (v : ℝ)) (v - 1)) *
            (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) ^ 3 +
          1386 * (genCosecant (2 * (v : ℝ)) (v - 3) /
              genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 *
            (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) +
          660 * (genCosecant (2 * (v : ℝ)) (v - 4) /
              genCosecant (2 * (v : ℝ)) (v - 1)) *
            (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) ^ 2 -
          198 * (genCosecant (2 * (v : ℝ)) (v - 4) /
              genCosecant (2 * (v : ℝ)) (v - 1)) *
            (genCosecant (2 * (v : ℝ)) (v - 3) /
              genCosecant (2 * (v : ℝ)) (v - 1)) -
          55 * (genCosecant (2 * (v : ℝ)) (v - 5) /
              genCosecant (2 * (v : ℝ)) (v - 1)) *
            (genCosecant (2 * (v : ℝ)) (v - 2) /
              genCosecant (2 * (v : ℝ)) (v - 1)) +
          3 * (genCosecant (2 * (v : ℝ)) (v - 6) /
              genCosecant (2 * (v : ℝ)) (v - 1))) =
        Real.pi ^ 10 / 93555 - (hurwitzZetaShift 10 (v : ℝ)).re := by
    filter_upwards [eventually_ge_atTop 6] with v hv
    exact (hurwitzZeta_ten_eq_cosecant_ratio hv).2.symm
  rw [tendsto_congr' hev]
  simpa using tendsto_const_nhds.sub (tendsto_hurwitzZetaShift_nat_re_atTop (k := 10) (by decide))

/-- Concrete Wolstenholme check at $v = 3$: $H_{2, 2} = 1 + 1/4 = 5/4$. -/
theorem wolstenholme_two : Harmonic.genHarmonic 2 (2 : ℕ) = 5 / 4 := by
  rw [Harmonic.genHarmonic_natCast]
  norm_num [Finset.sum_Icc_succ_top]

/-- Concrete Wolstenholme check at $v = 4$: $H_{3, 2} = 1 + 1/4 + 1/9 = 49/36$. -/
theorem wolstenholme_three : Harmonic.genHarmonic 3 (2 : ℕ) = 49 / 36 := by
  rw [Harmonic.genHarmonic_natCast]
  norm_num [Finset.sum_Icc_succ_top]

/-- Intended-domain joint non-vacuity check at $v = 6$: $0 < c_{12, 5}$,
$H_{5, 2} = \frac{5269}{3600}$, and all five Hurwitz-zeta cosecant-ratio identities
Eqs. (45)–(49) hold simultaneously at $v = 6$. -/
theorem hurwitzZeta_cosecant_joint_sanity :
    (0 : ℝ) < (genCosecant (2 * (6 : ℚ)) 5 : ℝ) ∧
      Harmonic.genHarmonic 5 (2 : ℕ) = 5269 / 3600 ∧
      Real.pi ^ 2 / 6 - (hurwitzZetaShift 2 (6 : ℝ)).re =
        (2 / 3 : ℝ) * (genCosecant (2 * (6 : ℝ)) 4 / genCosecant (2 * (6 : ℝ)) 5) ∧
      Harmonic.genHarmonic 5 (4 : ℕ) = Real.pi ^ 4 / 90 - (hurwitzZetaShift 4 (6 : ℝ)).re ∧
      Harmonic.genHarmonic 5 (6 : ℕ) = Real.pi ^ 6 / 945 - (hurwitzZetaShift 6 (6 : ℝ)).re ∧
      Harmonic.genHarmonic 5 (8 : ℕ) = Real.pi ^ 8 / 9450 - (hurwitzZetaShift 8 (6 : ℝ)).re ∧
      Harmonic.genHarmonic 5 (10 : ℕ) =
        Real.pi ^ 10 / 93555 - (hurwitzZetaShift 10 (6 : ℝ)).re := by
  have hpos := genCosecant_two_mul_sub_one_pos 6 (by decide)
  have h2 := hurwitzZeta_two_eq_cosecant_ratio (v := 6) (by decide)
  have h4 := hurwitzZeta_four_eq_cosecant_ratio (v := 6) (by decide)
  have h6 := hurwitzZeta_six_eq_cosecant_ratio (v := 6) (by decide)
  have h8 := hurwitzZeta_eight_eq_cosecant_ratio (v := 6) (by decide)
  have h10 := hurwitzZeta_ten_eq_cosecant_ratio (v := 6) (by decide)
  have hval : Harmonic.genHarmonic 5 (2 : ℕ) = 5269 / 3600 := by
    rw [Harmonic.genHarmonic_natCast]
    norm_num [Finset.sum_Icc_succ_top]
  exact ⟨hpos, hval, h2.2, h4.1, h6.1, h8.1, h10.1⟩

end Papers.arxiv_1702_04090

end
