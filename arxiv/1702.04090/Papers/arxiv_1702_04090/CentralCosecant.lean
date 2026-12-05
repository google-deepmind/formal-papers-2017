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

public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_1702_04090.SymmetricSums
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Central Cosecant Numbers, Odd Trigonometric Integrals, and Digamma Asymptotics

This module formalizes Section 4 (Part B: Eqs. (36)–(44)) of Victor Kowalenko, *Generalized
Cosecant Numbers and the Hurwitz Zeta Function* (`arXiv:1702.04090`, submitted 2017-02-14, updated
2018-08-09), including the Gamma/Beta identities, odd trigonometric power expansions and integrals,
binomial sum formulas, the Stirling/digamma $\beta$ function, sharp $O(1/v^2)$ Wallis asymptotics
for the central cosecant numbers $c_{2v, v-1}$, and asymptotic counterexamples to Eqs. (42) and
(44), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1702_04090.gamma_div_gamma_add_half_eq_genCosecant`,
  `Papers.arxiv_1702_04090.real_beta_half_eq_two_mul_genCosecant`,
  `Papers.arxiv_1702_04090.genCosecant_two_mul_sub_one_pos`: Gamma/Beta identities for
  $c_{2v, v-1}$ (Eq. (36)).
- `Papers.arxiv_1702_04090.integral_sin_odd_pow_eq_genCosecant`,
  `Papers.arxiv_1702_04090.integral_cos_odd_pow_eq_genCosecant`,
  `Papers.arxiv_1702_04090.sin_odd_pow_eq_sum_sin_mul`,
  `Papers.arxiv_1702_04090.cos_odd_pow_eq_sum_cos_mul`,
  `Papers.arxiv_1702_04090.genCosecant_two_mul_sub_one_eq_sum_choose`,
  `Papers.arxiv_1702_04090.genCosecant_two_mul_sub_one_eq_choose_mul_sum_prod`: odd
  trigonometric power integrals and binomial-sum expansions (Eqs. (37)–(40)).
- `Papers.arxiv_1702_04090.stirlingBeta`,
  `Papers.arxiv_1702_04090.sum_alt_inv_odd_eq_stirlingBeta`,
  `Papers.arxiv_1702_04090.centralCosecantScaled`,
  `Papers.arxiv_1702_04090.centralCosecantScaled_bounds`,
  `Papers.arxiv_1702_04090.tendsto_centralCosecantScaled`,
  `Papers.arxiv_1702_04090.isBigO_centralCosecantScaled_sub`,
  `Papers.arxiv_1702_04090.not_isBigO_paper_eq15f`,
  `Papers.arxiv_1702_04090.not_isBigO_paper_eq15h`: Prudnikov 4.1.3.4 via `stirlingBeta`,
  two-sided Wallis bounds, sharp $O(1/v^2)$ asymptotic for $c_{2v, v-1}$, and counterexamples to
  Eqs. (42) and (44).

## Source correspondence

Compiled manuscript `main.tex` (Section 4, lines 605–669):
- Eqs. (36)–(39): `gamma_div_gamma_add_half_eq_genCosecant`,
  `real_beta_half_eq_two_mul_genCosecant`, `genCosecant_two_mul_sub_one_pos`,
  `integral_sin_odd_pow_eq_genCosecant`, `integral_cos_odd_pow_eq_genCosecant`,
  `sin_odd_pow_eq_sum_sin_mul`, `cos_odd_pow_eq_sum_cos_mul`,
  `genCosecant_two_mul_sub_one_eq_sum_choose`, `genCosecant_two_mul_sub_one_eq_sum_choose_real`,
  `genCosecant_ten_four`.
- Eqs. (40)–(44): `genCosecant_two_mul_sub_one_eq_choose_mul_sum_prod`,
  `sum_alt_quad_div_odd_eq`, `sum_alt_one`, `sum_alt_nat_cast`, `stirlingBeta`,
  `stirlingBeta_def`, `stirlingBeta_add_one`, `stirlingBeta_one_half`,
  `sum_alt_inv_odd_eq_stirlingBeta`, `centralCosecantScaled`, `centralCosecantScaled_def`,
  `centralCosecantScaled_bounds`, `tendsto_centralCosecantScaled`,
  `isBigO_centralCosecantScaled_sub`, `not_isBigO_paper_eq15f`, `not_isBigO_paper_eq15h`.

## Formalization notes

- In Eqs. (42) and (44) (lines 651–665 of `main.tex`), expanding
  $\prod_{j=1}^k (1 - j/v)/(1 + j/v)$ termwise for fixed $k$ and summing to $k = v - 1$
  introduces an $O(1)$ oscillating discrepancy along even/odd $v$ (and in Eq. (44) the
  alternating floor term also carries the opposite sign to `sum_alt_nat_cast`);
  `not_isBigO_paper_eq15f` and `not_isBigO_paper_eq15h` disprove both as $O(1/v^2)$ asymptotics,
  while `centralCosecantScaled_bounds`, `tendsto_centralCosecantScaled`, and
  `isBigO_centralCosecantScaled_sub` give the sharp asymptotic $\pi/4 + \pi/(16v) + O(1/v^2)$.
-/

@[expose] public section

namespace Papers.arxiv_1702_04090

open Filter Topology

/-! ### Gamma, Beta, and Wallis-integral identities (Eqs. (36)–(40)) -/

/-- Eq. (36): $\Gamma(v) / \Gamma(v + 1/2) = (2 / \sqrt{\pi})\, c_{2v, v-1}$ for all
$v \ge 1$ (valid also at $v = 1$, where $c_{2, 0} = 1$). -/
theorem gamma_div_gamma_add_half_eq_genCosecant (v : ℕ) (hv : 1 ≤ v) :
    Real.Gamma (v : ℝ) / Real.Gamma ((v : ℝ) + 1 / 2) =
      (2 / Real.sqrt Real.pi) * (genCosecant (2 * (v : ℚ)) (v - 1) : ℝ) := by
  have h9 := genCosecant_two_mul_eq_real_gamma_quadEsymm (v := v) (i := v - 1) (by omega)
  have hquad_top : (quadEsymm v (v - 1) : ℝ) = (((v - 1).factorial : ℝ) ^ 2) := by
    have hq := quadEsymm_sub_eq_mvPolynomial_esymm (v := v) (ℓ := 1) le_rfl hv
    rw [MvPolynomial.esymm_zero, map_one, mul_one] at hq
    have hqR := congrArg ((↑) : ℚ → ℝ) hq
    push_cast at hqR
    exact hqR
  have hmap : genCosecant (2 * (v : ℝ)) (v - 1) = (genCosecant (2 * (v : ℚ)) (v - 1) : ℝ) := by
    rw [Rat.cast_natCast]
  rw [hquad_top, hmap] at h9
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hgam_half : Real.Gamma ((v : ℝ) + 1 / 2) =
      Real.Gamma (1 / 2 : ℝ) * ∏ j ∈ Finset.range v, ((j : ℝ) + 1 / 2) := by
    clear h9 hquad_top hmap hvpos
    induction v with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · rw [zero_add, Nat.cast_one, Finset.range_one, Finset.prod_singleton,
          Nat.cast_zero, zero_add, show (1 : ℝ) + 1 / 2 = (1 / 2 : ℝ) + 1 by ring,
          Real.Gamma_add_one (by norm_num)]
        ring
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
        have ih' := ih hk1
        have harg : ((k + 1 : ℕ) : ℝ) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 := by push_cast; ring
        have hk_ne : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
        rw [harg, Real.Gamma_add_one hk_ne, ih', Finset.prod_range_succ]
        ring
  have hgam_v : Real.Gamma (v : ℝ) = ((v - 1).factorial : ℝ) := by
    have hv' : (v : ℝ) = ((v - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hv]; push_cast; ring
    rw [hv', Real.Gamma_nat_eq_factorial]
  have hprod_eq : ∏ j ∈ Finset.range v, ((j : ℝ) + 1 / 2) =
      ((2 * v).factorial : ℝ) / (2 ^ (2 * v) * (v.factorial : ℝ)) := by
    have hmul : (∏ j ∈ Finset.range v, ((j : ℝ) + 1 / 2)) * (2 ^ (2 * v) * (v.factorial : ℝ)) =
        ((2 * v).factorial : ℝ) := by
      clear h9 hquad_top hmap hvpos hgam_half hgam_v
      have hmul_all : ∀ n : ℕ, (∏ j ∈ Finset.range n, ((j : ℝ) + 1 / 2)) *
          (2 ^ (2 * n) * (n.factorial : ℝ)) = ((2 * n).factorial : ℝ) := by
        intro n
        induction n with
        | zero => simp
        | succ k ihn =>
          rw [Finset.prod_range_succ, Nat.mul_succ, pow_add, Nat.factorial_succ,
            Nat.factorial_succ, Nat.factorial_succ]
          push_cast
          calc
            ((∏ j ∈ Finset.range k, ((j : ℝ) + 1 / 2)) * ((k : ℝ) + 1 / 2)) *
                (2 ^ (2 * k) * 2 ^ 2 * (((k : ℝ) + 1) * (k.factorial : ℝ)))
                = ((∏ j ∈ Finset.range k, ((j : ℝ) + 1 / 2)) * (2 ^ (2 * k) * (k.factorial : ℝ))) *
                    (2 * (k : ℝ) + 1) * (2 * ((k : ℝ) + 1)) := by ring
            _ = ((2 * k).factorial : ℝ) * (2 * (k : ℝ) + 1) * (2 * ((k : ℝ) + 1)) := by rw [ihn]
            _ = ((2 * (k : ℝ) + 1 + 1) * ((2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ))) := by ring
      exact hmul_all v
    have hden_ne : 2 ^ (2 * v) * (v.factorial : ℝ) ≠ 0 := by positivity
    exact eq_div_of_mul_eq hden_ne hmul
  have hc_val : (genCosecant (2 * (v : ℚ)) (v - 1) : ℝ) =
      2 ^ (2 * v - 2) * ((v - 1).factorial : ℝ) ^ 2 / ((2 * v - 1).factorial : ℝ) := by
    have harg_2v : 2 * (v : ℝ) - 2 * ((v - 1 : ℕ) : ℝ) = 2 := by
      rw [Nat.cast_sub hv]; push_cast; ring
    have hgam_2 : Real.Gamma 2 = 1 := by simp
    have hgam_2v : Real.Gamma (2 * (v : ℝ)) = ((2 * v - 1).factorial : ℝ) := by
      have hv2 : 2 * (v : ℝ) = ((2 * v - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * v)]; push_cast; ring
      rw [hv2, Real.Gamma_nat_eq_factorial]
    rw [harg_2v, hgam_2, hgam_2v] at h9
    have hfac_ne : (((2 * v - 1).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2eq : 2 * (v - 1) = 2 * v - 2 := by omega
    rw [h9, h2eq]
    field_simp [hfac_ne]
  have h2v : ((2 * v).factorial : ℝ) = (2 * (v : ℝ)) * ((2 * v - 1).factorial : ℝ) := by
    have hsucc : 2 * v = (2 * v - 1) + 1 := by omega
    conv_lhs => rw [hsucc, Nat.factorial_succ]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * v)]
    push_cast; ring
  have hvfac : (v.factorial : ℝ) = (v : ℝ) * ((v - 1).factorial : ℝ) := by
    have hsucc : v = (v - 1) + 1 := by omega
    conv_lhs => rw [hsucc, Nat.factorial_succ]
    push_cast
    rw [Nat.cast_sub hv]
    push_cast; ring
  rw [hgam_half, hgam_v, hprod_eq, Real.Gamma_one_half_eq, h2v, hvfac, hc_val]
  have hpow : (2 : ℝ) ^ (2 * v) = 4 * (2 : ℝ) ^ (2 * v - 2) := by
    conv_lhs => rw [show 2 * v = (2 * v - 2) + 2 by omega, pow_add]
    ring
  rw [hpow]
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hfac1 : ((v - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : ((2 * v - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2pow : (2 : ℝ) ^ (2 * v - 2) ≠ 0 := by positivity
  field_simp [hpi, hfac1, hfac2, h2pow, hvpos.ne']
  norm_num

/-- Beta function formulation of Eq. (36): $B(v, 1/2) = 2\, c_{2v, v-1}$ for $v \ge 1$. -/
theorem real_beta_half_eq_two_mul_genCosecant (v : ℕ) (hv : 1 ≤ v) :
    ProbabilityTheory.beta (v : ℝ) (1 / 2) = 2 * (genCosecant (2 * (v : ℚ)) (v - 1) : ℝ) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq, mul_div_right_comm,
    gamma_div_gamma_add_half_eq_genCosecant v hv]
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hpi]

/-- Strict positivity of the central cosecant number $c_{2v, v-1} > 0$ for all $v \ge 1$. -/
theorem genCosecant_two_mul_sub_one_pos (v : ℕ) (hv : 1 ≤ v) :
    (0 : ℝ) < (genCosecant (2 * (v : ℚ)) (v - 1) : ℝ) := by
  have h := gamma_div_gamma_add_half_eq_genCosecant v hv
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hlhs : 0 < Real.Gamma (v : ℝ) / Real.Gamma ((v : ℝ) + 1 / 2) :=
    div_pos (Real.Gamma_pos_of_pos hvpos) (Real.Gamma_pos_of_pos (by positivity))
  have hfac : 0 < (2 / Real.sqrt Real.pi) := div_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos)
  rw [h] at hlhs
  exact (mul_pos_iff_of_pos_left hfac).mp hlhs

/-- Eq. (37) (sine): $\int_0^{\pi/2} \sin^{2v-1} x \, dx = c_{2v, v-1}$ for $v \ge 1$. -/
theorem integral_sin_odd_pow_eq_genCosecant (v : ℕ) (hv : 1 ≤ v) :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ (2 * v - 1) =
      (genCosecant (2 * (v : ℚ)) (v - 1) : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
  have hrec : ∀ n : ℕ,
      ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ (2 * n + 1) =
        ∏ j ∈ Finset.range n, (2 * (j : ℝ) + 2) / (2 * (j : ℝ) + 3) := by
    intro n
    induction n with
    | zero =>
      simp [integral_sin]
    | succ n ihn =>
      rw [Finset.prod_range_succ, mul_comm _ ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 3)), ← ihn]
      have hpow := _root_.integral_sin_pow (a := (0 : ℝ)) (b := Real.pi / 2) (n := 2 * n + 1)
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, hpow]
      simp only [Real.sin_zero, Real.cos_pi_div_two, zero_pow (Nat.succ_ne_zero _), zero_mul,
        mul_zero, sub_self, zero_div, zero_add]
      push_cast; ring
  have hc_prod : (genCosecant (2 * ((k + 1 : ℕ) : ℚ)) (k + 1 - 1) : ℝ) =
      ∏ j ∈ Finset.range k, (2 * (j : ℝ) + 2) / (2 * (j : ℝ) + 3) := by
    have h15 := gamma_div_gamma_add_half_eq_genCosecant (k + 1) (Nat.succ_pos k)
    have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hc : (genCosecant (2 * ((k + 1 : ℕ) : ℚ)) (k + 1 - 1) : ℝ) =
        (Real.sqrt Real.pi / 2) * (Real.Gamma ((k + 1 : ℕ) : ℝ) /
          Real.Gamma (((k + 1 : ℕ) : ℝ) + 1 / 2)) := by
      rw [h15]
      field_simp [hpi]
    rw [hc]
    clear hrec hc h15 hv
    induction k with
    | zero =>
      simp only [zero_add, Nat.cast_one, Real.Gamma_one, Finset.range_zero, Finset.prod_empty]
      have harg0 : (1 : ℝ) + 1 / 2 = (1 / 2 : ℝ) + 1 := by ring
      rw [harg0, Real.Gamma_add_one (by norm_num), one_div, Real.Gamma_one_half_eq]
      field_simp [hpi]
    | succ k ihk =>
      rw [Finset.prod_range_succ, ← ihk]
      have harg1 : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hk2_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 / 2 := by positivity
      rw [harg1, Real.Gamma_add_one hk1_pos.ne']
      have harg2' : ((k + 1 : ℕ) : ℝ) + 1 + 1 / 2 = (((k + 1 : ℕ) : ℝ) + 1 / 2) + 1 := by ring
      rw [harg2', Real.Gamma_add_one hk2_pos.ne']
      push_cast
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk3 : (k : ℝ) + 1 + 1 / 2 ≠ 0 := by positivity
      have hk23 : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
      field_simp [hk1, hk3, hk23]
      ring
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, hrec k, hc_prod]

/-- Eq. (37) (cosine): $\int_0^{\pi/2} \cos^{2v-1} x \, dx = c_{2v, v-1}$ for
$v \ge 1$. -/
theorem integral_cos_odd_pow_eq_genCosecant (v : ℕ) (hv : 1 ≤ v) :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos x ^ (2 * v - 1) =
      (genCosecant (2 * (v : ℚ)) (v - 1) : ℝ) := by
  have hsub : ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos x ^ (2 * v - 1) =
      ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ (2 * v - 1) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun x ↦ Real.sin x ^ (2 * v - 1)) (Real.pi / 2) (a := (0 : ℝ)) (b := Real.pi / 2)
    simp only [sub_zero, sub_self, Real.sin_pi_div_two_sub] at hcomp
    exact hcomp
  rw [hsub, integral_sin_odd_pow_eq_genCosecant v hv]

private lemma sin_pow_odd_complex_expand (v : ℕ) (hv : 1 ≤ v) (x : ℝ) :
    ((Real.sin x : ℂ) ^ (2 * v - 1)) =
      (2 : ℂ) ^ (2 - 2 * (v : ℤ)) *
        ∑ k ∈ Finset.range v, (-1 : ℂ) ^ (v - k - 1) *
          ((Nat.choose (2 * v - 1) k : ℕ) : ℂ) *
            (Real.sin (((2 * v - 2 * k - 1 : ℕ) : ℝ) * x) : ℂ) := by
  have hsin_eq_exp : ∀ t : ℝ, (Real.sin t : ℂ) =
      (Complex.exp (Complex.I * t) - Complex.exp (-Complex.I * t)) / (2 * Complex.I) := by
    intro t
    have h1 : Complex.exp (Complex.I * t) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
      have he := Complex.exp_mul_I (t : ℂ)
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at he
      simpa [mul_comm Complex.I _] using he
    have h2 : Complex.exp (-Complex.I * t) = (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
      have he := Complex.exp_mul_I ((-t : ℝ) : ℂ)
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Complex.ofReal_neg, Complex.ofReal_neg] at he
      calc
        Complex.exp (-Complex.I * t) = Complex.exp (-(t : ℂ) * Complex.I) := by
          congr 1; ring
        _ = (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
          rw [he]; ring
    have h2i : (2 * Complex.I : ℂ) ≠ 0 := by simp
    rw [h1, h2]
    field_simp [h2i]
    ring
  have hsin := hsin_eq_exp x
  let w : ℂ := Complex.exp (Complex.I * x)
  have hw_inv : Complex.exp (-Complex.I * x) = w⁻¹ := by
    dsimp [w]; rw [← Complex.exp_neg, neg_mul]
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hpow : (w - w⁻¹) ^ (2 * v - 1) =
      ∑ k ∈ Finset.range (2 * v),
        ((Nat.choose (2 * v - 1) k : ℕ) : ℂ) * w ^ (2 * v - 1 - k) * (-w⁻¹) ^ k := by
    rw [sub_eq_add_neg, add_pow, show 2 * v - 1 + 1 = 2 * v by omega]
    refine Finset.sum_bij (s := Finset.range (2 * v)) (t := Finset.range (2 * v))
        (fun k _ ↦ 2 * v - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨2 * v - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk; rw [Finset.mem_range] at hk
      rw [show 2 * v - 1 - (2 * v - 1 - k) = k by omega,
        Nat.choose_symm (by omega : k ≤ 2 * v - 1)]
      ring
  have hsplit : (∑ k ∈ Finset.range (2 * v),
        ((Nat.choose (2 * v - 1) k : ℕ) : ℂ) * w ^ (2 * v - 1 - k) * (-w⁻¹) ^ k) =
      (∑ k ∈ Finset.range v,
        ((Nat.choose (2 * v - 1) k : ℕ) : ℂ) * w ^ (2 * v - 1 - k) * (-w⁻¹) ^ k) +
      ∑ k ∈ Finset.range v,
        ((Nat.choose (2 * v - 1) (2 * v - 1 - k) : ℕ) : ℂ) *
          w ^ (2 * v - 1 - (2 * v - 1 - k)) * (-w⁻¹) ^ (2 * v - 1 - k) := by
    have hr := Finset.sum_range_add (fun k ↦
        ((Nat.choose (2 * v - 1) k : ℕ) : ℂ) * w ^ (2 * v - 1 - k) * (-w⁻¹) ^ k) v v
    rw [show v + v = 2 * v by ring] at hr
    rw [hr]
    congr 1
    refine Finset.sum_bij (s := Finset.range v) (t := Finset.range v)
        (fun k _ ↦ v - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨v - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk; rw [Finset.mem_range] at hk
      have heq1 : v + (v - 1 - k) = 2 * v - 1 - k := by omega
      have heq2 : 2 * v - 1 - (v - 1 - k) = v + k := by omega
      have hch : Nat.choose (2 * v - 1) (v + k) = Nat.choose (2 * v - 1) (v - 1 - k) := by
        rw [← Nat.choose_symm (by omega : v + k ≤ 2 * v - 1),
          show 2 * v - 1 - (v + k) = v - 1 - k by omega]
      rw [heq2, hch, show 2 * v - 1 - (v + k) = v - 1 - k by omega]
  have hpair : ∀ k ∈ Finset.range v,
      ((Nat.choose (2 * v - 1) k : ℕ) : ℂ) * w ^ (2 * v - 1 - k) * (-w⁻¹) ^ k +
      ((Nat.choose (2 * v - 1) (2 * v - 1 - k) : ℕ) : ℂ) *
        w ^ (2 * v - 1 - (2 * v - 1 - k)) * (-w⁻¹) ^ (2 * v - 1 - k) =
      ((Nat.choose (2 * v - 1) k : ℕ) : ℂ) * (-1 : ℂ) ^ k *
        (w ^ (2 * v - 2 * k - 1) - w⁻¹ ^ (2 * v - 2 * k - 1)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hch : Nat.choose (2 * v - 1) (2 * v - 1 - k) = Nat.choose (2 * v - 1) k :=
      Nat.choose_symm (by omega)
    rw [hch, show 2 * v - 1 - (2 * v - 1 - k) = k by omega]
    have hneg1 : (-w⁻¹) ^ k = (-1 : ℂ) ^ k * w⁻¹ ^ k := by
      rw [neg_eq_neg_one_mul, mul_pow]
    have hneg2 : (-w⁻¹) ^ (2 * v - 1 - k) = -((-1 : ℂ) ^ k * w⁻¹ ^ (2 * v - 1 - k)) := by
      rw [neg_eq_neg_one_mul, mul_pow]
      have hodd : (-1 : ℂ) ^ (2 * v - 1 - k) = -((-1 : ℂ) ^ k) := by
        have hsum : (2 * v - 1 - k) + k = 2 * v - 1 := by omega
        have hprod : (-1 : ℂ) ^ (2 * v - 1 - k) * (-1 : ℂ) ^ k = -1 := by
          rw [← pow_add, hsum, show 2 * v - 1 = 2 * (v - 1) + 1 by omega, pow_succ, pow_mul]
          norm_num
        have hk2 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc
          (-1 : ℂ) ^ (2 * v - 1 - k)
              = ((-1 : ℂ) ^ (2 * v - 1 - k) * (-1 : ℂ) ^ k) * (-1 : ℂ) ^ k := by
                  rw [mul_assoc, hk2, mul_one]
          _ = -((-1 : ℂ) ^ k) := by rw [hprod, neg_one_mul]
      rw [hodd, neg_mul]
    rw [hneg1, hneg2]
    have hw1 : w ^ (2 * v - 1 - k) * w⁻¹ ^ k = w ^ (2 * v - 2 * k - 1) := by
      rw [show 2 * v - 1 - k = (2 * v - 2 * k - 1) + k by omega, pow_add, mul_assoc,
        ← mul_pow, mul_inv_cancel₀ hw_ne, one_pow, mul_one]
    have hw2 : w ^ k * w⁻¹ ^ (2 * v - 1 - k) = w⁻¹ ^ (2 * v - 2 * k - 1) := by
      rw [show 2 * v - 1 - k = k + (2 * v - 2 * k - 1) by omega, pow_add, ← mul_assoc,
        ← mul_pow, mul_inv_cancel₀ hw_ne, one_pow, one_mul]
    calc
      ((Nat.choose (2 * v - 1) k : ℕ) : ℂ) * w ^ (2 * v - 1 - k) * ((-1 : ℂ) ^ k * w⁻¹ ^ k) +
        ((Nat.choose (2 * v - 1) k : ℕ) : ℂ) * w ^ k *
          -((-1 : ℂ) ^ k * w⁻¹ ^ (2 * v - 1 - k))
          = ((Nat.choose (2 * v - 1) k : ℕ) : ℂ) * (-1 : ℂ) ^ k *
              (w ^ (2 * v - 1 - k) * w⁻¹ ^ k - w ^ k * w⁻¹ ^ (2 * v - 1 - k)) := by ring
      _ = ((Nat.choose (2 * v - 1) k : ℕ) : ℂ) * (-1 : ℂ) ^ k *
            (w ^ (2 * v - 2 * k - 1) - w⁻¹ ^ (2 * v - 2 * k - 1)) := by rw [hw1, hw2]
  have hden : (2 * Complex.I) ^ (2 * v - 1) =
      (2 : ℂ) ^ (2 * v - 1) * (-1 : ℂ) ^ (v - 1) * Complex.I := by
    have hIpow : Complex.I ^ (2 * v - 1) = (-1 : ℂ) ^ (v - 1) * Complex.I := by
      rw [show 2 * v - 1 = 2 * (v - 1) + 1 by omega, pow_succ, pow_mul, Complex.I_sq, mul_comm]
    rw [mul_pow, hIpow]
    ring
  have hsin_m : ∀ m : ℕ,
      w ^ m - w⁻¹ ^ m = 2 * Complex.I * (Real.sin ((m : ℝ) * x) : ℂ) := fun m ↦ by
    dsimp [w]
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_nat_mul]
    rw [show (m : ℂ) * (Complex.I * (x : ℂ)) = Complex.I * (((m : ℝ) * x : ℝ) : ℂ) by
      push_cast; ring]
    rw [show (m : ℂ) * -(Complex.I * (x : ℂ)) = -Complex.I * (((m : ℝ) * x : ℝ) : ℂ) by
      push_cast; ring]
    have h2i : (2 * Complex.I : ℂ) ≠ 0 := by simp
    rw [hsin_eq_exp ((m : ℝ) * x)]
    field_simp [h2i]
  rw [hsin, hw_inv, div_pow, hpow, hsplit, ← Finset.sum_add_distrib]
  simp_rw [Finset.sum_congr rfl hpair, hsin_m]
  rw [hden]
  have h2pow : (2 : ℂ) ^ (2 - 2 * (v : ℤ)) = ((2 : ℂ) ^ (2 * v - 2))⁻¹ := by
    rw [← zpow_natCast (2 : ℂ) (2 * v - 2), ← zpow_neg]
    congr 1; omega
  rw [h2pow]
  have h2split : (2 : ℂ) ^ (2 * v - 1) = 2 * (2 : ℂ) ^ (2 * v - 2) := by
    conv_lhs => rw [show 2 * v - 1 = (2 * v - 2) + 1 by omega, pow_succ']
  rw [h2split, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hsign_k : (-1 : ℂ) ^ k * ((-1 : ℂ) ^ (v - 1))⁻¹ = (-1 : ℂ) ^ (v - k - 1) := by
    have hsq : (-1 : ℂ) ^ (v - 1) * (-1 : ℂ) ^ (v - 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hinv' : ((-1 : ℂ) ^ (v - 1))⁻¹ = (-1 : ℂ) ^ (v - 1) :=
      inv_eq_of_mul_eq_one_right hsq
    rw [hinv', ← pow_add]
    have heven : (k + (v - 1)) = (v - k - 1) + 2 * k := by omega
    rw [heven, pow_add, pow_mul]; norm_num
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  calc
    (Nat.choose (2 * v - 1) k : ℂ) * (-1 : ℂ) ^ k *
        (2 * Complex.I * (Real.sin (((2 * v - 2 * k - 1 : ℕ) : ℝ) * x) : ℂ)) *
        (2 * (2 : ℂ) ^ (2 * v - 2) * (-1 : ℂ) ^ (v - 1) * Complex.I)⁻¹
        = ((2 : ℂ) ^ (2 * v - 2))⁻¹ *
            (((-1 : ℂ) ^ k * ((-1 : ℂ) ^ (v - 1))⁻¹) *
              (Nat.choose (2 * v - 1) k : ℂ) *
              (Real.sin (((2 * v - 2 * k - 1 : ℕ) : ℝ) * x) : ℂ)) *
            ((2 * Complex.I) * (2 * Complex.I)⁻¹) := by
          simp only [mul_inv_rev]; ring
    _ = ((2 : ℂ) ^ (2 * v - 2))⁻¹ *
          ((-1 : ℂ) ^ (v - k - 1) * (Nat.choose (2 * v - 1) k : ℂ) *
            (Real.sin (((2 * v - 2 * k - 1 : ℕ) : ℝ) * x) : ℂ)) := by
          rw [mul_inv_cancel₀ (mul_ne_zero two_ne_zero hI), mul_one, hsign_k]

/-- Eq. (38) (sine):
$\sin^{2v-1} x = 2^{2-2v} \sum_{k=0}^{v-1} (-1)^{v-k-1} \binom{2v-1}{k} \sin((2v - 2k - 1) x)$. -/
theorem sin_odd_pow_eq_sum_sin_mul {v : ℕ} (hv : 1 ≤ v) (x : ℝ) :
    Real.sin x ^ (2 * v - 1) =
      (2 : ℝ) ^ (2 - 2 * (v : ℤ)) *
        ∑ k ∈ Finset.range v, (-1 : ℝ) ^ (v - k - 1) *
          (Nat.choose (2 * v - 1) k : ℝ) *
            Real.sin (((2 * v - 2 * k - 1 : ℕ) : ℝ) * x) := by
  have h := congrArg Complex.re (sin_pow_odd_complex_expand v hv x)
  have hL : ((Real.sin x : ℂ) ^ (2 * v - 1)).re = Real.sin x ^ (2 * v - 1) := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hR : ((2 : ℂ) ^ (2 - 2 * (v : ℤ)) *
      ∑ k ∈ Finset.range v, (-1 : ℂ) ^ (v - k - 1) * (Nat.choose (2 * v - 1) k : ℂ) *
        (Real.sin (((2 * v - 2 * k - 1 : ℕ) : ℝ) * x) : ℂ)).re =
      (2 : ℝ) ^ (2 - 2 * (v : ℤ)) *
        ∑ k ∈ Finset.range v, (-1 : ℝ) ^ (v - k - 1) * (Nat.choose (2 * v - 1) k : ℝ) *
          Real.sin (((2 * v - 2 * k - 1 : ℕ) : ℝ) * x) := by
    have hz : ((2 : ℂ) ^ (2 - 2 * (v : ℤ))) = (((2 : ℝ) ^ (2 - 2 * (v : ℤ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_zpow]
    have hs : (∑ k ∈ Finset.range v, (-1 : ℂ) ^ (v - k - 1) * (Nat.choose (2 * v - 1) k : ℂ) *
        (Real.sin (((2 * v - 2 * k - 1 : ℕ) : ℝ) * x) : ℂ)) =
        ((∑ k ∈ Finset.range v, (-1 : ℝ) ^ (v - k - 1) * (Nat.choose (2 * v - 1) k : ℝ) *
          Real.sin (((2 * v - 2 * k - 1 : ℕ) : ℝ) * x) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hz, hs, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hL, hR] at h
  exact h

/-- Eq. (38) (cosine):
$\cos^{2v-1} x = 2^{2-2v} \sum_{k=0}^{v-1} \binom{2v-1}{k} \cos((2v - 2k - 1) x)$. -/
theorem cos_odd_pow_eq_sum_cos_mul {v : ℕ} (hv : 1 ≤ v) (x : ℝ) :
    Real.cos x ^ (2 * v - 1) =
      (2 : ℝ) ^ (2 - 2 * (v : ℤ)) *
        ∑ k ∈ Finset.range v, (Nat.choose (2 * v - 1) k : ℝ) *
          Real.cos (((2 * v - 2 * k - 1 : ℕ) : ℝ) * x) := by
  have h := sin_odd_pow_eq_sum_sin_mul hv (Real.pi / 2 - x)
  rw [Real.sin_pi_div_two_sub] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hm : 2 * v - 2 * k - 1 = 2 * (v - k - 1) + 1 := by omega
  have harg : (((2 * v - 2 * k - 1 : ℕ) : ℝ) * (Real.pi / 2 - x)) =
      (Real.pi / 2 - (((2 * v - 2 * k - 1 : ℕ) : ℝ) * x)) +
        ((v - k - 1 : ℕ) : ℝ) * Real.pi := by
    rw [hm]; push_cast; ring
  rw [harg, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two_sub]
  have hsq : (-1 : ℝ) ^ (v - k - 1) * (-1 : ℝ) ^ (v - k - 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc
    (-1 : ℝ) ^ (v - k - 1) * (Nat.choose (2 * v - 1) k : ℝ) *
        ((-1 : ℝ) ^ (v - k - 1) * Real.cos (((2 * v - 2 * k - 1 : ℕ) : ℝ) * x))
        = ((-1 : ℝ) ^ (v - k - 1) * (-1 : ℝ) ^ (v - k - 1)) * (Nat.choose (2 * v - 1) k : ℝ) *
            Real.cos (((2 * v - 2 * k - 1 : ℕ) : ℝ) * x) := by ring
    _ = (Nat.choose (2 * v - 1) k : ℝ) * Real.cos (((2 * v - 2 * k - 1 : ℕ) : ℝ) * x) := by
          rw [hsq, one_mul]

/-- Eq. (39) in `ℚ`:
$c_{2v, v-1} = 2^{2-2v} \sum_{k=0}^{v-1} \frac{(-1)^{v-k-1}}{2v - 2k - 1} \binom{2v-1}{k}$
for all $v \ge 1$. -/
theorem genCosecant_two_mul_sub_one_eq_sum_choose_real {v : ℕ} (hv : 1 ≤ v) :
    (genCosecant (2 * (v : ℚ)) (v - 1) : ℝ) =
      (2 : ℝ) ^ (2 - 2 * (v : ℤ)) *
        ∑ k ∈ Finset.range v,
          ((-1 : ℝ) ^ (v - k - 1) / ((2 * v - 2 * k - 1 : ℕ) : ℝ)) *
            (Nat.choose (2 * v - 1) k : ℝ) := by
  rw [← integral_sin_odd_pow_eq_genCosecant v hv]
  have heq : (fun x : ℝ ↦ Real.sin x ^ (2 * v - 1)) =
      fun x : ℝ ↦ (2 : ℝ) ^ (2 - 2 * (v : ℤ)) *
        ∑ k ∈ Finset.range v, (-1 : ℝ) ^ (v - k - 1) *
          (Nat.choose (2 * v - 1) k : ℝ) *
            Real.sin (((2 * v - 2 * k - 1 : ℕ) : ℝ) * x) :=
    funext (sin_odd_pow_eq_sum_sin_mul hv)
  rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hmul_const : ∫ x in (0 : ℝ)..(Real.pi / 2),
        (-1 : ℝ) ^ (v - k - 1) * (Nat.choose (2 * v - 1) k : ℝ) *
          Real.sin (((2 * v - 2 * k - 1 : ℕ) : ℝ) * x) =
        (-1 : ℝ) ^ (v - k - 1) * (Nat.choose (2 * v - 1) k : ℝ) *
          ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin (((2 * v - 2 * k - 1 : ℕ) : ℝ) * x) :=
      intervalIntegral.integral_const_mul _ _
    rw [hmul_const]
    let m := 2 * v - 2 * k - 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : 1 ≤ m := by dsimp [m]; omega
      exact_mod_cast this
    have hint_sin : ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin ((m : ℝ) * x) = 1 / (m : ℝ) := by
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
          HasDerivAt (fun u : ℝ ↦ -Real.cos ((m : ℝ) * u) / (m : ℝ))
            (Real.sin ((m : ℝ) * x)) x := fun x _ ↦ by
        have h1 := ((hasDerivAt_id x).const_mul (m : ℝ)).cos.neg.div_const (m : ℝ)
        refine h1.congr_deriv ?_
        dsimp; field_simp [hm_pos.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x : ℝ ↦ Real.sin ((m : ℝ) * x)).intervalIntegrable _ _)]
      have harg : (m : ℝ) * (Real.pi / 2) =
          Real.pi / 2 + ((v - k - 1 : ℕ) : ℝ) * Real.pi := by
        dsimp [m]
        rw [show 2 * v - 2 * k - 1 = 2 * (v - k - 1) + 1 by omega]
        push_cast; ring
      rw [harg, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero, neg_zero, zero_div,
        mul_zero, Real.cos_zero, zero_sub, neg_div, neg_neg, one_div]
    rw [hint_sin]
    ring
  · intro k _
    exact (by fun_prop : Continuous fun x : ℝ ↦
      (-1 : ℝ) ^ (v - k - 1) * (Nat.choose (2 * v - 1) k : ℝ) *
        Real.sin (((2 * v - 2 * k - 1 : ℕ) : ℝ) * x)).intervalIntegrable _ _

/-- Eq. (39) in `ℚ`:
$c_{2v, v-1} = 2^{2-2v} \sum_{k=0}^{v-1} \frac{(-1)^{v-k-1}}{2v - 2k - 1} \binom{2v-1}{k}$. -/
theorem genCosecant_two_mul_sub_one_eq_sum_choose {v : ℕ} (hv : 1 ≤ v) :
    genCosecant (2 * (v : ℚ)) (v - 1) =
      (2 : ℚ) ^ (2 - 2 * (v : ℤ)) *
        ∑ k ∈ Finset.range v,
          ((-1 : ℚ) ^ (v - k - 1) / ((2 * v - 2 * k - 1 : ℕ) : ℚ)) *
            (Nat.choose (2 * v - 1) k : ℚ) := by
  apply Rat.cast_injective (α := ℝ)
  have hreal := genCosecant_two_mul_sub_one_eq_sum_choose_real hv
  have hm : ((genCosecant (2 * (v : ℚ)) (v - 1) : ℚ) : ℝ) =
      genCosecant (((2 * (v : ℚ) : ℚ) : ℝ)) (v - 1) :=
    map_genCosecant (Rat.castHom ℝ) (2 * (v : ℚ)) (v - 1)
  rw [Rat.cast_mul, Rat.cast_ofNat] at hm
  rw [hm, hreal]
  push_cast
  rfl

/-- Concrete verification from lines 632–633 of `main.tex`: $c_{10, 4} = 128 / 315$. -/
theorem genCosecant_ten_four : genCosecant (10 : ℚ) 4 = 128 / 315 := by
  have h := genCosecant_two_mul_sub_one_eq_sum_choose (v := 5) (by decide)
  norm_num [Finset.sum_range_succ, Nat.choose] at h
  exact h

/-- Eq. (40): rewriting $c_{2v, v-1}$ from the middle outward as
$c_{2v, v-1} = 2^{2-2v} \binom{2v-1}{v} \sum_{k=0}^{v-1} \frac{(-1)^k}{2k+1}
  \prod_{j=1}^k \frac{1 - j/v}{1 + j/v}$. -/
theorem genCosecant_two_mul_sub_one_eq_choose_mul_sum_prod {v : ℕ} (hv : 1 ≤ v) :
    (genCosecant (2 * (v : ℚ)) (v - 1) : ℝ) =
      (2 : ℝ) ^ (2 - 2 * (v : ℤ)) * (Nat.choose (2 * v - 1) v : ℝ) *
        ∑ k ∈ Finset.range v,
          ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
            ∏ j ∈ Finset.Icc 1 k, (1 - (j : ℝ) / (v : ℝ)) / (1 + (j : ℝ) / (v : ℝ)) := by
  rw [genCosecant_two_mul_sub_one_eq_sum_choose_real hv, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_bij (s := Finset.range v) (t := Finset.range v)
      (fun m _ ↦ v - 1 - m) ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_range] at hm ⊢; omega
  · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
  · intro k hk; rw [Finset.mem_range] at hk
    exact ⟨v - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro m hm
    rw [Finset.mem_range] at hm
    set k := v - 1 - m
    have hk : k < v := by omega
    have hm_eq : m = v - 1 - k := by omega
    have h2m : 2 * v - 2 * m - 1 = 2 * k + 1 := by omega
    have hexp_m : v - m - 1 = k := by omega
    rw [h2m, hexp_m]
    have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hprod_choose :
        (Nat.choose (2 * v - 1) v : ℝ) *
            ∏ j ∈ Finset.Icc 1 k, (1 - (j : ℝ) / (v : ℝ)) / (1 + (j : ℝ) / (v : ℝ)) =
          (Nat.choose (2 * v - 1) m : ℝ) := by
      rw [hm_eq]
      clear_value k
      clear hm h2m hexp_m hm_eq m
      induction k with
      | zero =>
        simp only [Finset.Icc_eq_empty_of_lt (by decide : 1 > 0), Finset.prod_empty, mul_one,
          Nat.sub_zero]
        have hsym := Nat.choose_symm (by omega : v ≤ 2 * v - 1)
        rw [show 2 * v - 1 - v = v - 1 by omega] at hsym
        exact_mod_cast hsym.symm
      | succ k ih =>
        have hk' : k < v := by omega
        rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), ← mul_assoc, ih hk']
        have hstep : (Nat.choose (2 * v - 1) (v - 1 - k) : ℝ) *
            ((1 - ((k + 1 : ℕ) : ℝ) / (v : ℝ)) / (1 + ((k + 1 : ℕ) : ℝ) / (v : ℝ))) =
            (Nat.choose (2 * v - 1) (v - 1 - (k + 1)) : ℝ) := by
          have h1 : (1 - ((k + 1 : ℕ) : ℝ) / (v : ℝ)) / (1 + ((k + 1 : ℕ) : ℝ) / (v : ℝ)) =
              ((v - 1 - k : ℕ) : ℝ) / ((v + 1 + k : ℕ) : ℝ) := by
            have hk_le : 1 + k ≤ v := by omega
            have hnum : (v : ℝ) - ((k + 1 : ℕ) : ℝ) = ((v - 1 - k : ℕ) : ℝ) := by
              rw [Nat.cast_sub (by omega : k ≤ v - 1), Nat.cast_sub hv]; push_cast; ring
            have hden' : (v : ℝ) + ((k + 1 : ℕ) : ℝ) = ((v + 1 + k : ℕ) : ℝ) := by
              push_cast; ring
            rw [← hnum, ← hden']
            field_simp [hv_ne]
          have hchoose_id : (v - 1 - k) * Nat.choose (2 * v - 1) (v - 1 - k) =
              (v + 1 + k) * Nat.choose (2 * v - 1) (v - 1 - (k + 1)) := by
            have hid := Nat.choose_succ_right_eq (2 * v - 1) (v - 1 - (k + 1))
            have heq1 : v - 1 - (k + 1) + 1 = v - 1 - k := by omega
            have heq2 : 2 * v - 1 - (v - 1 - (k + 1)) = v + 1 + k := by omega
            rw [heq1, heq2, mul_comm (Nat.choose (2 * v - 1) (v - 1 - k))] at hid
            rw [hid, mul_comm]
          have hchoose_R := congrArg ((↑) : ℕ → ℝ) hchoose_id
          push_cast at hchoose_R
          have hden_ne : ((v + 1 + k : ℕ) : ℝ) ≠ 0 := by positivity
          rw [h1]
          field_simp [hden_ne]
          push_cast at hchoose_R ⊢
          linarith
        exact hstep
    calc
      ((-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ)) * (Nat.choose (2 * v - 1) m : ℝ)
          = ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
              ((Nat.choose (2 * v - 1) v : ℝ) *
                ∏ j ∈ Finset.Icc 1 k, (1 - (j : ℝ) / (v : ℝ)) / (1 + (j : ℝ) / (v : ℝ))) := by
            rw [hprod_choose]; push_cast; rfl
      _ = (Nat.choose (2 * v - 1) v : ℝ) *
            (((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
              ∏ j ∈ Finset.Icc 1 k, (1 - (j : ℝ) / (v : ℝ)) / (1 + (j : ℝ) / (v : ℝ))) := by ring

/-! ### Alternating sums, Stirling $\beta$ function, and Eqs. (42)–(44) -/

/-- Partial-fraction identity for Eq. (43):
$\frac{(-1)^j}{2j + 1} (j + 1)(j + 2) = \frac{1}{2}(-1)^j j + \frac{5}{4}(-1)^j +
  \frac{3}{4} \frac{(-1)^j}{2j + 1}$. -/
theorem sum_alt_quad_div_odd_eq (v : ℕ) :
    ∑ j ∈ Finset.range v, ((-1 : ℝ) ^ j / (2 * (j : ℝ) + 1)) * (((j : ℝ) + 1) * ((j : ℝ) + 2)) =
      (1 / 2) * (∑ j ∈ Finset.range v, (-1 : ℝ) ^ j * (j : ℝ)) +
        (5 / 4) * (∑ j ∈ Finset.range v, (-1 : ℝ) ^ j) +
        (3 / 4) * (∑ j ∈ Finset.range v, (-1 : ℝ) ^ j / (2 * (j : ℝ) + 1)) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hden : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Closed form for $\sum_{j=0}^{v-1} (-1)^j = \frac{1 - (-1)^v}{2}$. -/
theorem sum_alt_one (v : ℕ) :
    ∑ j ∈ Finset.range v, (-1 : ℝ) ^ j = (1 - (-1 : ℝ) ^ v) / 2 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Closed form for $\sum_{j=0}^{v-1} (-1)^j j = (-1)^{v-1} \lfloor v / 2 \rfloor$ for $v \ge 1$. -/
theorem sum_alt_nat_cast {v : ℕ} (hv : 1 ≤ v) :
    ∑ j ∈ Finset.range v, (-1 : ℝ) ^ j * (j : ℝ) = (-1 : ℝ) ^ (v - 1) * ((v / 2 : ℕ) : ℝ) := by
  induction v with
  | zero => omega
  | succ v ih =>
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · have ih' := ih (Nat.pos_of_ne_zero hv0)
      rw [Finset.sum_range_succ, ih']
      rcases Nat.even_or_odd v with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h1 : (m + m) / 2 = m := by omega
        have h2 : (m + m + 1) / 2 = m := by omega
        have hpow1 : (-1 : ℝ) ^ (m + m - 1) = -1 := by
          rw [show m + m - 1 = 2 * (m - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
        have hpow2 : (-1 : ℝ) ^ (m + m) = 1 := by
          rw [show m + m = 2 * m by omega, pow_mul]; norm_num
        rw [h1, h2, Nat.add_sub_cancel, hpow1, hpow2]
        push_cast; ring
      · have h1 : (2 * m + 1) / 2 = m := by omega
        have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
        have hpow2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
          rw [pow_succ, pow_mul]; norm_num
        have hpow3 : (-1 : ℝ) ^ (2 * m) = 1 := by
          rw [pow_mul]; norm_num
        have hsub0 : 2 * m + 1 - 1 = 2 * m := by omega
        have hsub2 : 2 * m + 1 + 1 - 1 = 2 * m + 1 := by omega
        rw [hsub0, hsub2, h1, h2, hpow2, hpow3]
        push_cast; ring

/-- The Stirling/digamma $\beta$ function on $\mathbb{R}$:
$\beta(x) = \frac{1}{2}(\psi((x + 1)/2) - \psi(x/2))$. -/
noncomputable def stirlingBeta (x : ℝ) : ℝ :=
  (Real.digamma ((x + 1) / 2) - Real.digamma (x / 2)) / 2

/-- Definitional unfolding of `stirlingBeta`. -/
theorem stirlingBeta_def (x : ℝ) :
    stirlingBeta x = (Real.digamma ((x + 1) / 2) - Real.digamma (x / 2)) / 2 := rfl

/-- Step recurrence for `stirlingBeta`: for $x > 0$,
$\beta(x + 1) = \frac{1}{x} - \beta(x)$. -/
theorem stirlingBeta_add_one {x : ℝ} (hx : 0 < x) :
    stirlingBeta (x + 1) = 1 / x - stirlingBeta x := by
  rw [stirlingBeta_def, stirlingBeta_def]
  have harg : (x + 1 + 1) / 2 = x / 2 + 1 := by ring
  have hreg : ∀ m : ℕ, x / 2 ≠ -(m : ℝ) := fun m h ↦ by
    have : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  rw [harg, Real.digamma_apply_add_one hreg]
  field_simp [hx.ne']
  ring

/-- Special value $\beta(1/2) = \pi / 2$. -/
theorem stirlingBeta_one_half : stirlingBeta (1 / 2) = Real.pi / 2 := by
  rw [stirlingBeta_def]
  have hdiff : Real.digamma (3 / 4) - Real.digamma (1 / 4) = Real.pi := by
    have hC := Complex.digamma_one_sub (s := (1 / 4 : ℂ)) fun n hn ↦ by
      have hre := congrArg Complex.re hn
      norm_num at hre
      have hn' : (1 : ℝ) = 4 * (n : ℝ) := by linarith
      have : (1 : ℤ) = 4 * n := by exact_mod_cast hn'
      omega
    have h14 : (1 : ℂ) - 1 / 4 = ((3 / 4 : ℝ) : ℂ) := by push_cast; ring
    have h14' : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; rfl
    have hpi4 : (Real.pi : ℂ) * ((1 / 4 : ℝ) : ℂ) = (((Real.pi / 4 : ℝ)) : ℂ) := by
      push_cast; ring
    rw [h14, h14', Complex.digamma_ofReal, Complex.digamma_ofReal, hpi4] at hC
    have hcot : (Real.pi : ℂ) * Complex.cot (((Real.pi / 4 : ℝ)) : ℂ) = (Real.pi : ℂ) := by
      have hsin4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
      have hsin_ne : Real.sin (Real.pi / 4) ≠ 0 := by rw [hsin4]; positivity
      rw [Complex.cot_eq_cos_div_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four,
        div_self (by rw [← hsin4]; exact_mod_cast hsin_ne), mul_one]
    rw [hcot] at hC
    have hre := congrArg Complex.re hC
    norm_num at hre
    linarith
  rw [show ((1 / 2 : ℝ) + 1) / 2 = 3 / 4 by ring, show (1 / 2 : ℝ) / 2 = 1 / 4 by ring, hdiff]

/-- Exact finite-sum identity (Prudnikov 4.1.3.4 / line 662 of `main.tex`):
$\sum_{j=0}^{v-1} \frac{(-1)^j}{2j + 1} = \frac{\pi}{4} + \frac{(-1)^{v-1}}{2} \beta(v + 1/2)$
for all $v \ge 0$ (where at $v = 0$, $(-1)^{-1}$ is avoided by taking $v \ge 1$, or written via
`(-1 : ℝ) ^ v`). We state it for $v \ge 1$ matching the paper's `(-1)^(v - 1)`. -/
theorem sum_alt_inv_odd_eq_stirlingBeta {v : ℕ} (hv : 1 ≤ v) :
    ∑ j ∈ Finset.range v, (-1 : ℝ) ^ j / (2 * (j : ℝ) + 1) =
      Real.pi / 4 + ((-1 : ℝ) ^ (v - 1) / 2) * stirlingBeta ((v : ℝ) + 1 / 2) := by
  induction v with
  | zero => omega
  | succ v ih =>
    rcases eq_or_ne v 0 with rfl | hv0
    · have h12 : (1 : ℝ) + 1 / 2 = (1 / 2 : ℝ) + 1 := by ring
      rw [Finset.sum_range_one, Nat.sub_self, pow_zero, Nat.cast_one, h12,
        stirlingBeta_add_one (by norm_num), stirlingBeta_one_half]
      ring
    · have hv1 : 1 ≤ v := Nat.pos_of_ne_zero hv0
      have ih' := ih hv1
      rw [Finset.sum_range_succ, ih', Nat.add_sub_cancel]
      have hstep : ((v + 1 : ℕ) : ℝ) + 1 / 2 = ((v : ℝ) + 1 / 2) + 1 := by push_cast; ring
      rw [hstep, stirlingBeta_add_one (by positivity : 0 < (v : ℝ) + 1 / 2)]
      have hsign : (-1 : ℝ) ^ v = -((-1 : ℝ) ^ (v - 1)) := by
        calc
          (-1 : ℝ) ^ v = (-1 : ℝ) ^ (1 + (v - 1)) := by rw [Nat.add_sub_of_le hv1]
          _ = -((-1 : ℝ) ^ (v - 1)) := by rw [pow_add, pow_one]; ring
      have h2v : 1 / ((v : ℝ) + 1 / 2) = 2 / (2 * (v : ℝ) + 1) := by field_simp
      rw [h2v, hsign]
      ring

/-- Rescaled central cosecant ratio $c_{2v, v-1} / (2^{2-2v} \binom{2v-1}{v})$. -/
noncomputable def centralCosecantScaled (v : ℕ) : ℝ :=
  (genCosecant (2 * (v : ℚ)) (v - 1) : ℝ) /
    ((2 : ℝ) ^ (2 - 2 * (v : ℤ)) * (Nat.choose (2 * v - 1) v : ℝ))

/-- Definitional unfolding of `centralCosecantScaled`. -/
theorem centralCosecantScaled_def (v : ℕ) :
    centralCosecantScaled v =
      (genCosecant (2 * (v : ℚ)) (v - 1) : ℝ) /
        ((2 : ℝ) ^ (2 - 2 * (v : ℤ)) * (Nat.choose (2 * v - 1) v : ℝ)) := rfl

private lemma centralCosecantScaled_succ_eq_wallis (k : ℕ) :
    centralCosecantScaled (k + 1) =
      (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) * Real.Wallis.W k := by
  have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
  rw [centralCosecantScaled_def, Real.Wallis.W_eq_factorial_ratio]
  have h15 := gamma_div_gamma_add_half_eq_genCosecant (k + 1) hk1
  have hgam_v : Real.Gamma ((k + 1 : ℕ) : ℝ) = (k.factorial : ℝ) := by
    push_cast; exact Real.Gamma_nat_eq_factorial k
  have hgam_half : Real.Gamma (((k + 1 : ℕ) : ℝ) + 1 / 2) =
      Real.sqrt Real.pi * ((2 * k + 2).factorial : ℝ) /
        (2 ^ (2 * k + 2) * ((k + 1).factorial : ℝ)) := by
    have hrec : ∀ n : ℕ, Real.Gamma ((n : ℝ) + 1 / 2) =
        Real.sqrt Real.pi * ((2 * n).factorial : ℝ) / (2 ^ (2 * n) * (n.factorial : ℝ)) := by
      intro n
      induction n with
      | zero =>
        simp only [Nat.cast_zero, zero_add, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
          mul_one, div_one]
        simpa [one_div] using Real.Gamma_one_half_eq
      | succ n ihn =>
        have harg : ((n + 1 : ℕ) : ℝ) + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 := by push_cast; ring
        rw [harg, Real.Gamma_add_one (by positivity), ihn, Nat.mul_succ, pow_add,
          Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        have hden : 2 ^ (2 * n) * (n.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hden]
        ring
    simpa [Nat.mul_succ] using hrec (k + 1)
  have hchoose_id : (Nat.choose (2 * (k + 1) - 1) (k + 1) : ℝ) *
      ((k + 1).factorial : ℝ) * (k.factorial : ℝ) = ((2 * k + 1).factorial : ℝ) := by
    have hk_le : k + 1 ≤ 2 * k + 1 := by omega
    have heq := Nat.choose_mul_factorial_mul_factorial hk_le
    rw [show 2 * k + 1 - (k + 1) = k by omega] at heq
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    exact_mod_cast heq
  have h2pow : (2 : ℝ) ^ (2 - 2 * ((k + 1 : ℕ) : ℤ)) = ((2 : ℝ) ^ (2 * k))⁻¹ := by
    rw [← zpow_natCast (2 : ℝ) (2 * k), ← zpow_neg]
    congr 1; push_cast; ring
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hc : (genCosecant (2 * ((k + 1 : ℕ) : ℚ)) k : ℝ) =
      (Real.sqrt Real.pi / 2) * (Real.Gamma ((k + 1 : ℕ) : ℝ) /
        Real.Gamma (((k + 1 : ℕ) : ℝ) + 1 / 2)) := by
    have hc0 : (genCosecant (2 * ((k + 1 : ℕ) : ℚ)) (k + 1 - 1) : ℝ) =
        (Real.sqrt Real.pi / 2) * (Real.Gamma ((k + 1 : ℕ) : ℝ) /
          Real.Gamma (((k + 1 : ℕ) : ℝ) + 1 / 2)) := by
      rw [h15]
      field_simp [hpi]
    simpa only [Nat.add_sub_cancel] using hc0
  rw [Nat.add_sub_cancel, hc, hgam_v, hgam_half, h2pow]
  have hfac_k : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfac_k1 : ((k + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
  have hchoose_val : (Nat.choose (2 * (k + 1) - 1) (k + 1) : ℝ) =
      ((2 * k + 1).factorial : ℝ) / (((k + 1).factorial : ℝ) * (k.factorial : ℝ)) := by
    field_simp [hfac_k1, hfac_k]
    exact hchoose_id
  rw [hchoose_val]
  have hfac_2k2 : ((2 * k + 2).factorial : ℝ) =
      (2 * (k : ℝ) + 2) * ((2 * k + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac_2k1' : ((2 * k + 1).factorial : ℝ) =
      (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac_k1' : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac_2k2, hfac_2k1', hfac_k1']
  have h2pow4 : (2 : ℝ) ^ (4 * k) = (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * k) := by
    rw [← pow_add, show 2 * k + 2 * k = 4 * k by ring]
  have h2pow22 : (2 : ℝ) ^ (2 * k + 2) = 4 * (2 : ℝ) ^ (2 * k) := by
    rw [pow_add]; ring
  rw [h2pow4, h2pow22]
  have hfac_2k : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
  have h2k : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  field_simp [hpi, hfac_k, hfac_2k, h2k]
  ring

/-- Two-sided Wallis bounds for `centralCosecantScaled`: for all $v \ge 1$,
$\frac{\pi}{4} \le c_{2v, v-1} / (2^{2-2v} \binom{2v-1}{v}) \le
  \frac{\pi}{4} \cdot \frac{2v}{2v - 1}$. -/
theorem centralCosecantScaled_bounds {v : ℕ} (hv : 1 ≤ v) :
    Real.pi / 4 ≤ centralCosecantScaled v ∧
      centralCosecantScaled v ≤ (Real.pi / 4) * ((2 * (v : ℝ)) / (2 * (v : ℝ) - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
  rw [centralCosecantScaled_succ_eq_wallis]
  have hW_lo := Real.Wallis.le_W k
  have hW_hi := Real.Wallis.W_le k
  have hk_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hfac_pos : (0 : ℝ) < ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) := by positivity
  constructor
  · have h1 : Real.pi / 4 = (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) *
        (((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * (Real.pi / 2)) := by
      have hk2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hk_pos.ne', hk2]; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hW_lo hfac_pos.le
  · have h2 : (Real.pi / 4) * ((2 * ((k + 1 : ℕ) : ℝ)) / (2 * ((k + 1 : ℕ) : ℝ) - 1)) =
        (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) * (Real.pi / 2) := by
      push_cast
      have hne : 2 * ((k : ℝ) + 1) - 1 ≠ 0 := by linarith
      field_simp [hk_pos.ne', hne]
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left hW_hi hfac_pos.le

private lemma isBigO_stirlingBeta_sub :
    (fun v : ℕ ↦ stirlingBeta ((v : ℝ) + 1 / 2) - 1 / (2 * (v : ℝ))) =O[atTop]
      (fun v : ℕ ↦ (1 : ℝ) / (v : ℝ) ^ 2) := by
  have hdiag : (fun x : ℝ ↦ Complex.digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹)
      =O[atTop] (fun x : ℝ ↦ (1 : ℝ) / x ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 / (1 - Real.cos (Real.pi / 2)) ^ 3, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hnorm := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le
      (s := (x : ℂ)) (δ := Real.pi / 2) (by positivity) (by linarith [Real.pi_pos]) (by
        have hx0 : 0 < x := by linarith
        rw [Complex.arg_ofReal_of_nonneg hx0.le, abs_zero]
        linarith [Real.pi_pos])
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hnorm
    have hnorm_rhs : 2 / ((1 - Real.cos (Real.pi / 2)) ^ 3 * x ^ 2) =
        (2 / (1 - Real.cos (Real.pi / 2)) ^ 3) * ‖1 / x ^ 2‖ := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), Real.cos_pi_div_two, sub_zero, one_pow,
        one_mul, one_div]
      ring
    calc
      ‖Complex.digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹‖
          ≤ 2 / ((1 - Real.cos (Real.pi / 2)) ^ 3 * x ^ 2) := hnorm
      _ = (2 / (1 - Real.cos (Real.pi / 2)) ^ 3) * ‖1 / x ^ 2‖ := hnorm_rhs
  have hdiag_re : (fun x : ℝ ↦ Real.digamma x - Real.log x + 1 / (2 * x))
      =O[atTop] (fun x : ℝ ↦ 1 / x ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hdiag
    refine ⟨c, ?_⟩
    filter_upwards [hc, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have h0 : 0 < x := by linarith
    have heq : Complex.re (Complex.digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹) =
        Real.digamma x - Real.log x + 1 / (2 * x) := by
      have hlogC : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log h0.le).symm
      rw [Complex.digamma_ofReal, hlogC]
      norm_cast
      simp [div_eq_mul_inv]
    calc
      ‖Real.digamma x - Real.log x + 1 / (2 * x)‖
          = |Complex.re (Complex.digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹)| := by
            rw [heq, Real.norm_eq_abs]
      _ ≤ ‖Complex.digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹‖ :=
            Complex.abs_re_le_norm _
      _ ≤ c * ‖1 / x ^ 2‖ := hx
  have htend1 : Tendsto (fun v : ℕ ↦ ((v : ℝ) + 3 / 2) / 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)
  have htend2 : Tendsto (fun v : ℕ ↦ ((v : ℝ) + 1 / 2) / 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)
  have hO1 : (fun v : ℕ ↦ Real.digamma (((v : ℝ) + 3 / 2) / 2) -
      Real.log (((v : ℝ) + 3 / 2) / 2) + 1 / (2 * (((v : ℝ) + 3 / 2) / 2))) =O[atTop]
      (fun v : ℕ ↦ 1 / (v : ℝ) ^ 2) := by
    refine (hdiag_re.comp_tendsto htend1).trans ?_
    refine Asymptotics.isBigO_iff.mpr ⟨4, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with v hv
    have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
    have hv3_pos : (0 : ℝ) < ((v : ℝ) + 3 / 2) / 2 := by positivity
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos one_pos (sq_pos_of_pos hv3_pos)),
      abs_of_pos (div_pos one_pos (sq_pos_of_pos hv_pos))]
    have hden : (v : ℝ) ^ 2 / 4 ≤ (((v : ℝ) + 3 / 2) / 2) ^ 2 := by nlinarith
    have hle := one_div_le_one_div_of_le (by positivity) hden
    have heq4 : 1 / ((v : ℝ) ^ 2 / 4) = 4 * (1 / (v : ℝ) ^ 2) := by ring
    exact hle.trans_eq heq4
  have hO2 : (fun v : ℕ ↦ Real.digamma (((v : ℝ) + 1 / 2) / 2) -
      Real.log (((v : ℝ) + 1 / 2) / 2) + 1 / (2 * (((v : ℝ) + 1 / 2) / 2))) =O[atTop]
      (fun v : ℕ ↦ 1 / (v : ℝ) ^ 2) := by
    refine (hdiag_re.comp_tendsto htend2).trans ?_
    refine Asymptotics.isBigO_iff.mpr ⟨4, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with v hv
    have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
    have hv1_pos : (0 : ℝ) < ((v : ℝ) + 1 / 2) / 2 := by positivity
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos one_pos (sq_pos_of_pos hv1_pos)),
      abs_of_pos (div_pos one_pos (sq_pos_of_pos hv_pos))]
    have hden : (v : ℝ) ^ 2 / 4 ≤ (((v : ℝ) + 1 / 2) / 2) ^ 2 := by nlinarith
    have hle := one_div_le_one_div_of_le (by positivity) hden
    have heq4 : 1 / ((v : ℝ) ^ 2 / 4) = 4 * (1 / (v : ℝ) ^ 2) := by ring
    exact hle.trans_eq heq4
  have hlog : (fun v : ℕ ↦ (Real.log (((v : ℝ) + 3 / 2) / 2) -
      Real.log (((v : ℝ) + 1 / 2) / 2)) / 2 - 1 / (2 * (v : ℝ))) =O[atTop]
      (fun v : ℕ ↦ 1 / (v : ℝ) ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨4, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with v hv
    have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
    have harg_eq : Real.log (((v : ℝ) + 3 / 2) / 2) - Real.log (((v : ℝ) + 1 / 2) / 2) =
        Real.log (1 + 1 / ((v : ℝ) + 1 / 2)) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp; ring
    set t := 1 / ((v : ℝ) + 1 / 2)
    have ht_pos : 0 < t := by positivity
    have h1t_pos : 0 < 1 + t := by positivity
    have hlo : t - t ^ 2 ≤ Real.log (1 + t) := by
      have h1 := Real.one_sub_inv_le_log_of_pos h1t_pos
      have h2 : t - t ^ 2 ≤ 1 - (1 + t)⁻¹ := by
        have h1t : 1 - (1 + t)⁻¹ = t / (1 + t) := by
          field_simp [h1t_pos.ne']; ring
        rw [h1t, le_div_iff₀ h1t_pos]
        have h3 : (t - t ^ 2) * (1 + t) = t - t ^ 3 := by ring
        linarith [pow_pos ht_pos 3]
      exact h2.trans h1
    have hhi : Real.log (1 + t) ≤ t := by
      have h1 := Real.log_le_sub_one_of_pos h1t_pos
      linarith
    have hdiff_t : |t / 2 - 1 / (2 * (v : ℝ))| ≤ 1 / (v : ℝ) ^ 2 := by
      have heq : t / 2 - 1 / (2 * (v : ℝ)) = -1 / (4 * (v : ℝ) * ((v : ℝ) + 1 / 2)) := by
        dsimp [t]; field_simp [hv_pos.ne', (by positivity : (v : ℝ) + 1 / 2 ≠ 0)]; ring
      rw [heq, neg_div, abs_neg, abs_one_div, abs_of_pos (by positivity)]
      have hden : (v : ℝ) ^ 2 ≤ 4 * (v : ℝ) * ((v : ℝ) + 1 / 2) := by nlinarith
      exact one_div_le_one_div_of_le (by positivity) hden
    have ht_sq : t ^ 2 / 2 ≤ 1 / (v : ℝ) ^ 2 := by
      dsimp [t]
      rw [div_pow, one_pow, div_div]
      have hden : (v : ℝ) ^ 2 ≤ ((v : ℝ) + 1 / 2) ^ 2 * 2 := by nlinarith
      exact one_div_le_one_div_of_le (by positivity) hden
    have hlog_bd : |Real.log (1 + t) / 2 - t / 2| ≤ t ^ 2 / 2 := by
      rw [abs_le]
      constructor <;> linarith
    rw [harg_eq, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos (sq_pos_of_pos hv_pos))]
    calc
      |Real.log (1 + t) / 2 - 1 / (2 * (v : ℝ))|
          = |(Real.log (1 + t) / 2 - t / 2) + (t / 2 - 1 / (2 * (v : ℝ)))| := by ring_nf
      _ ≤ |Real.log (1 + t) / 2 - t / 2| + |t / 2 - 1 / (2 * (v : ℝ))| := abs_add_le _ _
      _ ≤ t ^ 2 / 2 + 1 / (v : ℝ) ^ 2 := add_le_add hlog_bd hdiff_t
      _ ≤ 1 / (v : ℝ) ^ 2 + 1 / (v : ℝ) ^ 2 := add_le_add ht_sq le_rfl
      _ ≤ 4 * (1 / (v : ℝ) ^ 2) := by linarith [show (0 : ℝ) < 1 / (v : ℝ) ^ 2 by positivity]
  have hinv_diff : (fun v : ℕ ↦ (1 / (2 * (((v : ℝ) + 1 / 2) / 2)) -
      1 / (2 * (((v : ℝ) + 3 / 2) / 2))) / 2) =O[atTop] (fun v : ℕ ↦ 1 / (v : ℝ) ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with v hv
    have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
    have heq : (1 / (2 * (((v : ℝ) + 1 / 2) / 2)) -
        1 / (2 * (((v : ℝ) + 3 / 2) / 2))) / 2 =
        1 / (2 * ((v : ℝ) + 1 / 2) * ((v : ℝ) + 3 / 2)) := by
      have h1 : (v : ℝ) + 1 / 2 ≠ 0 := by positivity
      have h2 : (v : ℝ) + 3 / 2 ≠ 0 := by positivity
      field_simp [h1, h2]; ring
    rw [heq, Real.norm_eq_abs, abs_of_pos (by positivity),
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hden : (v : ℝ) ^ 2 ≤ 2 * ((v : ℝ) + 1 / 2) * ((v : ℝ) + 3 / 2) := by nlinarith
    have hle := one_div_le_one_div_of_le (by positivity) hden
    linarith [show (0 : ℝ) < 1 / (v : ℝ) ^ 2 by positivity]
  have hcomb : (fun v : ℕ ↦ stirlingBeta ((v : ℝ) + 1 / 2) - 1 / (2 * (v : ℝ))) =
      fun v : ℕ ↦
        (1 / 2 : ℝ) * (Real.digamma (((v : ℝ) + 3 / 2) / 2) -
          Real.log (((v : ℝ) + 3 / 2) / 2) + 1 / (2 * (((v : ℝ) + 3 / 2) / 2))) -
        (1 / 2 : ℝ) * (Real.digamma (((v : ℝ) + 1 / 2) / 2) -
          Real.log (((v : ℝ) + 1 / 2) / 2) + 1 / (2 * (((v : ℝ) + 1 / 2) / 2))) +
        ((Real.log (((v : ℝ) + 3 / 2) / 2) - Real.log (((v : ℝ) + 1 / 2) / 2)) / 2 -
          1 / (2 * (v : ℝ))) +
        (1 / (2 * (((v : ℝ) + 1 / 2) / 2)) - 1 / (2 * (((v : ℝ) + 3 / 2) / 2))) / 2 := by
    ext v
    rw [stirlingBeta_def]
    have h1 : ((v : ℝ) + 1 / 2 + 1) / 2 = ((v : ℝ) + 3 / 2) / 2 := by ring
    rw [h1]
    ring
  rw [hcomb]
  exact (((hO1.const_mul_left (1 / 2)).sub (hO2.const_mul_left (1 / 2))).add hlog).add hinv_diff

/-- Leading asymptotic limit from lines 667–668 of `main.tex`:
$\lim_{v \to \infty} c_{2v, v-1} / (2^{2-2v} \binom{2v-1}{v}) = \pi / 4$. -/
theorem tendsto_centralCosecantScaled :
    Tendsto centralCosecantScaled atTop (𝓝 (Real.pi / 4)) := by
  have h1 : Tendsto (fun _ : ℕ ↦ Real.pi / 4) atTop (𝓝 (Real.pi / 4)) := tendsto_const_nhds
  have h2 : Tendsto (fun v : ℕ ↦ (Real.pi / 4) * ((2 * (v : ℝ)) / (2 * (v : ℝ) - 1))) atTop
      (𝓝 ((Real.pi / 4) * 1)) := by
    refine tendsto_const_nhds.mul ?_
    have hdiv : ∀ᶠ v : ℕ in atTop, (2 * (v : ℝ)) / (2 * (v : ℝ) - 1) =
        1 + 1 / (2 * (v : ℝ) - 1) := by
      filter_upwards [eventually_ge_atTop 1] with v hv
      have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
      field_simp [(by linarith : 2 * (v : ℝ) - 1 ≠ 0)]
      ring
    rw [tendsto_congr' hdiv]
    have hlin : Tendsto (fun v : ℕ ↦ 2 * (v : ℝ) - 1) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := exists_nat_ge (b + 1)
      refine ⟨N, fun v hv ↦ ?_⟩
      have hvN : (N : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
      linarith
    have hlim : Tendsto (fun v : ℕ ↦ (1 : ℝ) + 1 / (2 * (v : ℝ) - 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlin)
    simpa using hlim
  rw [mul_one] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with v hv
    exact (centralCosecantScaled_bounds hv).1
  · filter_upwards [eventually_ge_atTop 1] with v hv
    exact (centralCosecantScaled_bounds hv).2

private lemma wallis_two_sided_sharp (k : ℕ) :
    (Real.pi / 2) * (1 - 1 / (4 * (k : ℝ) + 4)) - 2 * Real.pi / (4 * (k : ℝ) + 4) ^ 2 ≤
        Real.Wallis.W k ∧
      Real.Wallis.W k ≤
        (Real.pi / 2) * ((4 * (k : ℝ) + 3) / (4 * (k : ℝ) + 4)) := by
  have hu_mono : Monotone (fun j : ℕ ↦
      Real.Wallis.W j * ((4 * (j : ℝ) + 4) / (4 * (j : ℝ) + 3))) := by
    refine monotone_nat_of_le_succ fun j ↦ ?_
    rw [Real.Wallis.W_succ]
    have hW_pos : 0 < Real.Wallis.W j := Real.Wallis.W_pos j
    have hden_pos : 0 < (2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 3) * (4 * (j : ℝ) + 3) *
        (4 * ((j + 1 : ℕ) : ℝ) + 3) := by positivity
    rw [← sub_nonneg]
    have heq :
        Real.Wallis.W j * ((2 * (j : ℝ) + 2) / (2 * (j : ℝ) + 1) *
            ((2 * (j : ℝ) + 2) / (2 * (j : ℝ) + 3))) *
            ((4 * ((j + 1 : ℕ) : ℝ) + 4) / (4 * ((j + 1 : ℕ) : ℝ) + 3)) -
          Real.Wallis.W j * ((4 * (j : ℝ) + 4) / (4 * (j : ℝ) + 3)) =
        Real.Wallis.W j * (3 * (4 * (j : ℝ) + 4)) /
          ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 3) * (4 * (j : ℝ) + 3) *
            (4 * ((j + 1 : ℕ) : ℝ) + 3)) := by
      push_cast
      have h1 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
      have h2 : 2 * (j : ℝ) + 3 ≠ 0 := by positivity
      have h3 : 4 * (j : ℝ) + 3 ≠ 0 := by positivity
      have h4 : 4 * ((j : ℝ) + 1) + 3 ≠ 0 := by positivity
      field_simp [h1, h2, h3, h4]
      ring
    rw [heq]
    positivity
  have hl_anti : Antitone (fun j : ℕ ↦
      Real.Wallis.W j * ((4 * (j : ℝ) + 2) / (4 * (j : ℝ) + 1))) := by
    refine antitone_nat_of_succ_le fun j ↦ ?_
    rw [Real.Wallis.W_succ]
    have hW_pos : 0 < Real.Wallis.W j := Real.Wallis.W_pos j
    have hden_pos : 0 < (2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 3) * (4 * (j : ℝ) + 1) *
        (4 * ((j + 1 : ℕ) : ℝ) + 1) := by positivity
    rw [← sub_nonneg]
    have heq :
        Real.Wallis.W j * ((4 * (j : ℝ) + 2) / (4 * (j : ℝ) + 1)) -
          Real.Wallis.W j * ((2 * (j : ℝ) + 2) / (2 * (j : ℝ) + 1) *
            ((2 * (j : ℝ) + 2) / (2 * (j : ℝ) + 3))) *
            ((4 * ((j + 1 : ℕ) : ℝ) + 2) / (4 * ((j + 1 : ℕ) : ℝ) + 1)) =
        Real.Wallis.W j * (2 * (2 * (j : ℝ) + 3)) /
          ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 3) * (4 * (j : ℝ) + 1) *
            (4 * ((j + 1 : ℕ) : ℝ) + 1)) := by
      push_cast
      have h1 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
      have h2 : 2 * (j : ℝ) + 3 ≠ 0 := by positivity
      have h3 : 4 * (j : ℝ) + 1 ≠ 0 := by positivity
      have h4 : 4 * ((j : ℝ) + 1) + 1 ≠ 0 := by positivity
      field_simp [h1, h2, h3, h4]
      ring
    rw [heq]
    positivity
  have hu_lim : Tendsto (fun j : ℕ ↦ Real.Wallis.W j * ((4 * (j : ℝ) + 4) / (4 * (j : ℝ) + 3)))
      atTop (𝓝 (Real.pi / 2)) := by
    have hr : Tendsto (fun j : ℕ ↦ (4 * (j : ℝ) + 4) / (4 * (j : ℝ) + 3)) atTop (𝓝 1) := by
      have hdiv : ∀ᶠ j : ℕ in atTop, (4 * (j : ℝ) + 4) / (4 * (j : ℝ) + 3) =
          1 + 1 / (4 * (j : ℝ) + 3) := by
        filter_upwards with j
        have h : 4 * (j : ℝ) + 3 ≠ 0 := by positivity
        field_simp [h]; ring
      rw [tendsto_congr' hdiv]
      have hlin : Tendsto (fun j : ℕ ↦ 4 * (j : ℝ) + 3) atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        obtain ⟨N, hN⟩ := exists_nat_ge b
        refine ⟨N, fun j hj ↦ ?_⟩
        have hjN : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        linarith
      have hsum : Tendsto (fun j : ℕ ↦ (1 : ℝ) + 1 / (4 * (j : ℝ) + 3)) atTop (𝓝 (1 + 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hlin)
      simpa [one_div] using hsum
    simpa only [mul_one] using Real.Wallis.tendsto_W_nhds_pi_div_two.mul hr
  have hl_lim : Tendsto (fun j : ℕ ↦ Real.Wallis.W j * ((4 * (j : ℝ) + 2) / (4 * (j : ℝ) + 1)))
      atTop (𝓝 (Real.pi / 2)) := by
    have hr : Tendsto (fun j : ℕ ↦ (4 * (j : ℝ) + 2) / (4 * (j : ℝ) + 1)) atTop (𝓝 1) := by
      have hdiv : ∀ᶠ j : ℕ in atTop, (4 * (j : ℝ) + 2) / (4 * (j : ℝ) + 1) =
          1 + 1 / (4 * (j : ℝ) + 1) := by
        filter_upwards with j
        have h : 4 * (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp [h]; ring
      rw [tendsto_congr' hdiv]
      have hlin : Tendsto (fun j : ℕ ↦ 4 * (j : ℝ) + 1) atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        obtain ⟨N, hN⟩ := exists_nat_ge b
        refine ⟨N, fun j hj ↦ ?_⟩
        have hjN : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        linarith
      have hsum : Tendsto (fun j : ℕ ↦ (1 : ℝ) + 1 / (4 * (j : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hlin)
      simpa [one_div] using hsum
    simpa only [mul_one] using Real.Wallis.tendsto_W_nhds_pi_div_two.mul hr
  have hu_le : Real.Wallis.W k * ((4 * (k : ℝ) + 4) / (4 * (k : ℝ) + 3)) ≤ Real.pi / 2 :=
    hu_mono.ge_of_tendsto hu_lim k
  have hl_ge : Real.pi / 2 ≤ Real.Wallis.W k * ((4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 1)) :=
    hl_anti.le_of_tendsto hl_lim k
  constructor
  · have hW_lo : (Real.pi / 2) * ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 2)) ≤ Real.Wallis.W k := by
      have h1 : 0 < (4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 2) := by positivity
      calc
        (Real.pi / 2) * ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 2))
            ≤ (Real.Wallis.W k * ((4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 1))) *
                ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_right hl_ge h1.le
        _ = Real.Wallis.W k := by
              have ha : 4 * (k : ℝ) + 1 ≠ 0 := by positivity
              have hb : 4 * (k : ℝ) + 2 ≠ 0 := by positivity
              field_simp [ha, hb]
    have hdiff_le : (Real.pi / 2) * (1 - 1 / (4 * (k : ℝ) + 4)) -
        2 * Real.pi / (4 * (k : ℝ) + 4) ^ 2 ≤
        (Real.pi / 2) * ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 2)) := by
      have h2le : 2 / ((4 * (k : ℝ) + 4) * (4 * (k : ℝ) + 2)) ≤ 4 / (4 * (k : ℝ) + 4) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hsub : ((Real.pi / 2) * (1 - 1 / (4 * (k : ℝ) + 4)) -
            2 * Real.pi / (4 * (k : ℝ) + 4) ^ 2) -
          (Real.pi / 2) * ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 2)) =
          (Real.pi / 2) * (2 / ((4 * (k : ℝ) + 4) * (4 * (k : ℝ) + 2)) -
            4 / (4 * (k : ℝ) + 4) ^ 2) := by
        have ha : 4 * (k : ℝ) + 4 ≠ 0 := by positivity
        have hb : 4 * (k : ℝ) + 2 ≠ 0 := by positivity
        field_simp [ha, hb]; ring
      have hsub' : ((Real.pi / 2) * (1 - 1 / (4 * (k : ℝ) + 4)) -
            2 * Real.pi / (4 * (k : ℝ) + 4) ^ 2) -
          (Real.pi / 2) * ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 2)) ≤ 0 := by
        rw [hsub]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h2le)
      linarith
    exact hdiff_le.trans hW_lo
  · have hpos : 0 < (4 * (k : ℝ) + 3) / (4 * (k : ℝ) + 4) := by positivity
    calc
      Real.Wallis.W k
          = (Real.Wallis.W k * ((4 * (k : ℝ) + 4) / (4 * (k : ℝ) + 3))) *
              ((4 * (k : ℝ) + 3) / (4 * (k : ℝ) + 4)) := by
            have ha : 4 * (k : ℝ) + 3 ≠ 0 := by positivity
            have hb : 4 * (k : ℝ) + 4 ≠ 0 := by positivity
            field_simp [ha, hb]
      _ ≤ (Real.pi / 2) * ((4 * (k : ℝ) + 3) / (4 * (k : ℝ) + 4)) :=
            mul_le_mul_of_nonneg_right hu_le hpos.le

/-- Sharp $O(1/v^2)$ asymptotic for `centralCosecantScaled`:
$c_{2v, v-1} / (2^{2-2v} \binom{2v-1}{v}) = \frac{\pi}{4} + \frac{\pi}{16v} +
  O\left(\frac{1}{v^2}\right)$. -/
theorem isBigO_centralCosecantScaled_sub :
    (fun v : ℕ ↦ centralCosecantScaled v - (Real.pi / 4 + Real.pi / (16 * (v : ℝ)))) =O[atTop]
      (fun v : ℕ ↦ (1 : ℝ) / (v : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.pi, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with v hv
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hv_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [centralCosecantScaled_succ_eq_wallis]
  obtain ⟨hW_lo, hW_hi⟩ := wallis_two_sided_sharp k
  have hfac_pos : 0 ≤ ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) := by positivity
  have h1 : ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) *
      ((Real.pi / 2) * ((4 * (k : ℝ) + 3) / (4 * (k : ℝ) + 4))) -
      (Real.pi / 4 + Real.pi / (16 * ((k + 1 : ℕ) : ℝ))) =
      Real.pi / (16 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by
    push_cast
    have ha : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have hb : 4 * (k : ℝ) + 4 ≠ 0 := by positivity
    have hc : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [ha, hb, hc]; ring
  have h2 : (Real.pi / 4 + Real.pi / (16 * ((k + 1 : ℕ) : ℝ))) -
      ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) *
        ((Real.pi / 2) * (1 - 1 / (4 * (k : ℝ) + 4)) - 2 * Real.pi / (4 * (k : ℝ) + 4) ^ 2) =
      Real.pi / (16 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by
    push_cast
    have ha : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have hb : 4 * (k : ℝ) + 4 ≠ 0 := by positivity
    have hc : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [ha, hb, hc]; ring
  have hub : (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) * Real.Wallis.W k -
      (Real.pi / 4 + Real.pi / (16 * ((k + 1 : ℕ) : ℝ))) ≤
      Real.pi * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hW_hi hfac_pos
    have hstep : Real.pi / (16 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) ≤
        Real.pi * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      push_cast
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpi : 0 ≤ Real.pi := Real.pi_pos.le
      have hpoly : ((k : ℝ) + 1) ^ 2 ≤ 16 * (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by
        nlinarith [sq_nonneg (k : ℝ)]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hpoly hpi
    linarith [h1, hmul, hstep]
  have hlb : - (Real.pi * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) ≤
      (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) * Real.Wallis.W k -
        (Real.pi / 4 + Real.pi / (16 * ((k + 1 : ℕ) : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hW_lo hfac_pos
    have hstep : Real.pi / (16 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) ≤
        Real.pi * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      push_cast
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpi : 0 ≤ Real.pi := Real.pi_pos.le
      have hpoly : ((k : ℝ) + 1) ^ 2 ≤ 16 * (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by
        nlinarith [sq_nonneg (k : ℝ)]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hpoly hpi
    linarith [h2, hmul, hstep]
  rw [Real.norm_eq_abs, abs_le, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact ⟨hlb, hub⟩

/-- Counterexample witnessing that Eq. (42) does not hold as an $O(1/v^2)$ (or even
$o(1)$) asymptotic for `centralCosecantScaled`: along even $v$, the displayed approximation
converges to $\frac{\pi}{4} + \frac{1}{4}$ instead of $\frac{\pi}{4}$. -/
theorem not_isBigO_paper_eq15f :
    ¬ ((fun v : ℕ ↦ centralCosecantScaled v -
          ((∑ j ∈ Finset.range v, (-1 : ℝ) ^ j / (2 * (j : ℝ) + 1)) -
            (1 / (v : ℝ)) * ∑ j ∈ Finset.range v,
              ((-1 : ℝ) ^ j / (2 * (j : ℝ) + 1)) * (((j : ℝ) + 1) * ((j : ℝ) + 2)))) =O[atTop]
        (fun v : ℕ ↦ (1 : ℝ) / (v : ℝ) ^ 2)) := by
  intro hO
  have htend0 : Tendsto (fun v : ℕ ↦ (1 : ℝ) / (v : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop (by decide) |>.comp tendsto_natCast_atTop_atTop)
  have hsub_lim := hO.trans_tendsto htend0
  have hbeta_lim : Tendsto (fun v : ℕ ↦ stirlingBeta ((v : ℝ) + 1 / 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun v : ℕ ↦ 1 / (2 * (v : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    have hd := isBigO_stirlingBeta_sub.trans_tendsto htend0
    have heq : (fun v : ℕ ↦ stirlingBeta ((v : ℝ) + 1 / 2)) =
        fun v : ℕ ↦ (stirlingBeta ((v : ℝ) + 1 / 2) - 1 / (2 * (v : ℝ))) + 1 / (2 * (v : ℝ)) := by
      ext v; ring
    rw [heq]
    simpa using hd.add h0
  have ht_even : Tendsto (fun m : ℕ ↦ 2 * (m + 1)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have heven_diff : Tendsto (fun m : ℕ ↦
      (∑ j ∈ Finset.range (2 * (m + 1)), (-1 : ℝ) ^ j / (2 * (j : ℝ) + 1)) -
        (1 / ((2 * (m + 1) : ℕ) : ℝ)) * ∑ j ∈ Finset.range (2 * (m + 1)),
          ((-1 : ℝ) ^ j / (2 * (j : ℝ) + 1)) * (((j : ℝ) + 1) * ((j : ℝ) + 2)))
      atTop (𝓝 (Real.pi / 4 + 1 / 4)) := by
    have hrew : ∀ m : ℕ,
        (∑ j ∈ Finset.range (2 * (m + 1)), (-1 : ℝ) ^ j / (2 * (j : ℝ) + 1)) -
          (1 / ((2 * (m + 1) : ℕ) : ℝ)) * ∑ j ∈ Finset.range (2 * (m + 1)),
            ((-1 : ℝ) ^ j / (2 * (j : ℝ) + 1)) * (((j : ℝ) + 1) * ((j : ℝ) + 2)) =
        (1 - 3 / (4 * ((2 * (m + 1) : ℕ) : ℝ))) *
          (Real.pi / 4 + ((-1 : ℝ) ^ (2 * (m + 1) - 1) / 2) *
            stirlingBeta (((2 * (m + 1) : ℕ) : ℝ) + 1 / 2)) +
          1 / 4 := by
      intro m
      set v := 2 * (m + 1)
      have hv1 : 1 ≤ v := by dsimp [v]; omega
      rw [sum_alt_quad_div_odd_eq, sum_alt_one, sum_alt_nat_cast hv1,
        sum_alt_inv_odd_eq_stirlingBeta hv1]
      have heven1 : (-1 : ℝ) ^ v = 1 := by dsimp [v]; rw [pow_mul]; norm_num
      have hodd1 : (-1 : ℝ) ^ (v - 1) = -1 := by
        dsimp [v]; rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, pow_succ, pow_mul]; norm_num
      have hdiv2 : ((v / 2 : ℕ) : ℝ) = (v : ℝ) / 2 := by
        dsimp [v]; rw [Nat.mul_div_right _ (by decide)]; push_cast; ring
      have hv_ne : (v : ℝ) ≠ 0 := by positivity
      rw [heven1, hodd1, hdiv2]
      field_simp [hv_ne]
      ring
    simp_rw [hrew]
    have ht1 : Tendsto (fun m : ℕ ↦ 1 - 3 / (4 * ((2 * (m + 1) : ℕ) : ℝ))) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
      rw [Filter.tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := exists_nat_ge b
      refine ⟨N, fun m hm ↦ ?_⟩
      have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      push_cast; linarith
    have hbeta_even : Tendsto (fun m : ℕ ↦
        Real.pi / 4 + ((-1 : ℝ) ^ (2 * (m + 1) - 1) / 2) *
          stirlingBeta (((2 * (m + 1) : ℕ) : ℝ) + 1 / 2)) atTop (𝓝 (Real.pi / 4)) := by
      have hnorm : Tendsto (fun m : ℕ ↦ ((-1 : ℝ) ^ (2 * (m + 1) - 1) / 2) *
          stirlingBeta (((2 * (m + 1) : ℕ) : ℝ) + 1 / 2)) atTop (𝓝 0) := by
        have hb := (hbeta_lim.comp ht_even).const_mul (-1 / 2 : ℝ)
        have hb' : Tendsto (fun m : ℕ ↦ ((-1 : ℝ) ^ (2 * (m + 1) - 1) / 2) *
            stirlingBeta (((2 * (m + 1) : ℕ) : ℝ) + 1 / 2)) atTop (𝓝 (-1 / 2 * 0)) := by
          refine hb.congr fun m ↦ ?_
          dsimp only [Function.comp_apply]
          have hodd1 : (-1 : ℝ) ^ (2 * (m + 1) - 1) = -1 := by
            rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, pow_succ, pow_mul]; norm_num
          rw [hodd1]
        simpa using hb'
      simpa using tendsto_const_nhds.add hnorm
    simpa using (ht1.mul hbeta_even).add tendsto_const_nhds
  have hlim_eq := tendsto_nhds_unique (hsub_lim.comp ht_even)
    ((tendsto_centralCosecantScaled.comp ht_even).sub heven_diff)
  linarith

/-- Counterexample witnessing that Eq. (44) does not hold as an $O(1/v^2)$ asymptotic for
`centralCosecantScaled` because of the opposite sign on the alternating floor term. -/
theorem not_isBigO_paper_eq15h :
    ¬ ((fun v : ℕ ↦ centralCosecantScaled v -
          (Real.pi / 4 + ((-1 : ℝ) ^ (v - 1) / 2) * stirlingBeta ((v : ℝ) + 1 / 2) +
            ((-1 : ℝ) ^ (v - 1) / (2 * (v : ℝ))) * ((v / 2 : ℕ) : ℝ) -
            (5 / (8 * (v : ℝ))) * (1 - (-1 : ℝ) ^ v) +
            (3 / (4 * (v : ℝ))) * (((-1 : ℝ) ^ (v - 1) / 2) *
              stirlingBeta ((v : ℝ) + 1 / 2)))) =O[atTop]
        (fun v : ℕ ↦ (1 : ℝ) / (v : ℝ) ^ 2)) := by
  intro hO
  have htend0 : Tendsto (fun v : ℕ ↦ (1 : ℝ) / (v : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop (by decide) |>.comp tendsto_natCast_atTop_atTop)
  have hsub_lim := hO.trans_tendsto htend0
  have ht_even : Tendsto (fun m : ℕ ↦ 2 * (m + 1)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have hbeta_lim : Tendsto (fun v : ℕ ↦ stirlingBeta ((v : ℝ) + 1 / 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun v : ℕ ↦ 1 / (2 * (v : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    have hd := isBigO_stirlingBeta_sub.trans_tendsto htend0
    have heq : (fun v : ℕ ↦ stirlingBeta ((v : ℝ) + 1 / 2)) =
        fun v : ℕ ↦ (stirlingBeta ((v : ℝ) + 1 / 2) - 1 / (2 * (v : ℝ))) + 1 / (2 * (v : ℝ)) := by
      ext v; ring
    rw [heq]
    simpa using hd.add h0
  have heven_rhs : Tendsto (fun m : ℕ ↦
      Real.pi / 4 + ((-1 : ℝ) ^ (2 * (m + 1) - 1) / 2) *
          stirlingBeta (((2 * (m + 1) : ℕ) : ℝ) + 1 / 2) +
        ((-1 : ℝ) ^ (2 * (m + 1) - 1) / (2 * ((2 * (m + 1) : ℕ) : ℝ))) *
          (((2 * (m + 1)) / 2 : ℕ) : ℝ) -
        (5 / (8 * ((2 * (m + 1) : ℕ) : ℝ))) * (1 - (-1 : ℝ) ^ (2 * (m + 1))) +
        (3 / (4 * ((2 * (m + 1) : ℕ) : ℝ))) * (((-1 : ℝ) ^ (2 * (m + 1) - 1) / 2) *
          stirlingBeta (((2 * (m + 1) : ℕ) : ℝ) + 1 / 2)))
      atTop (𝓝 (Real.pi / 4 - 1 / 4)) := by
    have hrew : ∀ m : ℕ,
        Real.pi / 4 + ((-1 : ℝ) ^ (2 * (m + 1) - 1) / 2) *
            stirlingBeta (((2 * (m + 1) : ℕ) : ℝ) + 1 / 2) +
          ((-1 : ℝ) ^ (2 * (m + 1) - 1) / (2 * ((2 * (m + 1) : ℕ) : ℝ))) *
            (((2 * (m + 1)) / 2 : ℕ) : ℝ) -
          (5 / (8 * ((2 * (m + 1) : ℕ) : ℝ))) * (1 - (-1 : ℝ) ^ (2 * (m + 1))) +
          (3 / (4 * ((2 * (m + 1) : ℕ) : ℝ))) * (((-1 : ℝ) ^ (2 * (m + 1) - 1) / 2) *
            stirlingBeta (((2 * (m + 1) : ℕ) : ℝ) + 1 / 2)) =
        (Real.pi / 4 - 1 / 4) -
          ((1 / 2 + 3 / (8 * ((2 * (m + 1) : ℕ) : ℝ))) *
            stirlingBeta (((2 * (m + 1) : ℕ) : ℝ) + 1 / 2)) := by
      intro m
      set v := 2 * (m + 1)
      have heven1 : (-1 : ℝ) ^ v = 1 := by dsimp [v]; rw [pow_mul]; norm_num
      have hodd1 : (-1 : ℝ) ^ (v - 1) = -1 := by
        dsimp [v]; rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, pow_succ, pow_mul]; norm_num
      have hdiv2 : ((v / 2 : ℕ) : ℝ) = (v : ℝ) / 2 := by
        dsimp [v]; rw [Nat.mul_div_right _ (by decide)]; push_cast; ring
      have hv_ne : (v : ℝ) ≠ 0 := by positivity
      rw [heven1, hodd1, hdiv2]
      field_simp [hv_ne]
      ring
    simp_rw [hrew]
    have hcoeff : Tendsto (fun m : ℕ ↦ 1 / 2 + 3 / (8 * ((2 * (m + 1) : ℕ) : ℝ))) atTop
        (𝓝 (1 / 2 + 0)) := by
      refine tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_)
      rw [Filter.tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := exists_nat_ge b
      refine ⟨N, fun m hm ↦ ?_⟩
      have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      push_cast; linarith
    simpa using tendsto_const_nhds.sub (hcoeff.mul (hbeta_lim.comp ht_even))
  have hlim_eq := tendsto_nhds_unique (hsub_lim.comp ht_even)
    ((tendsto_centralCosecantScaled.comp ht_even).sub heven_rhs)
  linarith

end Papers.arxiv_1702_04090

end
