module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Frank, "Interpolating Between Choices
   for the Approximate Intermediate Value Theorem", arXiv:1701.02227 (v3,
   InterpolatingIVT-dec2017b.tex; published in Logical Methods in Computer Science 16(3), 2020,
   DOI: 10.23638/LMCS-16(3:5)2020), https://arxiv.org/abs/1701.02227. Original paper copyright
   (c) 2017 Matthew Frank, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Papers.arxiv_1701_02227.Algorithm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Piecewise-Polynomial Examples for Interpolating Bisection

This module formalizes Section 3 (*Comments and Examples*) of Matthew Frank, *Interpolating
Between Choices for the Approximate Intermediate Value Theorem* (`arXiv:1701.02227v3`, staged
source `InterpolatingIVT-dec2017b.tex`), analyzing the piecewise-polynomial function

$$f(x) = \min\left(\frac{1 + 6 x^2}{7},\; 8 + 9 x\right)$$

on `[-1, 1]` for both tolerances `ε = 1 / 3` (left figure) and `ε = 1 / 2` (right figure).

In particular:
* `f` is continuous on `[-1, 1]` with `f(-1) = -1 < 0 < 1 = f(1)`, `f(0) = 1/7`, and exact root
  `x = -8/9`.
* For `ε = 1/3`, the limit `c` lies strictly inside `(-0.88945, -0.88935)` (rounding at four
  decimal places to `-0.8894`), differs from the exact root `-8/9`, and satisfies `|f c| < 1/3`.
* For `ε = 1/2`, the interpolation weight saturates at `d_n = 1` for every `n ≥ 3`, so the left
  endpoint freezes at `a_n = -1027 / 1372 ≈ -0.748542` for all `n ≥ 3`. Consequently, the exact
  limit is `c = -1027 / 1372`, where `f c = 4105379 / 6588344 > 1/2 = ε`.
  Taking `δ = 1/8` and `m = 6`, we verify explicitly that `|x - c| < 1/8` implies
  `|f x - f c| < 1/2`, `|c - c_6| < 1/16`, `(b - a) / 2^6 < 1/16`, and the disjunctive bisection
  invariant (**Claim 2.1**) at `m = 6` is witnessed by an earlier midpoint `c_1 = 0`
  (`|f c_1| = 1/7 < 1/2`) rather than the limit `c`.

## Main declarations

* `Papers.arxiv_1701_02227.frankExampleFn`: the piecewise polynomial
  `f(x) = min ((1 + 6 x^2) / 7) (8 + 9 x)`.
* `Papers.arxiv_1701_02227.frankExampleFn_continuous`: global continuity of `frankExampleFn`.
* `Papers.arxiv_1701_02227.frankExampleFn_neg_one`, `Papers.arxiv_1701_02227.frankExampleFn_one`,
  `Papers.arxiv_1701_02227.frankExampleFn_zero`, `Papers.arxiv_1701_02227.frankExampleFn_root`:
  exact values `f(-1) = -1`, `f(1) = 1`, `f(0) = 1/7`, `f(-8/9) = 0`.
* `Papers.arxiv_1701_02227.frankExample_first_midpoint`: for any tolerance `ε`,
  `(c_1, f(c_1)) = (0, 1/7)`.
* `Papers.arxiv_1701_02227.frankExample_left_limit_bounds`,
  `Papers.arxiv_1701_02227.frankExample_left_limit_ne_root`,
  `Papers.arxiv_1701_02227.frankExample_left_abs_limit_lt`: analysis of the `ε = 1/3` trajectory.
* `Papers.arxiv_1701_02227.frankExample_right_weight_eq_one_of_ge_three`,
  `Papers.arxiv_1701_02227.frankExample_right_left_eq_of_ge_three`,
  `Papers.arxiv_1701_02227.frankExample_right_limit_eq`,
  `Papers.arxiv_1701_02227.frankExample_right_val_limit_gt_eps`: analysis of the `ε = 1/2`
  trajectory, proving the exact limit `c = -1027 / 1372` and `f c > 1/2`.
* `Papers.arxiv_1701_02227.frankExample_right_continuity_delta`,
  `Papers.arxiv_1701_02227.frankExample_right_m6_bounds`,
  `Papers.arxiv_1701_02227.frankExample_right_claim_m6`: verification of the `δ = 1/8`, `m = 6`
  continuity witness for Claim 2.1.
* `Papers.arxiv_1701_02227.frankExample_nonVacuity_witness`,
  `Papers.arxiv_1701_02227.frankExample_nonStrict_witness`: concrete non-degenerate intended-domain
  witnesses for `Papers.arxiv_1701_02227.approx_intermediate_value_strict` (**Theorem 1.1**) and
  `Papers.arxiv_1701_02227.approx_intermediate_value_nonStrict`.

## Source correspondence

* Section 3, example function, endpoints, and first midpoint
  (`InterpolatingIVT-dec2017b.tex`, lines 167–168): `Papers.arxiv_1701_02227.frankExampleFn`,
  `Papers.arxiv_1701_02227.frankExampleFn_continuous`,
  `Papers.arxiv_1701_02227.frankExampleFn_neg_one`, `Papers.arxiv_1701_02227.frankExampleFn_one`,
  `Papers.arxiv_1701_02227.frankExampleFn_zero`, `Papers.arxiv_1701_02227.frankExampleFn_root`,
  `Papers.arxiv_1701_02227.frankExample_first_midpoint`.
* Section 3, left example `ε = 1/3` (`InterpolatingIVT-dec2017b.tex`, lines 168–169):
  `Papers.arxiv_1701_02227.frankExample_left_limit_bounds`,
  `Papers.arxiv_1701_02227.frankExample_left_limit_ne_root`,
  `Papers.arxiv_1701_02227.frankExample_left_abs_limit_lt`.
* Section 3, right example `ε = 1/2` (`InterpolatingIVT-dec2017b.tex`, lines 171–173):
  `Papers.arxiv_1701_02227.frankExample_right_weight_eq_one_of_ge_three`,
  `Papers.arxiv_1701_02227.frankExample_right_left_eq_of_ge_three`,
  `Papers.arxiv_1701_02227.frankExample_right_limit_eq`,
  `Papers.arxiv_1701_02227.frankExample_right_val_limit_eq`,
  `Papers.arxiv_1701_02227.frankExample_right_val_limit_gt_eps`,
  `Papers.arxiv_1701_02227.frankExample_right_continuity_delta`,
  `Papers.arxiv_1701_02227.frankExample_right_m6_bounds`,
  `Papers.arxiv_1701_02227.frankExample_right_claim_m6`.
-/

public section

namespace Papers.arxiv_1701_02227

open Filter Set

/-- The piecewise-polynomial example function
`f(x) = min ((1 + 6 * x^2) / 7) (8 + 9 * x)`. -/
noncomputable def frankExampleFn (x : ℝ) : ℝ :=
  min ((1 + 6 * x ^ 2) / 7) (8 + 9 * x)

/-- Unfolding equation for `frankExampleFn`. -/
theorem frankExampleFn_def (x : ℝ) :
    frankExampleFn x = min ((1 + 6 * x ^ 2) / 7) (8 + 9 * x) := by
  rw [frankExampleFn]

/-- `frankExampleFn` is continuous everywhere on `ℝ`. -/
theorem frankExampleFn_continuous : Continuous frankExampleFn := by
  have h : frankExampleFn = fun x ↦ min ((1 + 6 * x ^ 2) / 7) (8 + 9 * x) := by
    ext x
    exact frankExampleFn_def x
  rw [h]
  fun_prop

@[simp, grind =]
theorem frankExampleFn_neg_one : frankExampleFn (-1) = -1 := by
  rw [frankExampleFn_def]
  norm_num

@[simp, grind =]
theorem frankExampleFn_one : frankExampleFn 1 = 1 := by
  rw [frankExampleFn_def]
  norm_num

@[simp, grind =]
theorem frankExampleFn_zero : frankExampleFn 0 = 1 / 7 := by
  rw [frankExampleFn_def]
  norm_num

/-- `frankExampleFn` has an exact zero at `x = -8 / 9`. -/
@[simp, grind =]
theorem frankExampleFn_root : frankExampleFn (-(8 / 9 : ℝ)) = 0 := by
  rw [frankExampleFn_def]
  norm_num

/-- On `[-1, 1]`, for any tolerance `ε`, the initial midpoint is `c_1 = 0` with
`frankExampleFn c_1 = 1 / 7`. -/
theorem frankExample_first_midpoint (ε : ℝ) :
    interpMid frankExampleFn (-1) 1 ε 1 = 0 ∧
      frankExampleFn (interpMid frankExampleFn (-1) 1 ε 1) = 1 / 7 := by
  have hc1 : interpMid frankExampleFn (-1) 1 ε 1 = 0 := by
    rw [interpMid_one]
    norm_num
  exact ⟨hc1, by rw [hc1, frankExampleFn_zero]⟩

/-- For `x ∈ [-4 / 5, 1]`, the quadratic branch `(1 + 6 x^2) / 7` is active in
`frankExampleFn`. -/
theorem frankExampleFn_eq_quad_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (-(4 / 5 : ℝ)) 1) :
    frankExampleFn x = (1 + 6 * x ^ 2) / 7 := by
  rw [frankExampleFn_def, min_eq_left]
  have hprod : 0 ≤ (x + 4 / 5) * (11 - x) :=
    mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
  linarith [hx.1]

/-- For `x ≤ -41 / 50`, the linear branch `8 + 9 x` is active in `frankExampleFn`. -/
theorem frankExampleFn_eq_linear_of_le {x : ℝ} (hx : x ≤ -(41 / 50 : ℝ)) :
    frankExampleFn x = 8 + 9 * x := by
  rw [frankExampleFn_def, min_eq_right]
  have hsq : (0 : ℝ) ≤ (21 / 4 - x) ^ 2 - (607 / 100 : ℝ) ^ 2 := by nlinarith
  nlinarith

private lemma step_endpoints_of_eq {f : ℝ → ℝ} {a b ε u v w : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (ha : interpLeft f a b ε n = u) (hb : interpRight f a b ε n = v)
    (hd : interpWeight f a b ε n = w) :
    interpLeft f a b ε (n + 1) = (u + v) / 2 - w * (b - a) / (2 : ℝ) ^ n ∧
      interpRight f a b ε (n + 1) = v - w * (b - a) / (2 : ℝ) ^ n := by
  refine ⟨?_, ?_⟩
  · rw [interpLeft_succ f a b ε hn, interpMid_def, ha, hb, hd]
  · rw [interpRight_succ f a b ε hn, hb, hd]

private lemma interpWeight_eq_of_endpoints {f : ℝ → ℝ} {a b ε u v m val w : ℝ} {n : ℕ}
    (ha : interpLeft f a b ε n = u) (hb : interpRight f a b ε n = v)
    (hm : (u + v) / 2 = m) (hval : f m = val)
    (hw : max 0 (min (1 / 2 + val / ε) 1) = w) :
    interpWeight f a b ε n = w := by
  rw [interpWeight_def, interpMid_def, ha, hb, hm, hval, hw]

section LeftExample

private lemma left_iter_seven :
    interpLeft frankExampleFn (-1) 1 (1 / 3) 7 = -(6493 / 7168 : ℝ) ∧
      interpRight frankExampleFn (-1) 1 (1 / 3) 7 = -(6269 / 7168 : ℝ) := by
  have ha1 : interpLeft frankExampleFn (-1) 1 (1 / 3) 1 = -1 := interpLeft_one _ _ _ _
  have hb1 : interpRight frankExampleFn (-1) 1 (1 / 3) 1 = 1 := interpRight_one _ _ _ _
  have hd1 : interpWeight frankExampleFn (-1) 1 (1 / 3) 1 = 13 / 14 :=
    interpWeight_eq_of_endpoints ha1 hb1 (show ((-1 : ℝ) + 1) / 2 = 0 by norm_num)
      frankExampleFn_zero (by norm_num)
  obtain ⟨ha2, hb2⟩ := step_endpoints_of_eq (by decide) ha1 hb1 hd1
  norm_num at ha2 hb2
  have hd2 : interpWeight frankExampleFn (-1) 1 (1 / 3) 2 = 1 :=
    interpWeight_eq_of_endpoints ha2 hb2
      (show (-(13 / 14 : ℝ) + 1 / 14) / 2 = -(3 / 7 : ℝ) by norm_num)
      (frankExampleFn_eq_quad_of_mem_Icc (by norm_num)) (by norm_num)
  obtain ⟨ha3, hb3⟩ := step_endpoints_of_eq (by decide) ha2 hb2 hd2
  norm_num at ha3 hb3
  have hd3 : interpWeight frankExampleFn (-1) 1 (1 / 3) 3 = 1 :=
    interpWeight_eq_of_endpoints ha3 hb3
      (show (-(13 / 14 : ℝ) + -(3 / 7 : ℝ)) / 2 = -(19 / 28 : ℝ) by norm_num)
      (frankExampleFn_eq_quad_of_mem_Icc (by norm_num)) (by norm_num)
  obtain ⟨ha4, hb4⟩ := step_endpoints_of_eq (by decide) ha3 hb3 hd3
  norm_num at ha4 hb4
  have hd4 : interpWeight frankExampleFn (-1) 1 (1 / 3) 4 = 1 :=
    interpWeight_eq_of_endpoints ha4 hb4
      (show (-(13 / 14 : ℝ) + -(19 / 28 : ℝ)) / 2 = -(45 / 56 : ℝ) by norm_num)
      (frankExampleFn_def _) (by norm_num)
  obtain ⟨ha5, hb5⟩ := step_endpoints_of_eq (by decide) ha4 hb4 hd4
  norm_num at ha5 hb5
  have hd5 : interpWeight frankExampleFn (-1) 1 (1 / 3) 5 = 1 :=
    interpWeight_eq_of_endpoints ha5 hb5
      (show (-(13 / 14 : ℝ) + -(45 / 56 : ℝ)) / 2 = -(97 / 112 : ℝ) by norm_num)
      (frankExampleFn_eq_linear_of_le (by norm_num)) (by norm_num)
  obtain ⟨ha6, hb6⟩ := step_endpoints_of_eq (by decide) ha5 hb5 hd5
  norm_num at ha6 hb6
  have hd6 : interpWeight frankExampleFn (-1) 1 (1 / 3) 6 = 61 / 224 :=
    interpWeight_eq_of_endpoints ha6 hb6
      (show (-(13 / 14 : ℝ) + -(97 / 112 : ℝ)) / 2 = -(201 / 224 : ℝ) by norm_num)
      (frankExampleFn_eq_linear_of_le (by norm_num)) (by norm_num)
  obtain ⟨ha7, hb7⟩ := step_endpoints_of_eq (by decide) ha6 hb6 hd6
  norm_num at ha7 hb7
  exact ⟨ha7, hb7⟩

private lemma left_linear_step {n : ℕ} (hn : 7 ≤ n) {L U L' U' : ℝ}
    (ha : interpLeft frankExampleFn (-1) 1 (1 / 3) n ∈ Icc L U)
    (hL7 : -(6493 / 7168 : ℝ) ≤ L)
    (hU7 : U + 2 / (2 : ℝ) ^ (n - 1) ≤ -(6269 / 7168 : ℝ))
    (hL' : L' ≤ (1 - 27 * (2 / (2 : ℝ) ^ n)) * L +
      (2 / (2 : ℝ) ^ n) * (-(47 / 2 : ℝ) - 27 * (2 / (2 : ℝ) ^ n)))
    (hU' : (1 - 27 * (2 / (2 : ℝ) ^ n)) * U +
      (2 / (2 : ℝ) ^ n) * (-(47 / 2 : ℝ) - 27 * (2 / (2 : ℝ) ^ n)) ≤ U') :
    interpLeft frankExampleFn (-1) 1 (1 / 3) (n + 1) ∈ Icc L' U' := by
  have hn1 : 1 ≤ n := by omega
  set a_n := interpLeft frankExampleFn (-1) 1 (1 / 3) n
  set b_n := interpRight frankExampleFn (-1) 1 (1 / 3) n
  set c_n := interpMid frankExampleFn (-1) 1 (1 / 3) n
  set s : ℝ := 2 / (2 : ℝ) ^ n
  have hlen : b_n - a_n = 2 / (2 : ℝ) ^ (n - 1) := by
    have h := interpRight_sub_interpLeft frankExampleFn (-1) 1 (1 / 3) hn1
    change b_n - a_n = (1 - (-1 : ℝ)) / (2 : ℝ) ^ (n - 1) at h
    linarith
  have hhalf : c_n - a_n = s := by
    have h := interpMid_sub_interpLeft frankExampleFn (-1) 1 (1 / 3) hn1
    change c_n - a_n = (1 - (-1 : ℝ)) / (2 : ℝ) ^ n at h
    dsimp only [s]
    linarith
  have hc_lo : -(6493 / 7168 : ℝ) ≤ c_n := by
    have hs : 0 ≤ s := by positivity
    linarith [ha.1]
  have hc_hi : c_n ≤ -(6269 / 7168 : ℝ) := by
    have hs : 0 ≤ s := by positivity
    have h2 : 2 * s = 2 / (2 : ℝ) ^ (n - 1) := by
      dsimp only [s]
      rw [show (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 from by
        conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]]
      ring
    linarith [ha.2]
  have hfcn : frankExampleFn c_n = 8 + 9 * c_n :=
    frankExampleFn_eq_linear_of_le (by linarith)
  have habs : |frankExampleFn c_n| ≤ (1 / 3 : ℝ) / 2 := by
    rw [hfcn, abs_le]
    constructor <;> linarith
  have hdn : interpWeight frankExampleFn (-1) 1 (1 / 3) n = 49 / 2 + 27 * c_n := by
    rw [interpWeight_eq_of_abs_le frankExampleFn (-1) 1 (1 / 3) (by norm_num) habs, hfcn]
    ring
  have ha_succ : interpLeft frankExampleFn (-1) 1 (1 / 3) (n + 1) =
      (1 - 27 * s) * a_n + s * (-(47 / 2 : ℝ) - 27 * s) := by
    rw [interpLeft_succ frankExampleFn (-1) 1 (1 / 3) hn1]
    have hc_eq : c_n = a_n + s := by linarith [hhalf]
    have hs_def : s = 2 / (2 : ℝ) ^ n := rfl
    have hshift :
        interpWeight frankExampleFn (-1) 1 (1 / 3) n * (1 - (-1 : ℝ)) / (2 : ℝ) ^ n =
          (49 / 2 + 27 * (a_n + s)) * s := by
      rw [hdn, hc_eq, hs_def]
      ring
    dsimp only [a_n, c_n] at hc_eq hshift ⊢
    rw [hshift, hc_eq]
    ring
  have hpow : (128 : ℝ) ≤ (2 : ℝ) ^ n := by
    have h2 : (2 : ℝ) ^ 7 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    norm_num at h2 ⊢
    exact h2
  have hs_le : s ≤ 1 / 64 := by
    rw [show s = 2 / (2 : ℝ) ^ n from rfl, div_le_iff₀ (by positivity)]
    linarith
  have hmono : 0 ≤ 1 - 27 * s := by linarith
  have hlo_step :
      (1 - 27 * s) * L + s * (-(47 / 2 : ℝ) - 27 * s) ≤
        (1 - 27 * s) * a_n + s * (-(47 / 2 : ℝ) - 27 * s) := by
    nlinarith [ha.1]
  have hhi_step :
      (1 - 27 * s) * a_n + s * (-(47 / 2 : ℝ) - 27 * s) ≤
        (1 - 27 * s) * U + s * (-(47 / 2 : ℝ) - 27 * s) := by
    nlinarith [ha.2]
  rw [ha_succ]
  exact ⟨hL'.trans hlo_step, hhi_step.trans hU'⟩

private lemma left_iter_seventeen :
    interpLeft frankExampleFn (-1) 1 (1 / 3) 17 ∈ Icc (-(889393 / 1000000 : ℝ))
      (-(889384 / 1000000 : ℝ)) ∧
      interpRight frankExampleFn (-1) 1 (1 / 3) 17 ≤ -(889353 / 1000000 : ℝ) := by
  have h7 : interpLeft frankExampleFn (-1) 1 (1 / 3) 7 ∈
      Icc (-(6493 / 7168 : ℝ)) (-(6493 / 7168 : ℝ)) := by
    rw [left_iter_seven.1]
    exact ⟨le_rfl, le_rfl⟩
  have h8 := left_linear_step (by decide) h7 (by norm_num) (by norm_num)
    (by norm_num : -(897464 / 1000000 : ℝ) ≤ _) (by norm_num : _ ≤ -(897463 / 1000000 : ℝ))
  have h9 := left_linear_step (by decide) h8 (by norm_num) (by norm_num)
    (by norm_num : -(893397 / 1000000 : ℝ) ≤ _) (by norm_num : _ ≤ -(893396 / 1000000 : ℝ))
  have h10 := left_linear_step (by decide) h9 (by norm_num) (by norm_num)
    (by norm_num : -(891381 / 1000000 : ℝ) ≤ _) (by norm_num : _ ≤ -(891379 / 1000000 : ℝ))
  have h11 := left_linear_step (by decide) h10 (by norm_num) (by norm_num)
    (by norm_num : -(890377 / 1000000 : ℝ) ≤ _) (by norm_num : _ ≤ -(890374 / 1000000 : ℝ))
  have h12 := left_linear_step (by decide) h11 (by norm_num) (by norm_num)
    (by norm_num : -(889876 / 1000000 : ℝ) ≤ _) (by norm_num : _ ≤ -(889872 / 1000000 : ℝ))
  have h13 := left_linear_step (by decide) h12 (by norm_num) (by norm_num)
    (by norm_num : -(889626 / 1000000 : ℝ) ≤ _) (by norm_num : _ ≤ -(889621 / 1000000 : ℝ))
  have h14 := left_linear_step (by decide) h13 (by norm_num) (by norm_num)
    (by norm_num : -(889501 / 1000000 : ℝ) ≤ _) (by norm_num : _ ≤ -(889495 / 1000000 : ℝ))
  have h15 := left_linear_step (by decide) h14 (by norm_num) (by norm_num)
    (by norm_num : -(889439 / 1000000 : ℝ) ≤ _) (by norm_num : _ ≤ -(889432 / 1000000 : ℝ))
  have h16 := left_linear_step (by decide) h15 (by norm_num) (by norm_num)
    (by norm_num : -(889408 / 1000000 : ℝ) ≤ _) (by norm_num : _ ≤ -(889400 / 1000000 : ℝ))
  have h17 := left_linear_step (by decide) h16 (by norm_num) (by norm_num)
    (by norm_num : -(889393 / 1000000 : ℝ) ≤ _) (by norm_num : _ ≤ -(889384 / 1000000 : ℝ))
  have hlen17 := interpRight_sub_interpLeft frankExampleFn (-1) 1 (1 / 3) (n := 17) (by decide)
  refine ⟨h17, ?_⟩
  have hle : interpRight frankExampleFn (-1) 1 (1 / 3) 17 =
      interpLeft frankExampleFn (-1) 1 (1 / 3) 17 + (1 - (-1 : ℝ)) / (2 : ℝ) ^ 16 := by
    linarith
  rw [hle]
  linarith [h17.2]

/-- For `frankExampleFn` on `[-1, 1]` with `ε = 1 / 3`, the interpolating limit `c` lies strictly
inside `(-0.88945, -0.88935)`, rounding to `-0.8894` at four decimal places. -/
theorem frankExample_left_limit_bounds :
    interpLimit frankExampleFn (-1) 1 (1 / 3) ∈
      Ioo (-(88945 / 100000 : ℝ)) (-(88935 / 100000 : ℝ)) := by
  have hmem := interpLimit_mem_interpInterval frankExampleFn (-1) 1 (1 / 3)
    (by norm_num) (m := 17) (by decide)
  obtain ⟨hL, hR⟩ := left_iter_seventeen
  exact ⟨by linarith [hmem.1, hL.1], by linarith [hmem.2, hR]⟩

/-- For `frankExampleFn` on `[-1, 1]` with `ε = 1 / 3`, the interpolating limit `c` lies strictly
below the exact root `-8 / 9`, and hence `c ≠ -8 / 9`. -/
theorem frankExample_left_limit_ne_root :
    interpLimit frankExampleFn (-1) 1 (1 / 3) ≠ -(8 / 9 : ℝ) := by
  have hb := frankExample_left_limit_bounds.2
  linarith

/-- For `frankExampleFn` on `[-1, 1]` with `ε = 1 / 3`, the value at the limit `c` satisfies
`|f(c)| < 1 / 3`. -/
theorem frankExample_left_abs_limit_lt :
    |frankExampleFn (interpLimit frankExampleFn (-1) 1 (1 / 3))| < 1 / 3 := by
  have hb := frankExample_left_limit_bounds
  rw [frankExampleFn_eq_linear_of_le (by linarith [hb.2]), abs_lt]
  constructor <;> linarith [hb.1, hb.2]

end LeftExample

section RightExample

private lemma right_iter_three :
    interpLeft frankExampleFn (-1) 1 (1 / 2) 3 = -(1027 / 1372 : ℝ) ∧
      interpRight frankExampleFn (-1) 1 (1 / 2) 3 = -(341 / 1372 : ℝ) := by
  have ha1 : interpLeft frankExampleFn (-1) 1 (1 / 2) 1 = -1 := interpLeft_one _ _ _ _
  have hb1 : interpRight frankExampleFn (-1) 1 (1 / 2) 1 = 1 := interpRight_one _ _ _ _
  have hd1 : interpWeight frankExampleFn (-1) 1 (1 / 2) 1 = 11 / 14 :=
    interpWeight_eq_of_endpoints ha1 hb1 (show ((-1 : ℝ) + 1) / 2 = 0 by norm_num)
      frankExampleFn_zero (by norm_num)
  obtain ⟨ha2, hb2⟩ := step_endpoints_of_eq (by decide) ha1 hb1 hd1
  norm_num at ha2 hb2
  have hd2 : interpWeight frankExampleFn (-1) 1 (1 / 2) 2 = 635 / 686 :=
    interpWeight_eq_of_endpoints ha2 hb2
      (show (-(11 / 14 : ℝ) + 3 / 14) / 2 = -(2 / 7 : ℝ) by norm_num)
      (frankExampleFn_eq_quad_of_mem_Icc (by norm_num)) (by norm_num)
  obtain ⟨ha3, hb3⟩ := step_endpoints_of_eq (by decide) ha2 hb2 hd2
  norm_num at ha3 hb3
  exact ⟨ha3, hb3⟩

private lemma right_invariant_of_ge_three {n : ℕ} (hn : 3 ≤ n) :
    interpLeft frankExampleFn (-1) 1 (1 / 2) n = -(1027 / 1372 : ℝ) ∧
      interpRight frankExampleFn (-1) 1 (1 / 2) n ≤ -(341 / 1372 : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact ⟨right_iter_three.1, right_iter_three.2.le⟩
  | succ k hk ih =>
    have hk1 : 1 ≤ k := by omega
    have hle : interpLeft frankExampleFn (-1) 1 (1 / 2) k ≤
        interpRight frankExampleFn (-1) 1 (1 / 2) k :=
      interpLeft_le_interpRight frankExampleFn (-1) 1 (1 / 2) (by norm_num) hk1
    have hcm_lo : -(1027 / 1372 : ℝ) ≤ interpMid frankExampleFn (-1) 1 (1 / 2) k := by
      rw [interpMid_def]
      linarith [ih.1]
    have hcm_hi : interpMid frankExampleFn (-1) 1 (1 / 2) k ≤ -(171 / 343 : ℝ) := by
      rw [interpMid_def]
      linarith [ih.1, ih.2]
    have hfcm : frankExampleFn (interpMid frankExampleFn (-1) 1 (1 / 2) k) =
        (1 + 6 * (interpMid frankExampleFn (-1) 1 (1 / 2) k) ^ 2) / 7 :=
      frankExampleFn_eq_quad_of_mem_Icc ⟨by linarith, by linarith⟩
    have hfgt : (1 / 2 : ℝ) / 2 <
        frankExampleFn (interpMid frankExampleFn (-1) 1 (1 / 2) k) := by
      rw [hfcm]
      have hsq : (171 / 343 : ℝ) ^ 2 ≤ (interpMid frankExampleFn (-1) 1 (1 / 2) k) ^ 2 := by
        nlinarith
      linarith
    have hdk : interpWeight frankExampleFn (-1) 1 (1 / 2) k = 1 :=
      interpWeight_eq_one_of_gt frankExampleFn (-1) 1 (1 / 2) (by norm_num) hfgt
    refine ⟨?_, ?_⟩
    · rw [interpLeft_succ_of_weight_eq_one frankExampleFn (-1) 1 (1 / 2) hk1 hdk, ih.1]
    · exact (interpRight_succ_le frankExampleFn (-1) 1 (1 / 2) (by norm_num) hk1).trans ih.2

/-- For `frankExampleFn` on `[-1, 1]` with `ε = 1 / 2`, the interpolation weight saturates at
`d_n = 1` for every `n ≥ 3`. -/
theorem frankExample_right_weight_eq_one_of_ge_three {n : ℕ} (hn : 3 ≤ n) :
    interpWeight frankExampleFn (-1) 1 (1 / 2) n = 1 := by
  have hk1 : 1 ≤ n := by omega
  obtain ⟨ha, hb⟩ := right_invariant_of_ge_three hn
  have hle : interpLeft frankExampleFn (-1) 1 (1 / 2) n ≤
      interpRight frankExampleFn (-1) 1 (1 / 2) n :=
    interpLeft_le_interpRight frankExampleFn (-1) 1 (1 / 2) (by norm_num) hk1
  have hcm_lo : -(1027 / 1372 : ℝ) ≤ interpMid frankExampleFn (-1) 1 (1 / 2) n := by
    rw [interpMid_def]
    linarith
  have hcm_hi : interpMid frankExampleFn (-1) 1 (1 / 2) n ≤ -(171 / 343 : ℝ) := by
    rw [interpMid_def]
    linarith
  have hfcm : frankExampleFn (interpMid frankExampleFn (-1) 1 (1 / 2) n) =
      (1 + 6 * (interpMid frankExampleFn (-1) 1 (1 / 2) n) ^ 2) / 7 :=
    frankExampleFn_eq_quad_of_mem_Icc ⟨by linarith, by linarith⟩
  refine interpWeight_eq_one_of_gt frankExampleFn (-1) 1 (1 / 2) (by norm_num) ?_
  rw [hfcm]
  have hsq : (171 / 343 : ℝ) ^ 2 ≤ (interpMid frankExampleFn (-1) 1 (1 / 2) n) ^ 2 := by
    nlinarith
  linarith

/-- For `frankExampleFn` on `[-1, 1]` with `ε = 1 / 2`, the left endpoint freezes at
`a_n = -1027 / 1372` for every `n ≥ 3`. -/
theorem frankExample_right_left_eq_of_ge_three {n : ℕ} (hn : 3 ≤ n) :
    interpLeft frankExampleFn (-1) 1 (1 / 2) n = -(1027 / 1372 : ℝ) :=
  (right_invariant_of_ge_three hn).1

/-- For `frankExampleFn` on `[-1, 1]` with `ε = 1 / 2`, the exact interpolating limit is
`c = -1027 / 1372` (`≈ -0.748542`). -/
theorem frankExample_right_limit_eq :
    interpLimit frankExampleFn (-1) 1 (1 / 2) = -(1027 / 1372 : ℝ) := by
  have hlim := tendsto_interpLeft frankExampleFn (-1) 1 (1 / 2) (by norm_num)
  have hconst : Tendsto (fun _ : ℕ ↦ -(1027 / 1372 : ℝ)) atTop (nhds (-(1027 / 1372 : ℝ))) :=
    tendsto_const_nhds
  have hev : (fun k : ℕ ↦ interpLeft frankExampleFn (-1) 1 (1 / 2) (k + 1)) =ᶠ[atTop]
      fun _ : ℕ ↦ -(1027 / 1372 : ℝ) := by
    refine eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩
    exact frankExample_right_left_eq_of_ge_three (by omega)
  exact tendsto_nhds_unique hlim (hconst.congr' hev.symm)

/-- Exact value of `frankExampleFn` at the `ε = 1 / 2` limit `c = -1027 / 1372`:
`f(c) = 4105379 / 6588344`. -/
theorem frankExample_right_val_limit_eq :
    frankExampleFn (interpLimit frankExampleFn (-1) 1 (1 / 2)) = 4105379 / 6588344 := by
  rw [frankExample_right_limit_eq, frankExampleFn_eq_quad_of_mem_Icc (by norm_num)]
  norm_num

/-- For `frankExampleFn` on `[-1, 1]` with `ε = 1 / 2`, the function value at the limit
`c = -1027 / 1372` strictly exceeds `1 / 2 = ε`. -/
theorem frankExample_right_val_limit_gt_eps :
    (1 / 2 : ℝ) < frankExampleFn (interpLimit frankExampleFn (-1) 1 (1 / 2)) := by
  rw [frankExample_right_val_limit_eq]
  norm_num

/-- Explicit continuity modulus `δ = 1 / 8` for `frankExampleFn` at the `ε = 1 / 2` limit `c`:
`|x - c| < 1 / 8` implies `|f(x) - f(c)| < 1 / 2`. -/
theorem frankExample_right_continuity_delta {x : ℝ}
    (hx : |x - interpLimit frankExampleFn (-1) 1 (1 / 2)| < 1 / 8) :
    |frankExampleFn x - frankExampleFn (interpLimit frankExampleFn (-1) 1 (1 / 2))| < 1 / 2 := by
  rw [frankExample_right_limit_eq] at hx
  rw [frankExample_right_val_limit_eq]
  rw [abs_lt] at hx ⊢
  have hx_lo : -(1027 / 1372 : ℝ) - 1 / 8 < x := by linarith
  have hx_hi : x < -(1027 / 1372 : ℝ) + 1 / 8 := by linarith
  have hx_neg78 : -(7 / 8 : ℝ) < x := by linarith
  have hx_neg0 : x < 0 := by linarith
  have hquad_lo : (1 / 7 : ℝ) ≤ (1 + 6 * x ^ 2) / 7 := by nlinarith [sq_nonneg x]
  have hquad_hi : (1 + 6 * x ^ 2) / 7 < 179 / 224 := by
    have hsq : x ^ 2 < (7 / 8 : ℝ) ^ 2 := by nlinarith
    linarith
  have hlin_lo : (379 / 2744 : ℝ) < 8 + 9 * x := by linarith
  rw [frankExampleFn_def]
  constructor
  · rw [lt_sub_iff_add_lt]
    exact lt_min (by linarith) (by linarith)
  · rw [sub_lt_iff_lt_add]
    exact (min_le_left _ _).trans_lt (by linarith)

/-- For `frankExampleFn` on `[-1, 1]` with `ε = 1 / 2`, step `m = 6` satisfies both
`|c - c_6| < (1 / 8) / 2` and `(1 - (-1)) / 2^6 < (1 / 8) / 2`. -/
theorem frankExample_right_m6_bounds :
    |interpLimit frankExampleFn (-1) 1 (1 / 2) - interpMid frankExampleFn (-1) 1 (1 / 2) 6| <
      (1 / 8 : ℝ) / 2 ∧
      (1 - (-1 : ℝ)) / (2 : ℝ) ^ 6 < (1 / 8 : ℝ) / 2 := by
  have ha6 : interpLeft frankExampleFn (-1) 1 (1 / 2) 6 = -(1027 / 1372 : ℝ) :=
    frankExample_right_left_eq_of_ge_three (by decide)
  have hlen6 := interpRight_sub_interpLeft frankExampleFn (-1) 1 (1 / 2) (n := 6) (by decide)
  have hb6 : interpRight frankExampleFn (-1) 1 (1 / 2) 6 = -(1027 / 1372 : ℝ) + 1 / 16 := by
    linarith
  have hc6 : interpMid frankExampleFn (-1) 1 (1 / 2) 6 = -(1027 / 1372 : ℝ) + 1 / 32 := by
    rw [interpMid_def, ha6, hb6]
    norm_num
  rw [frankExample_right_limit_eq, hc6]
  constructor <;> norm_num

/-- For `frankExampleFn` on `[-1, 1]` with `ε = 1 / 2`, the disjunctive bisection invariant
(**Claim 2.1**) at `m = 6` holds via an earlier midpoint (`c_1 = 0`, where
`|f(c_1)| = 1 / 7 < 1 / 2`) even though `f(c) > 1 / 2`. -/
theorem frankExample_right_claim_m6 :
    ∃ j, 1 ≤ j ∧ j ≤ 6 ∧
      |frankExampleFn (interpMid frankExampleFn (-1) 1 (1 / 2) j)| < 1 / 2 := by
  refine ⟨1, le_rfl, by decide, ?_⟩
  rw [interpMid_one, show ((-1 : ℝ) + 1) / 2 = 0 by norm_num, frankExampleFn_zero]
  norm_num

end RightExample

/-- Concrete non-degenerate intended-domain witness for
`Papers.arxiv_1701_02227.approx_intermediate_value_strict` (**Theorem 1.1**), instantiated on
`frankExampleFn` over `[-1, 1]` at `ε = 1 / 3`. -/
theorem frankExample_nonVacuity_witness :
    ∃ (f : ℝ → ℝ) (a b ε : ℝ), a ≤ b ∧ ContinuousOn f (Icc a b) ∧
      f a < 0 ∧ 0 < f b ∧ 0 < ε ∧ ∃ x ∈ Icc a b, |f x| < ε :=
  ⟨frankExampleFn, -1, 1, 1 / 3, by norm_num, frankExampleFn_continuous.continuousOn,
    by simp, by simp, by norm_num,
    approx_intermediate_value_strict frankExampleFn (-1) 1 (1 / 3) (by norm_num)
      frankExampleFn_continuous.continuousOn (by simp) (by simp) (by norm_num)⟩

/-- Concrete non-degenerate boundary witness for
`Papers.arxiv_1701_02227.approx_intermediate_value_nonStrict`, instantiated on `frankExampleFn`
over `[-8 / 9, 1]` (`f(-8/9) = 0 ≤ 0 ≤ 1 = f(1)`). -/
theorem frankExample_nonStrict_witness :
    ∃ (f : ℝ → ℝ) (a b ε : ℝ), a ≤ b ∧ ContinuousOn f (Icc a b) ∧
      f a ≤ 0 ∧ 0 ≤ f b ∧ 0 < ε ∧ ∃ x ∈ Icc a b, |f x| < ε :=
  ⟨frankExampleFn, -(8 / 9), 1, 1 / 3, by norm_num, frankExampleFn_continuous.continuousOn,
    by simp, by simp, by norm_num,
    approx_intermediate_value_nonStrict frankExampleFn (-(8 / 9)) 1 (1 / 3) (by norm_num)
      frankExampleFn_continuous.continuousOn (by simp) (by simp) (by norm_num)⟩

end Papers.arxiv_1701_02227
