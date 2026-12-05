module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu You, "Approximation and bounds for the
   Wallis ratio", arXiv:1712.02107v1, https://arxiv.org/abs/1712.02107. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_1712_02107.PolyIdentities

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 3 Convexity, Concavity, and Sign Analysis

Formalization of the Section 3 derivative, convexity/concavity, limit, and sign analysis of
$F(x) = f(x + 1) - f(x)$ and $G(x) = g(x + 1) - g(x)$ from Xu You's *Approximation and bounds for
the Wallis ratio* (`arXiv:1712.02107v1`), proved under standard Lean axioms.

## Main declarations

* First and second derivatives on $(1 / 6, \infty)$: `baseFirstDeriv`, `baseFirstDeriv_def`,
  `diffF_continuousOn_gt`, `diffG_continuousOn_gt`, `hasDerivAt_diffF`, `hasDerivAt_diffG`,
  `hasDerivAt_diffF_deriv`, `hasDerivAt_diffG_deriv`, `deriv_deriv_diffF_eq`,
  `deriv_deriv_diffG_eq`, `diffF_secondDeriv_neg_of_one_le`, `diffG_secondDeriv_pos_of_one_le`.
* Strict concavity and strict convexity on $[1, \infty)$: `strictConcaveOn_diffF_Ici_one`,
  `strictConvexOn_diffG_Ici_one`.
* Limits at $\infty$: `tendsto_diffF_atTop`, `tendsto_diffG_atTop`.
* Sign and monotonicity consequences on $[1, \infty)$: `strictMonoOn_diffF_Ici_one`,
  `strictAntiOn_diffG_Ici_one`, `diffF_neg_of_one_le`, `diffG_pos_of_one_le`, `u2_succ_lt_u2`,
  `u3_lt_u3_succ`, `strictAnti_u2_of_one_le`, `strictMono_u3_of_one_le`.
* Section 3 counterexamples on $(0, \infty)$: `diffG_secondDeriv_one_fifth_neg`,
  `diffG_seventeen_hundredths_neg`.

## Source correspondence

* Section 3 (`main.tex`): `deriv_deriv_diffF_eq`, `deriv_deriv_diffG_eq`,
  `diffF_secondDeriv_neg_of_one_le`, `diffG_secondDeriv_pos_of_one_le`,
  `strictConcaveOn_diffF_Ici_one`, `strictConvexOn_diffG_Ici_one`, `tendsto_diffF_atTop`,
  `tendsto_diffG_atTop`, `diffF_neg_of_one_le`, `diffG_pos_of_one_le`, `strictAnti_u2_of_one_le`,
  `strictMono_u3_of_one_le`.

## Formalization notes

* Section 3 (`main.tex`) claims that $B(x)$ has all positive coefficients, that $G(x)$ is strictly
  convex on $(0, \infty)$, and that $G(x) > 0$ on $(0, \infty)$. In fact, `G''(1 / 5) < 0`
  (`diffG_secondDeriv_one_fifth_neg`) and `G(17 / 100) < 0` (`diffG_seventeen_hundredths_neg`).
  Restricting to $[1, \infty)$ yields strict convexity (`strictConvexOn_diffG_Ici_one`) and
  positivity (`diffG_pos_of_one_le`), which suffice for the monotonicity of $u_3(n)$ on $n \ge 1$.
-/

public section

namespace Papers.arxiv_1712_02107

/-! ### First and second derivatives on `(1 / 6, ∞)` -/

/-- Common logarithmic first-derivative part of $F'(x)$ and $G'(x)$. -/
@[expose]
noncomputable def baseFirstDeriv (x : ℝ) : ℝ :=
  2 / (2 * x + 1) - 1 / (x + 1) - Real.log ((6 * x + 5) / (6 * x + 8)) - 3 / (6 * x + 5) +
    Real.log ((6 * x - 1) / (6 * x + 2)) + 3 / (6 * x - 1) + 1 / (2 * (x + 1)) - 1 / (2 * x)

/-- Definitional expansion of `baseFirstDeriv`. -/
theorem baseFirstDeriv_def (x : ℝ) :
    baseFirstDeriv x =
      2 / (2 * x + 1) - 1 / (x + 1) - Real.log ((6 * x + 5) / (6 * x + 8)) - 3 / (6 * x + 5) +
        Real.log ((6 * x - 1) / (6 * x + 2)) + 3 / (6 * x - 1) + 1 / (2 * (x + 1)) - 1 / (2 * x) :=
  rfl

private noncomputable def diffBase (x : ℝ) : ℝ :=
  Real.log ((2 * x + 1) / (2 * x + 2)) -
    (x + 4 / 3) * Real.log (1 - 1 / (2 * (x + 4 / 3))) +
    (x + 1 / 3) * Real.log (1 - 1 / (2 * (x + 1 / 3))) +
    1 / 2 * Real.log ((x + 1) / x)

private lemma hasDerivAt_linear (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * t + b) a x := by
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul a).add_const b

private lemma hasDerivAt_diffBase {x : ℝ} (hx : 1 / 6 < x) :
    HasDerivAt diffBase (baseFirstDeriv x) x := by
  have hx0 : 0 < x := by linarith
  have h6xm1 : 0 < 6 * x - 1 := by linarith
  have h1 := ((hasDerivAt_linear 2 1 x).div (hasDerivAt_linear 2 2 x) (by positivity)).log
    (div_ne_zero (by positivity) (by positivity))
  have ha2 : HasDerivAt (fun t : ℝ ↦ t + 4 / 3) 1 x := (hasDerivAt_id' x).add_const (4 / 3)
  have hb2 : HasDerivAt (fun t : ℝ ↦ 2 * (t + 4 / 3)) 2 x := by
    simpa only [mul_one] using ha2.const_mul 2
  have hc2 :=
    (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_const x (1 : ℝ)).div hb2 (by positivity))
  have hq2_eq : 1 - 1 / (2 * (x + 4 / 3)) = (6 * x + 5) / (6 * x + 8) := by
    field_simp
    ring
  have hq2_ne : 1 - 1 / (2 * (x + 4 / 3)) ≠ 0 := by
    rw [hq2_eq]
    positivity
  have h2 := ha2.mul (hc2.log hq2_ne)
  have ha3 : HasDerivAt (fun t : ℝ ↦ t + 1 / 3) 1 x := (hasDerivAt_id' x).add_const (1 / 3)
  have hb3 : HasDerivAt (fun t : ℝ ↦ 2 * (t + 1 / 3)) 2 x := by
    simpa only [mul_one] using ha3.const_mul 2
  have hc3 :=
    (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_const x (1 : ℝ)).div hb3 (by positivity))
  have hq3_eq : 1 - 1 / (2 * (x + 1 / 3)) = (6 * x - 1) / (6 * x + 2) := by
    field_simp
    ring
  have hq3_ne : 1 - 1 / (2 * (x + 1 / 3)) ≠ 0 := by
    rw [hq3_eq]
    exact div_ne_zero h6xm1.ne' (by positivity)
  have h3 := ha3.mul (hc3.log hq3_ne)
  have h4q : HasDerivAt (fun t : ℝ ↦ (t + 1) / t) ((1 * x - (x + 1) * 1) / x ^ 2) x :=
    ((hasDerivAt_id' x).add_const 1).div (hasDerivAt_id' x) hx0.ne'
  have h4 := (h4q.log (div_ne_zero (by positivity) hx0.ne')).const_mul (1 / 2)
  have hall := ((h1.sub h2).add h3).add h4
  convert hall using 1
  · ext t
    simp [diffBase]
  · simp only [Pi.div_apply, Pi.sub_apply]
    rw [baseFirstDeriv_def, hq2_eq, hq3_eq]
    field_simp [hx0.ne', h6xm1.ne']
    ring

/-- First derivative of $F(x)$ on $(1 / 6, \infty)$. -/
theorem hasDerivAt_diffF {x : ℝ} (hx : 1 / 6 < x) :
    HasDerivAt diffF (baseFirstDeriv x - cf2FirstDeriv (x + 1) + cf2FirstDeriv x) x := by
  have hx1 : 1 / 6 < x + 1 := by linarith
  have hcf2_s : HasDerivAt (fun t : ℝ ↦ cf2 (t + 1)) (cf2FirstDeriv (x + 1)) x := by
    simpa [Function.comp_def] using (hasDerivAt_cf2 hx1).comp x ((hasDerivAt_id' x).add_const 1)
  have hd := ((hasDerivAt_diffBase hx).sub hcf2_s).add (hasDerivAt_cf2 hx)
  have hcongr : (fun t : ℝ ↦ diffBase t - cf2 (t + 1) + cf2 t) =ᶠ[nhds x] diffF := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [diffF_eq_of_gt ht, diffBase]
  exact hd.congr_of_eventuallyEq hcongr.symm

/-- First derivative of $G(x)$ on $(1 / 6, \infty)$. -/
theorem hasDerivAt_diffG {x : ℝ} (hx : 1 / 6 < x) :
    HasDerivAt diffG (baseFirstDeriv x - cf3FirstDeriv (x + 1) + cf3FirstDeriv x) x := by
  have hx1 : 1 / 6 < x + 1 := by linarith
  have hcf3_s : HasDerivAt (fun t : ℝ ↦ cf3 (t + 1)) (cf3FirstDeriv (x + 1)) x := by
    simpa [Function.comp_def] using (hasDerivAt_cf3 hx1).comp x ((hasDerivAt_id' x).add_const 1)
  have hd := ((hasDerivAt_diffBase hx).sub hcf3_s).add (hasDerivAt_cf3 hx)
  have hcongr : (fun t : ℝ ↦ diffBase t - cf3 (t + 1) + cf3 t) =ᶠ[nhds x] diffG := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [diffG_eq_of_gt ht, diffBase]
  exact hd.congr_of_eventuallyEq hcongr.symm

/-- Continuity of $F(x)$ on $(1 / 6, \infty)$. -/
theorem diffF_continuousOn_gt : ContinuousOn diffF (Set.Ioi (1 / 6)) :=
  fun _ hx ↦ (hasDerivAt_diffF hx).continuousAt.continuousWithinAt

/-- Continuity of $G(x)$ on $(1 / 6, \infty)$. -/
theorem diffG_continuousOn_gt : ContinuousOn diffG (Set.Ioi (1 / 6)) :=
  fun _ hx ↦ (hasDerivAt_diffG hx).continuousAt.continuousWithinAt

private lemma hasDerivAt_baseFirstDeriv {x : ℝ} (hx : 1 / 6 < x) :
    HasDerivAt baseFirstDeriv (baseSecondDeriv x) x := by
  have hx0 : 0 < x := by linarith
  have h6xm1 : 0 < 6 * x - 1 := by linarith
  have hd1 := (hasDerivAt_const x (2 : ℝ)).div (hasDerivAt_linear 2 1 x) (by positivity)
  have hd2 := (hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id' x).add_const 1) (by positivity)
  have h3num := hasDerivAt_linear 6 5 x
  have h3den := hasDerivAt_linear 6 8 x
  have hd3 := (h3num.div h3den (by positivity)).log (div_ne_zero (by positivity) (by positivity))
  have hd4 := (hasDerivAt_const x (3 : ℝ)).div h3num (by positivity)
  have h5num : HasDerivAt (fun t : ℝ ↦ 6 * t - 1) 6 x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul 6).sub_const 1
  have h5den := hasDerivAt_linear 6 2 x
  have hd5 := (h5num.div h5den (by positivity)).log (div_ne_zero h6xm1.ne' (by positivity))
  have hd6 := (hasDerivAt_const x (3 : ℝ)).div h5num h6xm1.ne'
  have h7den : HasDerivAt (fun t : ℝ ↦ 2 * (t + 1)) 2 x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).add_const 1).const_mul 2
  have hd7 := (hasDerivAt_const x (1 : ℝ)).div h7den (by positivity)
  have h8den : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul 2
  have hd8 := (hasDerivAt_const x (1 : ℝ)).div h8den (by positivity)
  have hall := ((((((hd1.sub hd2).sub hd3).sub hd4).add hd5).add hd6).add hd7).sub hd8
  convert hall using 1
  · ext t
    simp [baseFirstDeriv_def]
  · simp only [Pi.div_apply]
    have ht1 : (0 * (2 * x + 1) - 2 * 2) / (2 * x + 1) ^ 2 = -4 / (2 * x + 1) ^ 2 := by ring
    have ht27 : -((0 * (x + 1) - 1 * 1) / (x + 1) ^ 2) +
        (0 * (2 * (x + 1)) - 1 * 2) / (2 * (x + 1)) ^ 2 = 1 / (2 * (x + 1) ^ 2) := by
      field_simp
      ring
    have ht8 : -((0 * (2 * x) - 1 * 2) / (2 * x) ^ 2) = 1 / (2 * x ^ 2) := by
      field_simp [hx0.ne']
      ring
    have ht34 : -((6 * (6 * x + 8) - (6 * x + 5) * 6) / (6 * x + 8) ^ 2 /
          ((6 * x + 5) / (6 * x + 8))) -
        (0 * (6 * x + 5) - 3 * 6) / (6 * x + 5) ^ 2 =
        27 / ((3 * x + 4) * (6 * x + 5) ^ 2) := by
      rw [div_div_eq_mul_div]
      field_simp
      ring
    have ht56 : (6 * (6 * x + 2) - (6 * x - 1) * 6) / (6 * x + 2) ^ 2 /
          ((6 * x - 1) / (6 * x + 2)) +
        (0 * (6 * x - 1) - 3 * 6) / (6 * x - 1) ^ 2 =
        -(27 / ((3 * x + 1) * (6 * x - 1) ^ 2)) := by
      have hnum : 6 * (6 * x + 2) - (6 * x - 1) * 6 = 18 := by ring
      have h0 : (0 * (6 * x - 1) - 3 * 6) = -18 := by ring
      rw [hnum, h0, div_div_eq_mul_div]
      have hfst : 18 / (6 * x + 2) ^ 2 * (6 * x + 2) / (6 * x - 1) =
          18 / ((6 * x + 2) * (6 * x - 1)) := by
        rw [div_mul_eq_mul_div, div_div, div_eq_div_iff (by positivity)
          (mul_ne_zero (by positivity) h6xm1.ne')]
        ring
      rw [hfst, div_add_div _ _ (mul_ne_zero (by positivity) h6xm1.ne') (pow_ne_zero 2 h6xm1.ne'),
        ← neg_div, div_eq_div_iff (mul_ne_zero (mul_ne_zero (by positivity) h6xm1.ne')
          (pow_ne_zero 2 h6xm1.ne')) (mul_ne_zero (by positivity) (pow_ne_zero 2 h6xm1.ne'))]
      ring
    rw [baseSecondDeriv_def]
    linarith [ht1, ht27, ht8, ht34, ht56]

/-- Derivative of $F'(x)$ on $(1 / 6, \infty)$ in exact rational form. -/
theorem hasDerivAt_diffF_deriv {x : ℝ} (hx : 1 / 6 < x) :
    HasDerivAt (fun t ↦ baseFirstDeriv t - cf2FirstDeriv (t + 1) + cf2FirstDeriv t)
      (polyA (x - 1) /
        (160 * x ^ 4 * (1 + x) ^ 4 * (1 + 2 * x) ^ 2 * (1 + 3 * x) * (4 + 3 * x) *
          (6 * x - 1) ^ 2 * (5 + 6 * x) ^ 2 * psi1Two x ^ 3 * psi2Two x ^ 3)) x := by
  have hx1 : 1 / 6 < x + 1 := by linarith
  have hcf2_s : HasDerivAt (fun t : ℝ ↦ cf2FirstDeriv (t + 1)) (cf2SecondDeriv (x + 1)) x := by
    simpa [Function.comp_def] using
      (hasDerivAt_cf2FirstDeriv hx1).comp x ((hasDerivAt_id' x).add_const 1)
  have hd := ((hasDerivAt_baseFirstDeriv hx).sub hcf2_s).add (hasDerivAt_cf2FirstDeriv hx)
  rwa [baseSecondDeriv_sub_cf2SecondDeriv_eq hx] at hd

/-- Derivative of $G'(x)$ on $(1 / 6, \infty)$ in exact rational form. -/
theorem hasDerivAt_diffG_deriv {x : ℝ} (hx : 1 / 6 < x) :
    HasDerivAt (fun t ↦ baseFirstDeriv t - cf3FirstDeriv (t + 1) + cf3FirstDeriv t)
      (polyB x /
        (32 * x ^ 4 * (1 + x) ^ 4 * (1 + 2 * x) ^ 2 * (1 + 3 * x) * (4 + 3 * x) *
          (6 * x - 1) ^ 2 * (5 + 6 * x) ^ 2 * psi1Three x ^ 3 * psi2Three x ^ 3)) x := by
  have hx1 : 1 / 6 < x + 1 := by linarith
  have hcf3_s : HasDerivAt (fun t : ℝ ↦ cf3FirstDeriv (t + 1)) (cf3SecondDeriv (x + 1)) x := by
    simpa [Function.comp_def] using
      (hasDerivAt_cf3FirstDeriv hx1).comp x ((hasDerivAt_id' x).add_const 1)
  have hd := ((hasDerivAt_baseFirstDeriv hx).sub hcf3_s).add (hasDerivAt_cf3FirstDeriv hx)
  rwa [baseSecondDeriv_sub_cf3SecondDeriv_eq hx] at hd

/-- Exact second derivative $F''(x)$ on $(1 / 6, \infty)$. -/
theorem deriv_deriv_diffF_eq {x : ℝ} (hx : 1 / 6 < x) :
    deriv (deriv diffF) x =
      polyA (x - 1) /
        (160 * x ^ 4 * (1 + x) ^ 4 * (1 + 2 * x) ^ 2 * (1 + 3 * x) * (4 + 3 * x) *
          (6 * x - 1) ^ 2 * (5 + 6 * x) ^ 2 * psi1Two x ^ 3 * psi2Two x ^ 3) := by
  have hcongr : deriv diffF =ᶠ[nhds x]
      fun t ↦ baseFirstDeriv t - cf2FirstDeriv (t + 1) + cf2FirstDeriv t := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact (hasDerivAt_diffF ht).deriv
  exact ((hasDerivAt_diffF_deriv hx).congr_of_eventuallyEq hcongr).deriv

/-- Exact second derivative $G''(x)$ on $(1 / 6, \infty)$. -/
theorem deriv_deriv_diffG_eq {x : ℝ} (hx : 1 / 6 < x) :
    deriv (deriv diffG) x =
      polyB x /
        (32 * x ^ 4 * (1 + x) ^ 4 * (1 + 2 * x) ^ 2 * (1 + 3 * x) * (4 + 3 * x) *
          (6 * x - 1) ^ 2 * (5 + 6 * x) ^ 2 * psi1Three x ^ 3 * psi2Three x ^ 3) := by
  have hcongr : deriv diffG =ᶠ[nhds x]
      fun t ↦ baseFirstDeriv t - cf3FirstDeriv (t + 1) + cf3FirstDeriv t := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact (hasDerivAt_diffG ht).deriv
  exact ((hasDerivAt_diffG_deriv hx).congr_of_eventuallyEq hcongr).deriv

/-- Strict negativity $F''(x) < 0$ for all $x \ge 1$. -/
theorem diffF_secondDeriv_neg_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    deriv (deriv diffF) x < 0 := by
  have hx' : 1 / 6 < x := by linarith
  rw [deriv_deriv_diffF_eq hx']
  have hnum : polyA (x - 1) < 0 := polyA_sub_one_neg_of_one_le hx
  have h6xm1 : 0 < 6 * x - 1 := by linarith
  have hpsi1 : 0 < psi1Two x := psi1Two_pos x
  have hpsi2 : 0 < psi2Two x := psi2Two_pos x
  have hden : 0 < 160 * x ^ 4 * (1 + x) ^ 4 * (1 + 2 * x) ^ 2 * (1 + 3 * x) * (4 + 3 * x) *
      (6 * x - 1) ^ 2 * (5 + 6 * x) ^ 2 * psi1Two x ^ 3 * psi2Two x ^ 3 := by
    positivity
  exact div_neg_of_neg_of_pos hnum hden

/-- Strict positivity $0 < G''(x)$ for all $x \ge 1$. -/
theorem diffG_secondDeriv_pos_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    0 < deriv (deriv diffG) x := by
  have hx' : 1 / 6 < x := by linarith
  rw [deriv_deriv_diffG_eq hx']
  have hnum : 0 < polyB x := polyB_pos_of_one_le hx
  have h6xm1 : 0 < 6 * x - 1 := by linarith
  have hpsi1 : 0 < psi1Three x := psi1Three_pos (by linarith)
  have hpsi2 : 0 < psi2Three x := psi2Three_pos (by linarith)
  have hden : 0 < 32 * x ^ 4 * (1 + x) ^ 4 * (1 + 2 * x) ^ 2 * (1 + 3 * x) * (4 + 3 * x) *
      (6 * x - 1) ^ 2 * (5 + 6 * x) ^ 2 * psi1Three x ^ 3 * psi2Three x ^ 3 := by
    positivity
  exact div_pos hnum hden

/-! ### Strict concavity and strict convexity on `[1, ∞)` -/

/-- Strict concavity of $F(x)$ on $[1, \infty)$. -/
theorem strictConcaveOn_diffF_Ici_one : StrictConcaveOn ℝ (Set.Ici 1) diffF := by
  refine strictConcaveOn_of_deriv2_neg' (convex_Ici 1) ?_ ?_
  · exact diffF_continuousOn_gt.mono fun x hx ↦ by
      change 1 / 6 < x
      change 1 ≤ x at hx
      linarith
  · intro x hx
    exact diffF_secondDeriv_neg_of_one_le hx

/-- Strict convexity of $G(x)$ on $[1, \infty)$. -/
theorem strictConvexOn_diffG_Ici_one : StrictConvexOn ℝ (Set.Ici 1) diffG := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ici 1) ?_ ?_
  · exact diffG_continuousOn_gt.mono fun x hx ↦ by
      change 1 / 6 < x
      change 1 ≤ x at hx
      linarith
  · intro x hx
    exact diffG_secondDeriv_pos_of_one_le hx

/-! ### Limits at `∞` -/

private lemma tendsto_add_const_mul_log (c : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ (x + c) * Real.log (1 - 1 / (2 * (x + c))))
      Filter.atTop (nhds (-1 / 2)) := by
  have h := (Real.tendsto_mul_log_one_add_div_atTop (-1 / 2)).comp
    (Filter.tendsto_atTop_add_const_right Filter.atTop c Filter.tendsto_id)
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (-c)] with x hx
  have hxc : x + c ≠ 0 := by linarith
  dsimp [Function.comp_def]
  congr 2
  field_simp
  ring

private lemma tendsto_diffBase_atTop :
    Filter.Tendsto diffBase Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun x : ℝ ↦ x⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have h1q : Filter.Tendsto (fun x : ℝ ↦ (2 * x + 1) / (2 * x + 2)) Filter.atTop (nhds 1) := by
    have hlim : Filter.Tendsto (fun x : ℝ ↦ (2 + x⁻¹) / (2 + 2 * x⁻¹))
        Filter.atTop (nhds ((2 + 0) / (2 + 2 * 0))) :=
      (tendsto_const_nhds.add hinv).div
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)) (by norm_num)
    rw [show ((2 + 0 : ℝ) / (2 + 2 * 0)) = 1 by norm_num] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne']
  have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.log ((2 * x + 1) / (2 * x + 2)))
      Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (Real.log ∘ fun x : ℝ ↦ (2 * x + 1) / (2 * x + 2))
        Filter.atTop (nhds (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1q
    simpa [Function.comp_def, Real.log_one] using ht
  have h2 := tendsto_add_const_mul_log (4 / 3)
  have h3 := tendsto_add_const_mul_log (1 / 3)
  have h4q : Filter.Tendsto (fun x : ℝ ↦ (x + 1) / x) Filter.atTop (nhds 1) := by
    have hlim : Filter.Tendsto (fun x : ℝ ↦ 1 + x⁻¹) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hinv
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne']
  have h4 : Filter.Tendsto (fun x : ℝ ↦ 1 / 2 * Real.log ((x + 1) / x))
      Filter.atTop (nhds 0) := by
    have hlog : Filter.Tendsto (fun x : ℝ ↦ Real.log ((x + 1) / x)) Filter.atTop (nhds 0) := by
      have ht : Filter.Tendsto (Real.log ∘ fun x : ℝ ↦ (x + 1) / x)
          Filter.atTop (nhds (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp h4q
      simpa [Function.comp_def, Real.log_one] using ht
    simpa using tendsto_const_nhds.mul hlog
  have hall := ((h1.sub h2).add h3).add h4
  rw [show (0 - (-1 / 2 : ℝ) + -1 / 2 + 0) = 0 by ring] at hall
  exact hall

private lemma tendsto_cf2_atTop : Filter.Tendsto cf2 Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (1 / 144 : ℝ))).div_atTop Filter.tendsto_id) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    rw [cf2_def, cf2Param_def, cfA1_def, cfB1_def, cfA2_def, cfB2_def]
    have h1 : 0 < x + -4309 / 109340 := by linarith
    have h2 : 0 < x + 1 / 60 + 781 / 3600 / (x + -4309 / 109340) := by positivity
    positivity
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    rw [cf2_def, cf2Param_def, cfA1_def, cfB1_def, cfA2_def, cfB2_def]
    have h1 : 0 < x + -4309 / 109340 := by linarith
    have hden : x ≤ x + 1 / 60 + 781 / 3600 / (x + -4309 / 109340) := by
      have : 0 < 781 / 3600 / (x + -4309 / 109340) := by positivity
      linarith
    have hle1 : (1 / 144 : ℝ) / (x + 1 / 60 + 781 / 3600 / (x + -4309 / 109340)) ≤
        (1 / 144) / x :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hden
    have hinv : 1 / x ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    calc
      1 / x ^ 2 * ((1 / 144 : ℝ) / (x + 1 / 60 + 781 / 3600 / (x + -4309 / 109340)))
          ≤ 1 * ((1 / 144 : ℝ) / x) := mul_le_mul hinv hle1 (by positivity) zero_le_one
      _ = (1 / 144 : ℝ) / x := one_mul _

private lemma tendsto_cf3_atTop : Filter.Tendsto cf3 Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (1 / 144 : ℝ))).div_atTop Filter.tendsto_id) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    rw [cf3_def, cf3Param_def, cfA1_def, cfB1_def, cfA2_def, cfB2_def, cfA3_def, cfB3_def]
    have h1 : 0 < x + 25682346121 / 449571834712 := by linarith
    have h2 : 0 < x + -4309 / 109340 +
        51396085 / 89664267 / (x + 25682346121 / 449571834712) := by
      have : 0 < 51396085 / 89664267 / (x + 25682346121 / 449571834712) := by positivity
      linarith
    positivity
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    rw [cf3_def, cf3Param_def, cfA1_def, cfB1_def, cfA2_def, cfB2_def, cfA3_def, cfB3_def]
    have h1 : 0 < x + 25682346121 / 449571834712 := by linarith
    have h2 : 0 < x + -4309 / 109340 +
        51396085 / 89664267 / (x + 25682346121 / 449571834712) := by
      have : 0 < 51396085 / 89664267 / (x + 25682346121 / 449571834712) := by positivity
      linarith
    have hden : x ≤ x + 1 / 60 + 781 / 3600 /
        (x + -4309 / 109340 + 51396085 / 89664267 / (x + 25682346121 / 449571834712)) := by
      have : 0 < 781 / 3600 /
          (x + -4309 / 109340 + 51396085 / 89664267 / (x + 25682346121 / 449571834712)) := by
        positivity
      linarith
    have hle1 : (1 / 144 : ℝ) /
        (x + 1 / 60 + 781 / 3600 /
          (x + -4309 / 109340 + 51396085 / 89664267 / (x + 25682346121 / 449571834712))) ≤
        (1 / 144) / x :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hden
    have hinv : 1 / x ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    calc
      1 / x ^ 2 * ((1 / 144 : ℝ) / (x + 1 / 60 + 781 / 3600 /
          (x + -4309 / 109340 + 51396085 / 89664267 / (x + 25682346121 / 449571834712))))
          ≤ 1 * ((1 / 144 : ℝ) / x) := mul_le_mul hinv hle1 (by positivity) zero_le_one
      _ = (1 / 144 : ℝ) / x := one_mul _

/-- Limit $\lim_{x \to \infty} F(x) = 0$. -/
theorem tendsto_diffF_atTop : Filter.Tendsto diffF Filter.atTop (nhds 0) := by
  have hshift : Filter.Tendsto (fun x : ℝ ↦ cf2 (x + 1)) Filter.atTop (nhds 0) :=
    tendsto_cf2_atTop.comp (Filter.tendsto_atTop_add_const_right Filter.atTop 1 Filter.tendsto_id)
  have hlim : Filter.Tendsto (fun x : ℝ ↦ diffBase x - cf2 (x + 1) + cf2 x)
      Filter.atTop (nhds (0 - 0 + 0)) :=
    (tendsto_diffBase_atTop.sub hshift).add tendsto_cf2_atTop
  rw [sub_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 / 6 : ℝ)] with x hx
  rw [diffF_eq_of_gt hx, diffBase]

/-- Limit $\lim_{x \to \infty} G(x) = 0$. -/
theorem tendsto_diffG_atTop : Filter.Tendsto diffG Filter.atTop (nhds 0) := by
  have hshift : Filter.Tendsto (fun x : ℝ ↦ cf3 (x + 1)) Filter.atTop (nhds 0) :=
    tendsto_cf3_atTop.comp (Filter.tendsto_atTop_add_const_right Filter.atTop 1 Filter.tendsto_id)
  have hlim : Filter.Tendsto (fun x : ℝ ↦ diffBase x - cf3 (x + 1) + cf3 x)
      Filter.atTop (nhds (0 - 0 + 0)) :=
    (tendsto_diffBase_atTop.sub hshift).add tendsto_cf3_atTop
  rw [sub_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 / 6 : ℝ)] with x hx
  rw [diffG_eq_of_gt hx, diffBase]

/-! ### Sign and monotonicity consequences on `[1, ∞)` -/

private lemma strictMonoOn_of_strictConcaveOn_tendsto_zero {a : ℝ} {φ : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ (Set.Ici a) φ)
    (htend : Filter.Tendsto φ Filter.atTop (nhds 0)) :
    StrictMonoOn φ (Set.Ici a) := by
  intro x hx y hy hxy
  by_contra hle
  push Not at hle
  set w : ℝ := y + 1
  have hw : w ∈ Set.Ici a := by
    change a ≤ y + 1
    change a ≤ x at hx
    linarith
  have hslope1 : (φ w - φ y) / (w - y) < (φ y - φ x) / (y - x) :=
    hconc.slope_anti_adjacent hx hw hxy (lt_add_one y)
  have hslope_le : (φ y - φ x) / (y - x) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_nonneg.mpr hxy.le)
  have hwy : w - y = 1 := by simp [w]
  set c : ℝ := φ w - φ y
  have hc : c < 0 := by
    have : c / 1 < 0 := by
      simpa [c, hwy] using lt_of_lt_of_le hslope1 hslope_le
    linarith
  have hnegc : 0 < -c := neg_pos.mpr hc
  set z0 : ℝ := max (w + 1) (w + (φ w + 1) / (-c))
  have hev : ∀ᶠ z in Filter.atTop, (-1 : ℝ) < φ z :=
    htend.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  obtain ⟨Z, hZ⟩ := Filter.eventually_atTop.mp hev
  set z : ℝ := max z0 Z
  have hz0 : z0 ≤ z := le_max_left _ _
  have hzZ : Z ≤ z := le_max_right _ _
  have hzw : w < z := by
    have : w + 1 ≤ z0 := le_max_left _ _
    linarith
  have hz_mem : z ∈ Set.Ici a := by
    change a ≤ z
    change a ≤ y at hy
    linarith
  have hslope2 : (φ z - φ w) / (z - w) < (φ w - φ y) / (w - y) :=
    hconc.slope_anti_adjacent hy hz_mem (lt_add_one y) hzw
  rw [hwy, div_one] at hslope2
  have hzw_pos : 0 < z - w := sub_pos.mpr hzw
  have hlin : φ z - φ w < c * (z - w) := (div_lt_iff₀ hzw_pos).mp hslope2
  have hz_bound : w + (φ w + 1) / (-c) ≤ z := le_trans (le_max_right _ _) hz0
  have hmul : φ w + 1 ≤ (-c) * (z - w) := by
    have hdiv : (φ w + 1) / (-c) ≤ z - w := by linarith
    have hmul' : φ w + 1 ≤ (z - w) * (-c) := (div_le_iff₀ hnegc).mp hdiv
    linarith
  have hlt_neg1 : φ z < -1 := by linarith
  have hgt_neg1 : (-1 : ℝ) < φ z := hZ z hzZ
  linarith

private lemma neg_of_strictConcaveOn_tendsto_zero {a : ℝ} {φ : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ (Set.Ici a) φ)
    (htend : Filter.Tendsto φ Filter.atTop (nhds 0)) :
    ∀ x ≥ a, φ x < 0 := by
  have hmono := strictMonoOn_of_strictConcaveOn_tendsto_zero hconc htend
  intro x hx
  have hx1 : x + 1 ∈ Set.Ici a := by
    change a ≤ x + 1
    linarith
  have hlt : φ x < φ (x + 1) := hmono hx hx1 (lt_add_one x)
  have hle : φ (x + 1) ≤ 0 := by
    apply ge_of_tendsto htend
    filter_upwards [Filter.eventually_gt_atTop (x + 1)] with y hy
    have hy_mem : y ∈ Set.Ici a := by
      change a ≤ y
      linarith
    exact (hmono hx1 hy_mem hy).le
  exact lt_of_lt_of_le hlt hle

private lemma strictAntiOn_of_strictConvexOn_tendsto_zero {a : ℝ} {ψ : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ (Set.Ici a) ψ)
    (htend : Filter.Tendsto ψ Filter.atTop (nhds 0)) :
    StrictAntiOn ψ (Set.Ici a) := by
  have htend' : Filter.Tendsto (-ψ) Filter.atTop (nhds 0) := by
    simpa only [Pi.neg_def, neg_zero] using htend.neg
  have hmono := strictMonoOn_of_strictConcaveOn_tendsto_zero hconv.neg htend'
  intro x hx y hy hxy
  exact neg_lt_neg_iff.mp (hmono hx hy hxy)

private lemma pos_of_strictConvexOn_tendsto_zero {a : ℝ} {ψ : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ (Set.Ici a) ψ)
    (htend : Filter.Tendsto ψ Filter.atTop (nhds 0)) :
    ∀ x ≥ a, 0 < ψ x := by
  have htend' : Filter.Tendsto (-ψ) Filter.atTop (nhds 0) := by
    simpa only [Pi.neg_def, neg_zero] using htend.neg
  have hneg := neg_of_strictConcaveOn_tendsto_zero hconv.neg htend'
  intro x hx
  exact neg_lt_zero.mp (hneg x hx)

/-- Strict monotonicity of $F(x)$ on $[1, \infty)$. -/
theorem strictMonoOn_diffF_Ici_one : StrictMonoOn diffF (Set.Ici 1) :=
  strictMonoOn_of_strictConcaveOn_tendsto_zero strictConcaveOn_diffF_Ici_one tendsto_diffF_atTop

/-- Strict antitonicity of $G(x)$ on $[1, \infty)$. -/
theorem strictAntiOn_diffG_Ici_one : StrictAntiOn diffG (Set.Ici 1) :=
  strictAntiOn_of_strictConvexOn_tendsto_zero strictConvexOn_diffG_Ici_one tendsto_diffG_atTop

/-- Strict negativity $F(x) < 0$ for all $x \ge 1$. -/
theorem diffF_neg_of_one_le {x : ℝ} (hx : 1 ≤ x) : diffF x < 0 :=
  neg_of_strictConcaveOn_tendsto_zero strictConcaveOn_diffF_Ici_one tendsto_diffF_atTop x hx

/-- Strict positivity $0 < G(x)$ for all $x \ge 1$. -/
theorem diffG_pos_of_one_le {x : ℝ} (hx : 1 ≤ x) : 0 < diffG x :=
  pos_of_strictConvexOn_tendsto_zero strictConvexOn_diffG_Ici_one tendsto_diffG_atTop x hx

/-- Step decrease $u_2(n + 1) < u_2(n)$ for every $n \ge 1$. -/
theorem u2_succ_lt_u2 {n : ℕ} (hn : 1 ≤ n) : u2 (n + 1) < u2 n := by
  have h1 : fCont (n : ℝ) = u2 n := fCont_natCast hn
  have h2 : fCont ((n + 1 : ℕ) : ℝ) = u2 (n + 1) := fCont_natCast (by omega)
  have hdiff : u2 (n + 1) - u2 n = diffF (n : ℝ) := by
    rw [← h1, ← h2, diffF_def]
    push_cast
    rfl
  have hneg : diffF (n : ℝ) < 0 := diffF_neg_of_one_le (Nat.one_le_cast.mpr hn)
  linarith

/-- Step increase $u_3(n) < u_3(n + 1)$ for every $n \ge 1$. -/
theorem u3_lt_u3_succ {n : ℕ} (hn : 1 ≤ n) : u3 n < u3 (n + 1) := by
  have h1 : gCont (n : ℝ) = u3 n := gCont_natCast hn
  have h2 : gCont ((n + 1 : ℕ) : ℝ) = u3 (n + 1) := gCont_natCast (by omega)
  have hdiff : u3 (n + 1) - u3 n = diffG (n : ℝ) := by
    rw [← h1, ← h2, diffG_def]
    push_cast
    rfl
  have hpos : 0 < diffG (n : ℝ) := diffG_pos_of_one_le (Nat.one_le_cast.mpr hn)
  linarith

/-- Strict antitonicity of $u_2(n)$ on $\{n \in \mathbb{N} \mid 1 \le n\}$. -/
theorem strictAnti_u2_of_one_le : StrictAntiOn (fun n : ℕ ↦ u2 n) {n : ℕ | 1 ≤ n} := by
  intro m hm n hn hmn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
  induction k with
  | zero => exact u2_succ_lt_u2 hm
  | succ k ih =>
    have hprev := ih (by change 1 ≤ m + (k + 1); omega) (by omega)
    have hstep := u2_succ_lt_u2 (show 1 ≤ m + (k + 1) by omega)
    exact lt_trans hstep hprev

/-- Strict monotonicity of $u_3(n)$ on $\{n \in \mathbb{N} \mid 1 \le n\}$. -/
theorem strictMono_u3_of_one_le : StrictMonoOn (fun n : ℕ ↦ u3 n) {n : ℕ | 1 ≤ n} := by
  intro m hm n hn hmn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
  induction k with
  | zero => exact u3_lt_u3_succ hm
  | succ k ih =>
    have hprev := ih (by change 1 ≤ m + (k + 1); omega) (by omega)
    have hstep := u3_lt_u3_succ (show 1 ≤ m + (k + 1) by omega)
    exact lt_trans hprev hstep

/-! ### Section 3 counterexamples on `(0, ∞)` -/

/-- Counterexample witness showing $G''(1 / 5) < 0$. -/
theorem diffG_secondDeriv_one_fifth_neg : deriv (deriv diffG) (1 / 5 : ℝ) < 0 := by
  rw [deriv_deriv_diffG_eq (by norm_num)]
  have hpsi1 : 0 < psi1Three (1 / 5 : ℝ) := psi1Three_pos (by norm_num)
  have hpsi2 : 0 < psi2Three (1 / 5 : ℝ) := psi2Three_pos (by norm_num)
  have hden : 0 < 32 * (1 / 5 : ℝ) ^ 4 * (1 + 1 / 5) ^ 4 * (1 + 2 * (1 / 5)) ^ 2 *
      (1 + 3 * (1 / 5)) * (4 + 3 * (1 / 5)) * (6 * (1 / 5) - 1) ^ 2 *
      (5 + 6 * (1 / 5)) ^ 2 * psi1Three (1 / 5) ^ 3 * psi2Three (1 / 5) ^ 3 := by
    positivity
  exact div_neg_of_neg_of_pos polyB_one_fifth_neg hden

/-- Counterexample witness showing $G(17 / 100) < 0$. -/
theorem diffG_seventeen_hundredths_neg : diffG (17 / 100 : ℝ) < 0 := by
  rw [diffG_eq_of_gt (by norm_num)]
  have h1 : Real.log ((2 * (17 / 100 : ℝ) + 1) / (2 * (17 / 100) + 2)) ≤ -50 / 117 := by
    have hval : (2 * (17 / 100 : ℝ) + 1) / (2 * (17 / 100) + 2) = 67 / 117 := by norm_num
    rw [hval]
    have hle := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 67 / 117)
    linarith
  have h2 : -(17 / 100 + 4 / 3 : ℝ) * Real.log (1 - 1 / (2 * (17 / 100 + 4 / 3))) ≤
      451 / 602 := by
    have hval : 1 - 1 / (2 * (17 / 100 + 4 / 3 : ℝ)) = (451 / 301 : ℝ)⁻¹ := by norm_num
    rw [hval, Real.log_inv]
    have hle := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 451 / 301)
    nlinarith
  have h3 : (17 / 100 + 1 / 3 : ℝ) * Real.log (1 - 1 / (2 * (17 / 100 + 1 / 3))) <
      -151 / 60 := by
    have hval : 1 - 1 / (2 * (17 / 100 + 1 / 3 : ℝ)) = (151 : ℝ)⁻¹ := by norm_num
    rw [hval, Real.log_inv]
    have hexp1 : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hexp5 : Real.exp (5 : ℝ) < (151 : ℝ) := by
      have hpow : Real.exp 1 ^ 5 < (2.72 : ℝ) ^ 5 :=
        pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
      have h5 : Real.exp ((5 : ℕ) * 1) = Real.exp 1 ^ 5 := Real.exp_nat_mul 1 5
      norm_num at h5 hpow ⊢
      linarith
    have hlog151 : (5 : ℝ) < Real.log 151 :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp5
    nlinarith
  have h4 : (1 / 2 : ℝ) * Real.log ((17 / 100 + 1) / (17 / 100)) < 1 := by
    have hval : (17 / 100 + 1 : ℝ) / (17 / 100) = 117 / 17 := by norm_num
    rw [hval]
    have hexp1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp2 : (117 / 17 : ℝ) < Real.exp 2 := by
      have hpow : (2.71 : ℝ) ^ 2 < Real.exp 1 ^ 2 :=
        pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
      have h2' : Real.exp ((2 : ℕ) * 1) = Real.exp 1 ^ 2 := Real.exp_nat_mul 1 2
      norm_num at h2' hpow ⊢
      linarith
    have hlog : Real.log (117 / 17 : ℝ) < 2 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp2
    linarith
  have h5 : -cf3 (17 / 100 + 1 : ℝ) + cf3 (17 / 100) < 9 / 10 := by
    rw [cf3_eq_div_psi1Three (by norm_num) (by rw [cfB3_def]; norm_num),
      cf3_eq_div_psi1Three (by norm_num) (by rw [cfB3_def]; norm_num)]
    simp only [psi1Three_def]
    norm_num
  linarith

end Papers.arxiv_1712_02107
