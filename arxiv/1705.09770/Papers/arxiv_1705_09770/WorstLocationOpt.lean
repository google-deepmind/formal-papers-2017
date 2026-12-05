module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Hazim Shakhatreh, Abdallah Khreishah, Bo Ji,
"Providing Wireless Coverage to High-rise Buildings Using UAVs",
arXiv:1705.09770 (v1), https://arxiv.org/abs/1705.09770.
Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_1705_09770.WorstLocationGeometry

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Worst-Location Optimization and Optimal Incident Angle (Section IV.A, Theorem 1)

This module formalizes the calculus, strict convexity, cubic root analysis, numerical bounds,
global placement optimality and uniqueness, box-wide path-loss refutation, and back-edge
dominance regime from Theorem 1 and Equations (8)–(12) of Shakhatreh, Khreishah, and Ji
(`arXiv:1705.09770v1`).

## Main declarations

* `Papers.arxiv_1705_09770.anglePathLossDerivRaw`, `anglePathLossDeriv`, `optCosCubic`,
  `anglePathLossSecondDeriv`, `strictConvexOn_anglePathLoss`: first and second derivatives,
  cubic stationarity equation, and strict convexity on $(0, \pi / 2]$.
* `Papers.arxiv_1705_09770.optIncidentCos`, `optIncidentAngle`, `ituOptIncidentCos`,
  `ituOptIncidentAngle`, `ituOptIncidentCos_mem_Ioo_tight`, `ituOptIncidentAngle_deg_mem_Ioo`,
  `arccos_paperOptCos_deg_mem_Ioo`, `exists_ituOptCosCubic_root_pos_gt_one`,
  `exists_ituOptCosCubic_root_neg_lt_neg_one`: unique valid cosine root, tight angle bounds,
  and the two non-valid real roots.
* `Papers.arxiv_1705_09770.anglePathLoss_optIncidentAngle_le`,
  `userPathLoss_midBuildingUav_optBuildingHorizDist_le`,
  `userPathLoss_midBuildingUav_optBuildingHorizDist_lt_of_ne`,
  `ituUserPathLoss_midBuildingUav_ituOptBuildingHorizDist_le`,
  `minTransmitPowerDb_midBuildingUav_ituOptBuildingHorizDist_le`: global optimality and
  uniqueness for the back-wall corners.
* `Papers.arxiv_1705_09770.userPathLoss_midBuildingUav_worstCorner00_lt_backMid_at_opt`,
  `disproof_worstCorner_maxPathLoss`, `userPathLoss_midBuildingUav_backEdge_le_worstCorner00`,
  `caseOne_benchmark_pythag_nonneg`, `caseOne_benchmark_optBuildingHorizDist_pos`,
  `caseOne_benchmark_ituUserPathLoss_le`, `caseOne_benchmark_disproof_worstCorner`: box-wide
  path-loss refutation, back-edge dominance regime, and concrete benchmark witnesses.

## Source correspondence

* Section IV.A, Theorem 1 and Equations (8)–(12): `anglePathLossDerivRaw`,
  `anglePathLossDeriv`, `optCosCubic`, `anglePathLossSecondDeriv`, `strictConvexOn_anglePathLoss`,
  `optIncidentCos`, `optIncidentAngle`, `ituOptIncidentCos_mem_Ioo_tight`,
  `ituOptIncidentAngle_deg_mem_Ioo`, `arccos_paperOptCos_deg_mem_Ioo`,
  `anglePathLoss_optIncidentAngle_le`, `userPathLoss_midBuildingUav_optBuildingHorizDist_le`,
  `userPathLoss_midBuildingUav_optBuildingHorizDist_lt_of_ne`.
* Section IV.A (`ICC.tex:138`): `userPathLoss_midBuildingUav_worstCorner00_lt_backMid_at_opt`,
  `disproof_worstCorner_maxPathLoss`, `userPathLoss_midBuildingUav_backEdge_le_worstCorner00`.

## Formalization notes

* Section IV.A (`ICC.tex:138`) claims the back-wall corners maximize path loss over the building.
  At the Theorem 1 placement, `(x_b, 0.5 * y_b, 0)` always has strictly larger path loss than
  `worstCorner00 x_b` (`disproof_worstCorner_maxPathLoss`).
* Rounding $\cos \theta^*$ to `0.6606` gives $\arccos(0.6606) \in (48.654^\circ, 48.655^\circ)$,
  while the exact root gives $\theta^* \in (48.652^\circ, 48.654^\circ)$.
-/

public section

namespace Papers.arxiv_1705_09770

/-! ### Derivatives, Cubic Stationarity Equation, and Strict Convexity -/

/-- Unsimplified first derivative of `anglePathLoss` with respect to $\theta$ via the chain rule. -/
noncomputable def anglePathLossDerivRaw (w g3 deltaH theta : ℝ) : ℝ :=
  (w / Real.log 10) * ((-deltaH * Real.cos theta / Real.sin theta ^ 2) / (deltaH / Real.sin theta))
    + 2 * g3 * Real.sin theta * (1 - Real.cos theta)
/-- Unfolding lemma for `anglePathLossDerivRaw`. -/
theorem anglePathLossDerivRaw_def (w g3 deltaH theta : ℝ) :
    anglePathLossDerivRaw w g3 deltaH theta = (w / Real.log 10) *
      ((-deltaH * Real.cos theta / Real.sin theta ^ 2) / (deltaH / Real.sin theta)) +
      2 * g3 * Real.sin theta * (1 - Real.cos theta) := by rfl
/-- Simplified first derivative $\frac{dL(\theta)}{d\theta} = -\frac{w}{\ln 10}
\frac{\cos \theta}{\sin \theta} + 2 g_3 \sin \theta (1 - \cos \theta)$. -/
noncomputable def anglePathLossDeriv (w g3 theta : ℝ) : ℝ :=
  -(w / Real.log 10) * (Real.cos theta / Real.sin theta) +
    2 * g3 * Real.sin theta * (1 - Real.cos theta)
/-- Unfolding lemma for `anglePathLossDeriv`. -/
theorem anglePathLossDeriv_def (w g3 theta : ℝ) :
    anglePathLossDeriv w g3 theta =
      -(w / Real.log 10) * (Real.cos theta / Real.sin theta) +
        2 * g3 * Real.sin theta * (1 - Real.cos theta) := by rfl
/-- Equality between `anglePathLossDerivRaw` and `anglePathLossDeriv` for $\Delta h \ne 0$,
$\sin \theta \ne 0$. -/
theorem anglePathLossDerivRaw_eq_anglePathLossDeriv {w g3 deltaH theta : ℝ}
    (hAlt : deltaH ≠ 0) (hSin : Real.sin theta ≠ 0) :
    anglePathLossDerivRaw w g3 deltaH theta = anglePathLossDeriv w g3 theta := by
  unfold anglePathLossDerivRaw anglePathLossDeriv; congr 1; field_simp

/-- The derivative of `anglePathLoss` with respect to $\theta$ is `anglePathLossDeriv w g3 theta`
whenever $\Delta h \ne 0$ and $\sin \theta \ne 0$. -/
theorem hasDerivAt_anglePathLoss (w f_Ghz g1 g2 g3 g4 deltaH d2D : ℝ) {theta : ℝ}
    (hAlt : deltaH ≠ 0) (hSin : Real.sin theta ≠ 0) :
    HasDerivAt (anglePathLoss w f_Ghz g1 g2 g3 g4 deltaH d2D)
      (anglePathLossDeriv w g3 theta) theta := by
  rw [← anglePathLossDerivRaw_eq_anglePathLossDeriv hAlt hSin,
    show anglePathLoss w f_Ghz g1 g2 g3 g4 deltaH d2D =
      fun t ↦ w * Real.logb 10 (deltaH / Real.sin t)
      + w * Real.logb 10 f_Ghz + g1 + g2 + g3 * (1 - Real.cos t) ^ 2 + g4 * d2D from
      funext (anglePathLoss_def _ _ _ _ _ _ _ _)]
  unfold anglePathLossDerivRaw
  have hquot : HasDerivAt (fun t ↦ deltaH / Real.sin t)
      (-deltaH * Real.cos theta / Real.sin theta ^ 2) theta := by
    convert (hasDerivAt_const theta deltaH).fun_div (Real.hasDerivAt_sin theta) hSin using 1; ring
  have hterm1 : HasDerivAt (fun t ↦ w * Real.logb 10 (deltaH / Real.sin t)) ((w / Real.log 10) *
      ((-deltaH * Real.cos theta / Real.sin theta ^ 2) / (deltaH / Real.sin theta))) theta := by
    rw [show (fun t ↦ w * Real.logb 10 (deltaH / Real.sin t)) =
        (fun t ↦ (w / Real.log 10) * Real.log (deltaH / Real.sin t)) by
      ext t; unfold Real.logb; ring]
    exact (hquot.log (div_ne_zero hAlt hSin)).const_mul (w / Real.log 10)
  have hsub : HasDerivAt (fun t ↦ 1 - Real.cos t) (Real.sin theta) theta := by
    convert (hasDerivAt_const theta (1 : ℝ)).fun_sub (Real.hasDerivAt_cos theta) using 1; ring
  have hterm2 : HasDerivAt (fun t ↦ g3 * (1 - Real.cos t) ^ 2)
      (2 * g3 * Real.sin theta * (1 - Real.cos theta)) theta := by
    convert (hsub.fun_pow 2).const_mul g3 using 1; ring
  exact (((hterm1.add_const _).add_const g1).add_const g2).fun_add hterm2 |>.add_const _

/-- The cubic polynomial $P(u) = 2 g_3 u^3 - 2 g_3 u^2 - (\frac{w}{\ln 10} + 2 g_3) u + 2 g_3$
in $u = \cos \theta$. -/
noncomputable def optCosCubic (w g3 u : ℝ) : ℝ :=
  2 * g3 * u ^ 3 - 2 * g3 * u ^ 2 - (w / Real.log 10 + 2 * g3) * u + 2 * g3
/-- Unfolding lemma for `optCosCubic`. -/
theorem optCosCubic_def (w g3 u : ℝ) :
    optCosCubic w g3 u =
      2 * g3 * u ^ 3 - 2 * g3 * u ^ 2 - (w / Real.log 10 + 2 * g3) * u + 2 * g3 := by rfl
/-- Factored form of `optCosCubic`: $P(u) = 2 g_3 (1 - u^2)(1 - u) - \frac{w}{\ln 10} u$. -/
theorem optCosCubic_eq_factored (w g3 u : ℝ) :
    optCosCubic w g3 u = 2 * g3 * (1 - u ^ 2) * (1 - u) - (w / Real.log 10) * u := by
  unfold optCosCubic; ring

/-- Exact algebraic bridge: for $\sin \theta \ne 0$,
$\frac{dL(\theta)}{d\theta} = \frac{\mathrm{optCosCubic}(w, g_3, \cos \theta)}{\sin \theta}$. -/
theorem anglePathLossDeriv_eq_optCosCubic_div_sin (w g3 : ℝ) {theta : ℝ}
    (hSin : Real.sin theta ≠ 0) :
    anglePathLossDeriv w g3 theta = optCosCubic w g3 (Real.cos theta) / Real.sin theta := by
  rw [anglePathLossDeriv_def, optCosCubic_eq_factored, eq_div_iff hSin,
    show 1 - Real.cos theta ^ 2 = Real.sin theta ^ 2 by linarith [Real.sin_sq_add_cos_sq theta]]
  field_simp; ring

/-- For $\sin \theta \ne 0$, `anglePathLossDeriv w g3 theta = 0` iff
`optCosCubic w g3 (Real.cos theta) = 0`. -/
theorem anglePathLossDeriv_eq_zero_iff_optCosCubic_eq_zero {w g3 theta : ℝ}
    (hSin : Real.sin theta ≠ 0) :
    anglePathLossDeriv w g3 theta = 0 ↔ optCosCubic w g3 (Real.cos theta) = 0 := by
  rw [anglePathLossDeriv_eq_optCosCubic_div_sin w g3 hSin, div_eq_zero_iff]; simp [hSin]

/-- Second derivative $\frac{d^2 L}{d\theta^2} = \frac{w}{\ln 10} \frac{1}{\sin^2 \theta} +
2 g_3 \cos \theta (1 - \cos \theta) + 2 g_3 \sin^2 \theta$. -/
noncomputable def anglePathLossSecondDeriv (w g3 theta : ℝ) : ℝ :=
  (w / Real.log 10) * (1 / Real.sin theta ^ 2) + 2 * g3 * Real.cos theta * (1 - Real.cos theta)
    + 2 * g3 * Real.sin theta ^ 2
/-- Unfolding lemma for `anglePathLossSecondDeriv`. -/
theorem anglePathLossSecondDeriv_def (w g3 theta : ℝ) : anglePathLossSecondDeriv w g3 theta =
    (w / Real.log 10) * (1 / Real.sin theta ^ 2) + 2 * g3 * Real.cos theta * (1 - Real.cos theta)
      + 2 * g3 * Real.sin theta ^ 2 := by rfl

/-- The derivative of `anglePathLossDeriv w g3` is `anglePathLossSecondDeriv w g3 theta` whenever
$\sin \theta \ne 0$. -/
theorem hasDerivAt_anglePathLossDeriv (w g3 : ℝ) {theta : ℝ} (hSin : Real.sin theta ≠ 0) :
    HasDerivAt (anglePathLossDeriv w g3) (anglePathLossSecondDeriv w g3 theta) theta := by
  unfold anglePathLossDeriv anglePathLossSecondDeriv
  have hcot : HasDerivAt (fun t ↦ Real.cos t / Real.sin t) (-1 / Real.sin theta ^ 2) theta := by
    convert (Real.hasDerivAt_cos theta).fun_div (Real.hasDerivAt_sin theta) hSin using 1
    congr 1; linarith [Real.sin_sq_add_cos_sq theta]
  have hsub : HasDerivAt (fun t ↦ 1 - Real.cos t) (Real.sin theta) theta := by
    convert (hasDerivAt_const theta (1 : ℝ)).fun_sub (Real.hasDerivAt_cos theta) using 1; ring
  convert (hcot.const_mul (-(w / Real.log 10))).fun_add
    (((Real.hasDerivAt_sin theta).const_mul (2 * g3)).fun_mul hsub) using 1; ring

/-- Strict positivity of `anglePathLossSecondDeriv w g3 theta` on $(0, \pi / 2]$. -/
theorem anglePathLossSecondDeriv_pos {w g3 theta : ℝ}
    (hw : 0 < w) (hg3 : 0 ≤ g3) (htheta : theta ∈ Set.Ioc 0 (Real.pi / 2)) :
    0 < anglePathLossSecondDeriv w g3 theta := by
  unfold anglePathLossSecondDeriv
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi htheta.1 (by linarith [Real.pi_pos, htheta.2])
  have hcos_nn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, htheta.1], htheta.2⟩
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have h1 : 0 < (w / Real.log 10) * (1 / Real.sin theta ^ 2) := by positivity
  have h2 : 0 ≤ 2 * g3 * Real.cos theta * (1 - Real.cos theta) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one theta))
  linarith [show 0 ≤ 2 * g3 * Real.sin theta ^ 2 by positivity]

/-- Strict convexity of `anglePathLoss` on $(0, \pi / 2]$ for $w > 0$, $g_3 \ge 0$,
$\Delta h \ne 0$. -/
theorem strictConvexOn_anglePathLoss {w f_Ghz g1 g2 g3 g4 deltaH d2D : ℝ}
    (hw : 0 < w) (hg3 : 0 ≤ g3) (hAlt : deltaH ≠ 0) :
    StrictConvexOn ℝ (Set.Ioc 0 (Real.pi / 2))
      (anglePathLoss w f_Ghz g1 g2 g3 g4 deltaH d2D) := by
  have hsin : ∀ t ∈ Set.Ioc 0 (Real.pi / 2), Real.sin t ≠ 0 := fun t ht ↦
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [Real.pi_pos, ht.2]))
  refine strictConvexOn_of_deriv2_pos (convex_Ioc 0 (Real.pi / 2)) (fun t ht ↦
    (hasDerivAt_anglePathLoss w f_Ghz g1 g2 g3 g4 deltaH d2D hAlt
      (hsin t ht)).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [interior_Ioc] at ht
  have hev : deriv (anglePathLoss w f_Ghz g1 g2 g3 g4 deltaH d2D) =ᶠ[nhds t]
      anglePathLossDeriv w g3 := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
    (hasDerivAt_anglePathLoss w f_Ghz g1 g2 g3 g4 deltaH d2D hAlt
      (hsin s ⟨hs.1, le_of_lt hs.2⟩)).deriv
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
  rw [hev.deriv_eq, (hasDerivAt_anglePathLossDeriv w g3 (hsin t ⟨ht.1, le_of_lt ht.2⟩)).deriv]
  exact anglePathLossSecondDeriv_pos hw hg3 ⟨ht.1, le_of_lt ht.2⟩

/-! ### Root Analysis of the Cubic Equation and Optimal Incident Angle -/

/-- Value of `optCosCubic w g3` at $u = 0$: $\mathrm{optCosCubic}(w, g_3, 0) = 2 g_3$. -/
@[simp, grind =]
theorem optCosCubic_zero (w g3 : ℝ) : optCosCubic w g3 0 = 2 * g3 := by simp [optCosCubic]
/-- Value of `optCosCubic w g3` at $u = 1$: $\mathrm{optCosCubic}(w, g_3, 1) = -w / \ln 10$. -/
@[simp, grind =]
theorem optCosCubic_one (w g3 : ℝ) : optCosCubic w g3 1 = -(w / Real.log 10) := by
  rw [optCosCubic_eq_factored]; ring

/-- For $w > 0$ and $g_3 \ge 0$, `optCosCubic w g3` is strictly decreasing on $[0, 1]$. -/
theorem optCosCubic_strictAntiOn_Icc {w g3 : ℝ} (hw : 0 < w) (hg3 : 0 ≤ g3) :
    StrictAntiOn (optCosCubic w g3) (Set.Icc 0 1) := by
  intro u1 hu1 u2 hu2 h12; rw [optCosCubic_eq_factored, optCosCubic_eq_factored]
  have hlin := mul_lt_mul_of_pos_left h12 (div_pos hw (Real.log_pos (by norm_num : (1 : ℝ) < 10)))
  have hprod : (1 - u2 ^ 2) * (1 - u2) ≤ (1 - u1 ^ 2) * (1 - u1) :=
    mul_le_mul (by nlinarith [hu1.1, hu2.1]) (by linarith) (sub_nonneg.mpr hu2.2)
      (by nlinarith [hu1.1, hu1.2])
  linarith [mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2 * g3)]

/-- For $w > 0$ and $g_3 > 0$, `optCosCubic w g3 u` is strictly positive on $[-1, 0]$. -/
theorem optCosCubic_pos_on_Icc_neg_one_zero {w g3 u : ℝ}
    (hw : 0 < w) (hg3 : 0 < g3) (hu : u ∈ Set.Icc (-1) 0) :
    0 < optCosCubic w g3 u := by
  rw [optCosCubic_eq_factored]
  have hwlog : 0 < w / Real.log 10 := div_pos hw (Real.log_pos (by norm_num))
  rcases eq_or_lt_of_le hu.1 with rfl | hgt
  · linarith
  · have h3 : 0 < 2 * g3 * (1 - u ^ 2) * (1 - u) :=
      mul_pos (mul_pos (by positivity) (by nlinarith [hu.2])) (by linarith [hu.2])
    linarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : -(w / Real.log 10) ≤ 0) hu.2]

/-- For $w > 0$ and $g_3 > 0$, `optCosCubic w g3` has a unique root in $(0, 1)$. -/
theorem existsUnique_optCosCubic_root_Ioo {w g3 : ℝ} (hw : 0 < w) (hg3 : 0 < g3) :
    ∃! u, u ∈ Set.Ioo 0 1 ∧ optCosCubic w g3 u = 0 := by
  have hcont : ContinuousOn (optCosCubic w g3) (Set.Icc 0 1) := by unfold optCosCubic; fun_prop
  have h0 : 0 < optCosCubic w g3 0 := by rw [optCosCubic_zero]; positivity
  have h1 : optCosCubic w g3 1 < 0 := by
    rw [optCosCubic_one]; linarith [div_pos hw (Real.log_pos (by norm_num : (1 : ℝ) < 10))]
  obtain ⟨u, huIcc, hu0⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont
    ⟨le_of_lt h1, le_of_lt h0⟩
  have huIoo : u ∈ Set.Ioo 0 1 := ⟨lt_of_le_of_ne huIcc.1 (by rintro rfl; linarith),
    lt_of_le_of_ne huIcc.2 (by rintro rfl; linarith)⟩
  exact ⟨u, ⟨huIoo, hu0⟩, fun v ⟨hvIoo,
    hv0⟩ ↦ (optCosCubic_strictAntiOn_Icc hw (le_of_lt hg3)).injOn
    (Set.Ioo_subset_Icc_self hvIoo) (Set.Ioo_subset_Icc_self huIoo) (hv0.trans hu0.symm)⟩

/-- For $w > 0$ and $g_3 > 0$, `optCosCubic w g3` has a unique valid cosine root in $[-1, 1]$. -/
theorem existsUnique_optCosCubic_root_Icc {w g3 : ℝ} (hw : 0 < w) (hg3 : 0 < g3) :
    ∃! u, u ∈ Set.Icc (-1) 1 ∧ optCosCubic w g3 u = 0 := by
  obtain ⟨u, ⟨huIoo, hu0⟩, hunique⟩ := existsUnique_optCosCubic_root_Ioo hw hg3
  refine ⟨u, ⟨⟨by linarith [huIoo.1], le_of_lt huIoo.2⟩, hu0⟩, fun v ⟨hvIcc, hv0⟩ ↦ ?_⟩
  have hv_pos : 0 < v := by
    by_contra! hle; linarith [optCosCubic_pos_on_Icc_neg_one_zero hw hg3 ⟨hvIcc.1, hle⟩]
  have hv_lt1 : v < 1 := lt_of_le_of_ne hvIcc.2 fun h ↦ by
    subst h; rw [optCosCubic_one] at hv0
    linarith [div_pos hw (Real.log_pos (by norm_num : (1 : ℝ) < 10))]
  exact hunique v ⟨⟨hv_pos, hv_lt1⟩, hv0⟩

/-- The unique valid optimal cosine $\cos \theta^* \in (0, 1)$ solving `optCosCubic w g3 u = 0`
when $w > 0$ and $g_3 > 0$ (defaulting to $0$ outside the positive parameter domain). -/
noncomputable def optIncidentCos (w g3 : ℝ) : ℝ :=
  if h : 0 < w ∧ 0 < g3 then (existsUnique_optCosCubic_root_Ioo h.1 h.2).choose else 0

/-- For $w > 0$ and $g_3 > 0$, `optIncidentCos w g3` lies strictly between $0$ and $1$. -/
theorem optIncidentCos_mem_Ioo {w g3 : ℝ} (hw : 0 < w) (hg3 : 0 < g3) :
    optIncidentCos w g3 ∈ Set.Ioo 0 1 := by
  simp only [optIncidentCos, hw, hg3, and_self, ↓reduceDIte]
  exact (existsUnique_optCosCubic_root_Ioo hw hg3).choose_spec.1.1

/-- For $w > 0$ and $g_3 > 0$, `optIncidentCos w g3` is a root of `optCosCubic w g3`. -/
@[simp, grind =]
theorem optCosCubic_optIncidentCos {w g3 : ℝ} (hw : 0 < w) (hg3 : 0 < g3) :
    optCosCubic w g3 (optIncidentCos w g3) = 0 := by
  simp only [optIncidentCos, hw, hg3, and_self, ↓reduceDIte]
  exact (existsUnique_optCosCubic_root_Ioo hw hg3).choose_spec.1.2

/-- Any root of `optCosCubic w g3` in $[-1, 1]$ equals `optIncidentCos w g3`. -/
theorem eq_optIncidentCos_of_mem_Icc_of_optCosCubic_eq_zero {w g3 u : ℝ}
    (hw : 0 < w) (hg3 : 0 < g3) (hu : u ∈ Set.Icc (-1) 1) (hroot : optCosCubic w g3 u = 0) :
    u = optIncidentCos w g3 := by
  obtain ⟨_, _, hunique⟩ := existsUnique_optCosCubic_root_Icc hw hg3
  have hIoo := optIncidentCos_mem_Ioo hw hg3
  exact (hunique u ⟨hu, hroot⟩).trans
    (hunique _ ⟨⟨by linarith [hIoo.1], le_of_lt hIoo.2⟩, optCosCubic_optIncidentCos hw hg3⟩).symm

/-- Optimal incident angle $\theta^* = \arccos(\mathrm{optIncidentCos}(w, g_3))$. -/
noncomputable def optIncidentAngle (w g3 : ℝ) : ℝ := Real.arccos (optIncidentCos w g3)
/-- Unfolding lemma for `optIncidentAngle`. -/
theorem optIncidentAngle_def (w g3 : ℝ) :
    optIncidentAngle w g3 = Real.arccos (optIncidentCos w g3) := by rfl
/-- For $w > 0$ and $g_3 > 0$, `optIncidentAngle w g3` lies strictly between $0$ and $\pi / 2$. -/
theorem optIncidentAngle_mem_Ioo {w g3 : ℝ} (hw : 0 < w) (hg3 : 0 < g3) :
    optIncidentAngle w g3 ∈ Set.Ioo 0 (Real.pi / 2) :=
  ⟨Real.arccos_pos.mpr (optIncidentCos_mem_Ioo hw hg3).2,
    Real.arccos_lt_pi_div_two.mpr (optIncidentCos_mem_Ioo hw hg3).1⟩
/-- For $w > 0$ and $g_3 > 0$, $\cos(\mathrm{optIncidentAngle}(w, g_3)) =
\mathrm{optIncidentCos}(w, g_3)$. -/
@[simp, grind =]
theorem cos_optIncidentAngle {w g3 : ℝ} (hw : 0 < w) (hg3 : 0 < g3) :
    Real.cos (optIncidentAngle w g3) = optIncidentCos w g3 :=
  Real.cos_arccos (by linarith [(optIncidentCos_mem_Ioo hw hg3).1])
    (le_of_lt (optIncidentCos_mem_Ioo hw hg3).2)
/-- For $w > 0$ and $g_3 > 0$, $\sin(\mathrm{optIncidentAngle}(w, g_3)) > 0$. -/
theorem sin_optIncidentAngle_pos {w g3 : ℝ} (hw : 0 < w) (hg3 : 0 < g3) :
    0 < Real.sin (optIncidentAngle w g3) :=
  Real.sin_pos_of_pos_of_lt_pi (optIncidentAngle_mem_Ioo hw hg3).1
    (by linarith [Real.pi_pos, (optIncidentAngle_mem_Ioo hw hg3).2])
/-- For $w > 0$ and $g_3 > 0$, `anglePathLossDeriv w g3` vanishes at `optIncidentAngle w g3`. -/
@[simp, grind =]
theorem anglePathLossDeriv_optIncidentAngle {w g3 : ℝ} (hw : 0 < w) (hg3 : 0 < g3) :
    anglePathLossDeriv w g3 (optIncidentAngle w g3) = 0 := by
  rw [anglePathLossDeriv_eq_zero_iff_optCosCubic_eq_zero
      (ne_of_gt (sin_optIncidentAngle_pos hw hg3)),
    cos_optIncidentAngle hw hg3, optCosCubic_optIncidentCos hw hg3]

/-! ### ITU-R M.2135 Numerical Bounds on the Optimal Cosine and Angle -/

/-- Optimal incident cosine under the ITU-R M.2135 constants ($w = 20$, $g_3 = 15$). -/
noncomputable def ituOptIncidentCos : ℝ := optIncidentCos ituW ituG3
/-- Unfolding lemma for `ituOptIncidentCos`. -/
theorem ituOptIncidentCos_def : ituOptIncidentCos = optIncidentCos ituW ituG3 := by rfl
/-- Optimal incident angle under the ITU-R M.2135 constants ($w = 20$, $g_3 = 15$). -/
noncomputable def ituOptIncidentAngle : ℝ := optIncidentAngle ituW ituG3
/-- Unfolding lemma for `ituOptIncidentAngle`. -/
theorem ituOptIncidentAngle_def : ituOptIncidentAngle = optIncidentAngle ituW ituG3 := by rfl
/-- The 4-decimal numerical value $\cos \theta = 0.6606$. -/
def paperOptCos : ℝ := 0.6606
/-- The 4-decimal numerical value $\cos \theta = 1.4117$ for the positive invalid root. -/
def paperInvalidCosPos : ℝ := 1.4117
/-- The 4-decimal numerical value $\cos \theta = -1.0723$ for the negative invalid root. -/
def paperInvalidCosNeg : ℝ := -1.0723
/-- The 3-decimal numerical value $\theta = 48.654^\circ$ in degrees. -/
def paperOptAngleDeg : ℝ := 48.654
/-- The numerical optimal incident angle $48.654^\circ$ converted to radians. -/
noncomputable def paperOptAngleRad : ℝ := 48.654 * Real.pi / 180
/-- Unfolding lemma for `paperOptCos`. -/
theorem paperOptCos_def : paperOptCos = 0.6606 := by rfl
/-- Unfolding lemma for `paperInvalidCosPos`. -/
theorem paperInvalidCosPos_def : paperInvalidCosPos = 1.4117 := by rfl
/-- Unfolding lemma for `paperInvalidCosNeg`. -/
theorem paperInvalidCosNeg_def : paperInvalidCosNeg = -1.0723 := by rfl
/-- Unfolding lemma for `paperOptAngleDeg`. -/
theorem paperOptAngleDeg_def : paperOptAngleDeg = 48.654 := by rfl
/-- Unfolding lemma for `paperOptAngleRad`. -/
theorem paperOptAngleRad_def : paperOptAngleRad = 48.654 * Real.pi / 180 := by rfl

private theorem log_ten_gt : 2.302585 < Real.log 10 := by
  linarith [Real.log_two_gt_d9, Real.log_five_gt_d9, Real.log_ten_eq]
private theorem log_ten_lt : Real.log 10 < 2.302586 := by
  linarith [Real.log_two_lt_d9, Real.log_five_lt_d9, Real.log_ten_eq]

private theorem ituOptCosCubic_pos {u : ℝ}
    (h : 20 * u < (2 * 15 * (1 - u ^ 2) * (1 - u)) * Real.log 10) :
    0 < optCosCubic ituW ituG3 u := by
  rw [optCosCubic_eq_factored, ituW_def, ituG3_def, sub_pos, div_mul_eq_mul_div,
    div_lt_iff₀ (by linarith [log_ten_gt])]; exact h
private theorem ituOptCosCubic_neg {u : ℝ}
    (h : (2 * 15 * (1 - u ^ 2) * (1 - u)) * Real.log 10 < 20 * u) :
    optCosCubic ituW ituG3 u < 0 := by
  rw [optCosCubic_eq_factored, ituW_def, ituG3_def, sub_lt_zero, div_mul_eq_mul_div,
    lt_div_iff₀ (by linarith [log_ten_gt])]; exact h

/-- Tight numerical bracketing $0.66061 < \mathrm{ituOptIncidentCos} < 0.66063$ of the unique
valid root `ituOptIncidentCos`. -/
theorem ituOptIncidentCos_mem_Ioo_tight : ituOptIncidentCos ∈ Set.Ioo 0.66061 0.66063 := by
  have hlow_pos : 0 < optCosCubic ituW ituG3 0.66061 := ituOptCosCubic_pos (by
    linarith [mul_le_mul_of_nonneg_left (le_of_lt log_ten_gt)
      (by norm_num : (0 : ℝ) ≤ 2 * 15 * (1 - 0.66061 ^ 2) * (1 - 0.66061))])
  have hhigh_neg : optCosCubic ituW ituG3 0.66063 < 0 := ituOptCosCubic_neg (by
    linarith [mul_le_mul_of_nonneg_left (le_of_lt log_ten_lt)
      (by norm_num : (0 : ℝ) ≤ 2 * 15 * (1 - 0.66063 ^ 2) * (1 - 0.66063))])
  have hroot := optCosCubic_optIncidentCos ituW_pos ituG3_pos
  have hanti := optCosCubic_strictAntiOn_Icc ituW_pos (le_of_lt ituG3_pos)
  have hIoo := optIncidentCos_mem_Ioo ituW_pos ituG3_pos
  rw [← ituOptIncidentCos_def] at hroot hIoo
  have hmem : ituOptIncidentCos ∈ Set.Icc 0 1 := ⟨le_of_lt hIoo.1, le_of_lt hIoo.2⟩
  exact ⟨by by_contra! h; linarith [hanti.antitoneOn hmem (by norm_num) h],
    by by_contra! h; linarith [hanti.antitoneOn (by norm_num) hmem h]⟩

/-- Numerical bracketing $0.6605 < \mathrm{ituOptIncidentCos} < 0.6607$ matching `paperOptCos`. -/
theorem ituOptIncidentCos_mem_Ioo : ituOptIncidentCos ∈ Set.Ioo 0.6605 0.6607 :=
  ⟨by linarith [ituOptIncidentCos_mem_Ioo_tight.1], by linarith [ituOptIncidentCos_mem_Ioo_tight.2]⟩

/-- The optimal cosine `ituOptIncidentCos` is within $10^{-4}$ of `paperOptCos = 0.6606`. -/
theorem abs_ituOptIncidentCos_sub_paperOptCos_lt : |ituOptIncidentCos - paperOptCos| < 1e-4 := by
  have h := ituOptIncidentCos_mem_Ioo; rw [paperOptCos_def, abs_lt]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private noncomputable def cosPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)
private noncomputable def sinPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)

private theorem hasDerivAt_sinPoly (n : ℕ) (x : ℝ) : HasDerivAt (sinPoly n) (cosPoly n x) x := by
  unfold sinPoly cosPoly
  convert HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (n + 1)) ↦ (((hasDerivAt_pow (2 * k + 1)
    x).const_mul ((-1 : ℝ) ^ k)).div_const (Nat.factorial (2 * k + 1) : ℝ)) using 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]; field_simp

private theorem hasDerivAt_cosPoly_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (cosPoly (n + 1)) (-sinPoly n x) x := by
  unfold cosPoly sinPoly
  rw [show (fun t ↦ ∑ k ∈ Finset.range (n + 2), (-1 : ℝ) ^ k * t ^ (2 * k) /
      (Nat.factorial (2 * k) : ℝ)) = (fun t ↦ (∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)) / (Nat.factorial (2 * (k + 1)) : ℝ)) + 1) by
    ext t; rw [Finset.sum_range_succ']; simp]
  convert (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (n + 1)) ↦
    (((hasDerivAt_pow (2 * (k + 1)) x).const_mul ((-1 : ℝ) ^ (k + 1))).div_const
      (Nat.factorial (2 * (k + 1)) : ℝ))).add_const 1 using 1
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfac : Nat.factorial (2 * (k + 1)) = (2 * k + 2) * Nat.factorial (2 * k + 1) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ]
  have hne1 : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne2 : (Nat.factorial (2 * k + 1) : ℝ) ≠ 0 := by positivity
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, hfac, Nat.cast_mul, pow_succ]
  push_cast; field_simp; ring

private theorem nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (h0 : 0 ≤ f 0) (hf' : ∀ t, 0 ≤ t → 0 ≤ f' t) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x :=
  le_trans h0 (monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hd t).deriv]; exact hf' t (le_of_lt (by simpa [interior_Ici] using ht)))
    (Set.mem_Ici.mpr le_rfl) hx hx)

private theorem cosPoly_alt_nonneg (n : ℕ) :
    ∀ x, 0 ≤ x → 0 ≤ (-1 : ℝ) ^ n * (cosPoly n x - Real.cos x) := by
  induction n with
  | zero => intro x _; simp [cosPoly]; linarith [Real.cos_le_one x]
  | succ n ih =>
    have hsin : ∀ x, 0 ≤ x → 0 ≤ (-1 : ℝ) ^ n * (sinPoly n x - Real.sin x) := fun x hx ↦
      nonneg_of_deriv_nonneg (f := fun t ↦ (-1 : ℝ) ^ n * (sinPoly n t - Real.sin t))
        (f' := fun t ↦ (-1 : ℝ) ^ n * (cosPoly n t - Real.cos t))
        (fun t ↦ ((hasDerivAt_sinPoly n t).fun_sub (Real.hasDerivAt_sin t)).const_mul _)
        (by simp [sinPoly]) ih hx
    intro x hx
    refine nonneg_of_deriv_nonneg
      (f := fun t ↦ (-1 : ℝ) ^ (n + 1) * (cosPoly (n + 1) t - Real.cos t))
      (f' := fun t ↦ (-1 : ℝ) ^ n * (sinPoly n t - Real.sin t))
      (fun t ↦ by
        convert ((hasDerivAt_cosPoly_succ n t).fun_sub (Real.hasDerivAt_cos t)).const_mul
          ((-1 : ℝ) ^ (n + 1)) using 1; rw [pow_succ]; ring)
      (by have hc0 : cosPoly (n + 1) 0 = 1 := by unfold cosPoly; rw [Finset.sum_range_succ']; simp
          simp [hc0]) hsin hx

private theorem arccos_deg_gt_of_cosPoly5 {c d r : ℝ} (hc : c ∈ Set.Icc (-1) 1)
    (hr : d * Real.pi / 180 < r) (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi)
    (hcos : c < cosPoly 5 r) : d < Real.arccos c * 180 / Real.pi := by
  have hb := cosPoly_alt_nonneg 5 r hr0; norm_num at hb
  have hlt := Real.arccos_lt_arccos hc.1 (by linarith : c < Real.cos r) (Real.cos_le_one r)
  rw [Real.arccos_cos hr0 hrpi] at hlt; rw [lt_div_iff₀ Real.pi_pos]; linarith [lt_trans hr hlt]

private theorem arccos_deg_lt_of_cosPoly4 {c d r : ℝ} (hc : c ∈ Set.Icc (-1) 1)
    (hr : r < d * Real.pi / 180) (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi)
    (hcos : cosPoly 4 r < c) : Real.arccos c * 180 / Real.pi < d := by
  have hb := cosPoly_alt_nonneg 4 r hr0; norm_num at hb
  have ha := Real.arccos_lt_arccos (Real.neg_one_le_cos r) (by linarith : Real.cos r < c) hc.2
  rw [Real.arccos_cos hr0 hrpi] at ha; rw [div_lt_iff₀ Real.pi_pos]; linarith [lt_trans ha hr]

/-- Tight degree bracketing of the exact ITU-R M.2135 optimal incident angle:
$48.652^\circ < \theta^* < 48.654^\circ$. -/
theorem ituOptIncidentAngle_deg_mem_Ioo :
    ituOptIncidentAngle * 180 / Real.pi ∈ Set.Ioo 48.652 48.654 := by
  have hpi_gt := Real.pi_gt_d6; have hpi_lt := Real.pi_lt_d6
  have hcos := ituOptIncidentCos_mem_Ioo_tight
  have hcIcc : ituOptIncidentCos ∈ Set.Icc (-1) 1 := ⟨by linarith [hcos.1], by linarith [hcos.2]⟩
  rw [ituOptIncidentAngle_def, optIncidentAngle_def, ← ituOptIncidentCos_def]
  refine ⟨arccos_deg_gt_of_cosPoly5 hcIcc (r := 0.849138) (by linarith) (by norm_num) (by linarith)
    ?_, arccos_deg_lt_of_cosPoly4 hcIcc (r := 0.849172) (by linarith) (by norm_num) (by linarith)
    ?_⟩
  · have h5 : (0.66063 : ℝ) < cosPoly 5 0.849138 := by
      unfold cosPoly; norm_num [Finset.sum_range_succ]
    linarith [hcos.2]
  · have h4 : cosPoly 4 0.849172 < 0.66061 := by
      unfold cosPoly; norm_num [Finset.sum_range_succ]
    linarith [hcos.1]

/-- The exact ITU-R M.2135 optimal incident angle in degrees lies within $0.002^\circ$ of
`paperOptAngleDeg = 48.654`. -/
theorem abs_ituOptIncidentAngle_deg_sub_paperOptAngleDeg_lt :
    |ituOptIncidentAngle * 180 / Real.pi - paperOptAngleDeg| < 0.002 := by
  have h := ituOptIncidentAngle_deg_mem_Ioo; rw [paperOptAngleDeg_def, abs_lt]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Rounding $\cos \theta^*$ to `paperOptCos = 0.6606` first yields
$\arccos(0.6606) \in (48.654^\circ, 48.655^\circ)$, matching the reported $48.654^\circ$. -/
theorem arccos_paperOptCos_deg_mem_Ioo :
    Real.arccos paperOptCos * 180 / Real.pi ∈ Set.Ioo 48.654 48.655 := by
  have hpi_gt := Real.pi_gt_d6; have hpi_lt := Real.pi_lt_d6
  have hcIcc : paperOptCos ∈ Set.Icc (-1) 1 := by rw [paperOptCos_def]; norm_num
  refine ⟨arccos_deg_gt_of_cosPoly5 hcIcc (r := 0.849173) (by linarith) (by norm_num) (by linarith)
    ?_, arccos_deg_lt_of_cosPoly4 hcIcc (r := 0.849189) (by linarith) (by norm_num) (by linarith)
    ?_⟩
  · rw [paperOptCos_def]; unfold cosPoly; norm_num [Finset.sum_range_succ]
  · rw [paperOptCos_def]; unfold cosPoly; norm_num [Finset.sum_range_succ]

private theorem exists_ituOptCosCubic_root_Ioo (a b : ℝ) (hab : a ≤ b)
    (ha : optCosCubic ituW ituG3 a < 0) (hb : 0 < optCosCubic ituW ituG3 b) :
    ∃ u ∈ Set.Ioo a b, optCosCubic ituW ituG3 u = 0 := by
  have hcont : ContinuousOn (optCosCubic ituW ituG3) (Set.Icc a b) := by
    unfold optCosCubic; fun_prop
  obtain ⟨u, huIcc, hu0⟩ := intermediate_value_Icc hab hcont ⟨le_of_lt ha, le_of_lt hb⟩
  exact ⟨u, ⟨lt_of_le_of_ne huIcc.1 (by rintro rfl; linarith),
    lt_of_le_of_ne huIcc.2 (by rintro rfl; linarith)⟩, hu0⟩

/-- Existence and bracketing of the positive invalid root of `optCosCubic ituW ituG3` in
$(1.4116, 1.4118)$ (with $u > 1$), matching `paperInvalidCosPos = 1.4117`. -/
theorem exists_ituOptCosCubic_root_pos_gt_one :
    ∃ u ∈ Set.Ioo 1.4116 1.4118, optCosCubic ituW ituG3 u = 0 ∧ 1 < u := by
  have h1 : (0 : ℝ) ≤ 2 * 15 * (1 - 1.4116 ^ 2) * (1 - 1.4116) := by norm_num
  have h2 : (0 : ℝ) ≤ 2 * 15 * (1 - 1.4118 ^ 2) * (1 - 1.4118) := by norm_num
  obtain ⟨u, huIoo, hu0⟩ := exists_ituOptCosCubic_root_Ioo 1.4116 1.4118 (by norm_num)
    (ituOptCosCubic_neg (by linarith [mul_le_mul_of_nonneg_left (le_of_lt log_ten_lt) h1]))
    (ituOptCosCubic_pos (by linarith [mul_le_mul_of_nonneg_left (le_of_lt log_ten_gt) h2]))
  exact ⟨u, huIoo, hu0, by linarith [huIoo.1]⟩

/-- Existence and bracketing of the negative invalid root of `optCosCubic ituW ituG3` in
$(-1.0724, -1.0722)$ (with $u < -1$), matching `paperInvalidCosNeg = -1.0723`. -/
theorem exists_ituOptCosCubic_root_neg_lt_neg_one :
    ∃ u ∈ Set.Ioo (-1.0724) (-1.0722), optCosCubic ituW ituG3 u = 0 ∧ u < -1 := by
  have h1 : 2 * 15 * (1 - (-1.0724 : ℝ) ^ 2) * (1 - -1.0724) ≤ 0 := by norm_num
  have h2 : 2 * 15 * (1 - (-1.0722 : ℝ) ^ 2) * (1 - -1.0722) ≤ 0 := by norm_num
  obtain ⟨u, huIoo, hu0⟩ := exists_ituOptCosCubic_root_Ioo (-1.0724) (-1.0722) (by norm_num)
    (ituOptCosCubic_neg (by linarith [mul_le_mul_of_nonpos_left (le_of_lt log_ten_gt) h1]))
    (ituOptCosCubic_pos (by linarith [mul_le_mul_of_nonpos_left (le_of_lt log_ten_lt) h2]))
  exact ⟨u, huIoo, hu0, by linarith [huIoo.2]⟩

/-! ### Global Optimality of `optIncidentAngle` on $(0, \pi / 2]$ -/

private theorem anglePathLossDeriv_strictMonoOn {w g3 : ℝ} (hw : 0 < w) (hg3 : 0 ≤ g3) :
    StrictMonoOn (anglePathLossDeriv w g3) (Set.Ioc 0 (Real.pi / 2)) := by
  have hsin : ∀ t ∈ Set.Ioc 0 (Real.pi / 2), Real.sin t ≠ 0 := fun t ht ↦
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [Real.pi_pos, ht.2]))
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc 0 (Real.pi / 2))
    (fun t ht ↦ (hasDerivAt_anglePathLossDeriv w g3 (hsin t ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hasDerivAt_anglePathLossDeriv w g3 (hsin t (interior_subset ht))).hasDerivWithinAt)
    (fun t ht ↦ anglePathLossSecondDeriv_pos hw hg3 (interior_subset ht))

/-- For $w > 0$, $g_3 > 0$, and $\theta \in (0, \mathrm{optIncidentAngle}(w, g_3))$,
`anglePathLossDeriv w g3 theta` is strictly negative. -/
theorem anglePathLossDeriv_neg_of_mem_Ioo {w g3 theta : ℝ}
    (hw : 0 < w) (hg3 : 0 < g3) (htheta : theta ∈ Set.Ioo 0 (optIncidentAngle w g3)) :
    anglePathLossDeriv w g3 theta < 0 := by
  have hopt := optIncidentAngle_mem_Ioo hw hg3
  simpa [anglePathLossDeriv_optIncidentAngle hw hg3] using anglePathLossDeriv_strictMonoOn hw
    (le_of_lt hg3) ⟨htheta.1, by linarith [htheta.2, hopt.2]⟩ ⟨hopt.1, le_of_lt hopt.2⟩ htheta.2

/-- For $w > 0$, $g_3 > 0$, and $\theta \in (\mathrm{optIncidentAngle}(w, g_3), \pi / 2]$,
`anglePathLossDeriv w g3 theta` is strictly positive. -/
theorem anglePathLossDeriv_pos_of_mem_Ioc {w g3 theta : ℝ}
    (hw : 0 < w) (hg3 : 0 < g3) (htheta : theta ∈ Set.Ioc (optIncidentAngle w g3) (Real.pi / 2)) :
    0 < anglePathLossDeriv w g3 theta := by
  have hopt := optIncidentAngle_mem_Ioo hw hg3
  simpa [anglePathLossDeriv_optIncidentAngle hw hg3] using anglePathLossDeriv_strictMonoOn hw
    (le_of_lt hg3) ⟨hopt.1, le_of_lt hopt.2⟩ ⟨by linarith [hopt.1, htheta.1], htheta.2⟩ htheta.1

/-- For $w > 0$, $g_3 > 0$, and $\Delta h \ne 0$, `anglePathLoss` is strictly decreasing on
$(0, \mathrm{optIncidentAngle}(w, g_3)]$. -/
theorem anglePathLoss_strictAntiOn_Ioc {w f_Ghz g1 g2 g3 g4 deltaH d2D : ℝ}
    (hw : 0 < w) (hg3 : 0 < g3) (hAlt : deltaH ≠ 0) :
    StrictAntiOn (anglePathLoss w f_Ghz g1 g2 g3 g4 deltaH d2D)
      (Set.Ioc 0 (optIncidentAngle w g3)) := by
  have hopt := optIncidentAngle_mem_Ioo hw hg3
  have hsin : ∀ t ∈ Set.Ioc 0 (optIncidentAngle w g3), Real.sin t ≠ 0 := fun t ht ↦
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [Real.pi_pos, ht.2, hopt.2]))
  exact strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc 0 (optIncidentAngle w g3)) (fun t ht ↦
    (hasDerivAt_anglePathLoss w f_Ghz g1 g2 g3 g4 deltaH d2D hAlt
      (hsin t ht)).continuousAt.continuousWithinAt) (fun t ht ↦ (hasDerivAt_anglePathLoss w f_Ghz
      g1 g2 g3 g4 deltaH d2D hAlt (hsin t (interior_subset ht))).hasDerivWithinAt)
    (fun t ht ↦ anglePathLossDeriv_neg_of_mem_Ioo hw hg3 (by rwa [interior_Ioc] at ht))

/-- For $w > 0$, $g_3 > 0$, and $\Delta h \ne 0$, `anglePathLoss` is strictly increasing on
$[\mathrm{optIncidentAngle}(w, g_3), \pi / 2]$. -/
theorem anglePathLoss_strictMonoOn_Icc {w f_Ghz g1 g2 g3 g4 deltaH d2D : ℝ}
    (hw : 0 < w) (hg3 : 0 < g3) (hAlt : deltaH ≠ 0) :
    StrictMonoOn (anglePathLoss w f_Ghz g1 g2 g3 g4 deltaH d2D)
      (Set.Icc (optIncidentAngle w g3) (Real.pi / 2)) := by
  have hopt := optIncidentAngle_mem_Ioo hw hg3
  have hsin : ∀ t ∈ Set.Icc (optIncidentAngle w g3) (Real.pi / 2), Real.sin t ≠ 0 := fun t ht ↦
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [hopt.1, ht.1])
      (by linarith [Real.pi_pos, ht.2]))
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (optIncidentAngle w g3) (Real.pi / 2))
    (fun t ht ↦ (hasDerivAt_anglePathLoss w f_Ghz g1 g2 g3 g4 deltaH d2D hAlt
      (hsin t ht)).continuousAt.continuousWithinAt) (fun t ht ↦ (hasDerivAt_anglePathLoss w f_Ghz
      g1 g2 g3 g4 deltaH d2D hAlt (hsin t (interior_subset ht))).hasDerivWithinAt)
    (fun t ht ↦ anglePathLossDeriv_pos_of_mem_Ioc hw hg3
      (by rw [interior_Icc] at ht; exact ⟨ht.1, le_of_lt ht.2⟩))

/-- Global minimization of `anglePathLoss` on $(0, \pi / 2]$ at `optIncidentAngle w g3`. -/
theorem anglePathLoss_optIncidentAngle_le {w f_Ghz g1 g2 g3 g4 deltaH d2D theta : ℝ}
    (hw : 0 < w) (hg3 : 0 < g3) (hAlt : deltaH ≠ 0) (htheta : theta ∈ Set.Ioc 0 (Real.pi / 2)) :
    anglePathLoss w f_Ghz g1 g2 g3 g4 deltaH d2D (optIncidentAngle w g3) ≤
      anglePathLoss w f_Ghz g1 g2 g3 g4 deltaH d2D theta := by
  have hopt := optIncidentAngle_mem_Ioo hw hg3
  rcases le_or_gt theta (optIncidentAngle w g3) with hle | hgt
  · exact (anglePathLoss_strictAntiOn_Ioc hw hg3 hAlt).antitoneOn ⟨htheta.1, hle⟩ ⟨hopt.1,
    le_rfl⟩ hle
  · exact (anglePathLoss_strictMonoOn_Icc hw hg3 hAlt).monotoneOn
      ⟨le_rfl, le_of_lt hopt.2⟩ ⟨le_of_lt hgt, htheta.2⟩ (le_of_lt hgt)

/-- Strict global minimization of `anglePathLoss` on $(0, \pi / 2]$ at `optIncidentAngle w g3`. -/
theorem anglePathLoss_optIncidentAngle_lt_of_ne {w f_Ghz g1 g2 g3 g4 deltaH d2D theta : ℝ}
    (hw : 0 < w) (hg3 : 0 < g3) (hAlt : deltaH ≠ 0) (htheta : theta ∈ Set.Ioc 0 (Real.pi / 2))
    (hne : theta ≠ optIncidentAngle w g3) :
    anglePathLoss w f_Ghz g1 g2 g3 g4 deltaH d2D (optIncidentAngle w g3) <
      anglePathLoss w f_Ghz g1 g2 g3 g4 deltaH d2D theta := by
  have hopt := optIncidentAngle_mem_Ioo hw hg3
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact anglePathLoss_strictAntiOn_Ioc hw hg3 hAlt ⟨htheta.1, le_of_lt hlt⟩ ⟨hopt.1, le_rfl⟩ hlt
  · exact anglePathLoss_strictMonoOn_Icc hw hg3 hAlt
      ⟨le_rfl, le_of_lt hopt.2⟩ ⟨le_of_lt hgt, htheta.2⟩ hgt

/-! ### Optimal Horizontal Placement, Uniqueness, and Back-Wall Refutation -/

/-- `optCornerHorizDist` specialized to `ituOptIncidentAngle`. -/
noncomputable def ituOptCornerHorizDist (z_b y_b : ℝ) : ℝ :=
  optCornerHorizDist z_b y_b ituOptIncidentAngle
/-- `optBuildingHorizDist` specialized to `ituOptIncidentAngle`. -/
noncomputable def ituOptBuildingHorizDist (z_b y_b x_b : ℝ) : ℝ :=
  optBuildingHorizDist z_b y_b x_b ituOptIncidentAngle
/-- `optCornerHorizDist` specialized to `paperOptAngleRad`. -/
noncomputable def paperOptCornerHorizDist (z_b y_b : ℝ) : ℝ :=
  optCornerHorizDist z_b y_b paperOptAngleRad
/-- `optBuildingHorizDist` specialized to `paperOptAngleRad`. -/
noncomputable def paperOptBuildingHorizDist (z_b y_b x_b : ℝ) : ℝ :=
  optBuildingHorizDist z_b y_b x_b paperOptAngleRad
/-- Unfolding lemma for `ituOptCornerHorizDist`. -/
theorem ituOptCornerHorizDist_def (z_b y_b : ℝ) :
    ituOptCornerHorizDist z_b y_b = optCornerHorizDist z_b y_b ituOptIncidentAngle := by rfl
/-- Unfolding lemma for `ituOptBuildingHorizDist`. -/
theorem ituOptBuildingHorizDist_def (z_b y_b x_b : ℝ) : ituOptBuildingHorizDist z_b y_b x_b =
    optBuildingHorizDist z_b y_b x_b ituOptIncidentAngle := by rfl
/-- Unfolding lemma for `paperOptCornerHorizDist`. -/
theorem paperOptCornerHorizDist_def (z_b y_b : ℝ) :
    paperOptCornerHorizDist z_b y_b = optCornerHorizDist z_b y_b paperOptAngleRad := by rfl
/-- Unfolding lemma for `paperOptBuildingHorizDist`. -/
theorem paperOptBuildingHorizDist_def (z_b y_b x_b : ℝ) : paperOptBuildingHorizDist z_b y_b x_b =
    optBuildingHorizDist z_b y_b x_b paperOptAngleRad := by rfl

private theorem incidentAngle_midBuildingUav_zero (x_UAV y_b z_b : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 = 0) : incidentAngle (midBuildingUav x_UAV y_b z_b) p =
      Real.arccos (distHoriz (midBuildingUav x_UAV y_b z_b) p /
        Real.sqrt (distHoriz (midBuildingUav x_UAV y_b z_b) p ^ 2 + (0.5 * z_b) ^ 2)) := by
  rw [incidentAngle_def, cosIncidentAngle_def, dist3D_eq_sqrt_distHoriz_sq_add_alt_sq,
    midBuildingUav_snd_snd, hp, sub_zero]

private theorem userPathLoss_midBuildingUav_zero_eq (w f_Ghz g1 g2 g3 g4 x_UAV y_b z_b d2D : ℝ)
    {p : ℝ × ℝ × ℝ} (hz : 0 < z_b) (hp : p.2.2 = 0) :
    userPathLoss w f_Ghz g1 g2 g3 g4 (midBuildingUav x_UAV y_b z_b) p d2D = anglePathLoss w f_Ghz
      g1 g2 g3 g4 (0.5 * z_b) d2D (incidentAngle (midBuildingUav x_UAV y_b z_b) p) := by
  have halt : (midBuildingUav x_UAV y_b z_b).2.2 ≠ p.2.2 := by
    rw [midBuildingUav_snd_snd, hp]; linarith
  rw [← anglePathLoss_incidentAngle_eq_userPathLoss w f_Ghz g1 g2 g3 g4 halt,
    midBuildingUav_snd_snd, hp, sub_zero, abs_of_pos (by linarith)]

/-- Global optimality of the horizontal UAV placement: placing the UAV at
$x_{\mathrm{UAV}}^* = -\mathrm{optBuildingHorizDist}(z_b, y_b, x_b, \theta^*)$ globally minimizes
`userPathLoss` to `worstCorner00 x_b` over all $x_{\mathrm{UAV}}$. -/
theorem userPathLoss_midBuildingUav_optBuildingHorizDist_le
    {w f_Ghz g1 g2 g3 g4 z_b y_b x_b d2D : ℝ}
    (hw : 0 < w) (hg3 : 0 < g3) (hz : 0 < z_b)
    (hy : (0.5 * y_b) ^ 2 ≤ (0.5 * z_b / Real.tan (optIncidentAngle w g3)) ^ 2) (x_UAV : ℝ) :
    userPathLoss w f_Ghz g1 g2 g3 g4 (midBuildingUav (-optBuildingHorizDist z_b y_b x_b
        (optIncidentAngle w g3)) y_b z_b) (worstCorner00 x_b) d2D ≤
      userPathLoss w f_Ghz g1 g2 g3 g4 (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) d2D := by
  have hc0 : (worstCorner00 x_b).2.2 = 0 := by rw [worstCorner00_def]
  rw [userPathLoss_midBuildingUav_zero_eq _ _ _ _ _ _ _ _ _ _ hz hc0,
    userPathLoss_midBuildingUav_zero_eq _ _ _ _ _ _ _ _ _ _ hz hc0,
    incidentAngle_midBuildingUav_optBuildingHorizDist hz (optIncidentAngle_mem_Ioo hw hg3) hy]
  exact anglePathLoss_optIncidentAngle_le hw hg3 (by linarith)
    (incidentAngle_mem_Ioc_of_alt_ne (by rw [midBuildingUav_snd_snd, hc0]; linarith))

/-- Uniqueness of the optimal $x_{\mathrm{UAV}}$ in front of the back wall ($x_{\mathrm{UAV}} \le
x_b$): any other placement yields strictly larger `userPathLoss` to `worstCorner00 x_b`. -/
theorem userPathLoss_midBuildingUav_optBuildingHorizDist_lt_of_ne
    {w f_Ghz g1 g2 g3 g4 z_b y_b x_b d2D x_UAV : ℝ}
    (hw : 0 < w) (hg3 : 0 < g3) (hz : 0 < z_b)
    (hy : (0.5 * y_b) ^ 2 ≤ (0.5 * z_b / Real.tan (optIncidentAngle w g3)) ^ 2)
    (hx_le : x_UAV ≤ x_b)
    (hne : x_UAV ≠ -optBuildingHorizDist z_b y_b x_b (optIncidentAngle w g3)) :
    userPathLoss w f_Ghz g1 g2 g3 g4 (midBuildingUav (-optBuildingHorizDist z_b y_b x_b
        (optIncidentAngle w g3)) y_b z_b) (worstCorner00 x_b) d2D <
      userPathLoss w f_Ghz g1 g2 g3 g4 (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) d2D := by
  let xOpt := -optBuildingHorizDist z_b y_b x_b (optIncidentAngle w g3)
  have hc0 : (worstCorner00 x_b).2.2 = 0 := by rw [worstCorner00_def]
  have hxOpt_le : xOpt ≤ x_b := by
    linarith [sub_neg_optBuildingHorizDist z_b y_b x_b (optIncidentAngle w g3),
      optCornerHorizDist_nonneg z_b y_b (optIncidentAngle w g3)]
  have hdH_ne : distHoriz (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) ≠
      distHoriz (midBuildingUav xOpt y_b z_b) (worstCorner00 x_b) := by
    intro heq; have hsq := congrArg (· ^ 2) heq
    rw [sq_distHoriz, sq_distHoriz, midBuildingUav_fst, midBuildingUav_fst,
      midBuildingUav_snd_fst, midBuildingUav_snd_fst, worstCorner00_def] at hsq
    exact hne (by nlinarith)
  have hang_ne : incidentAngle (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) ≠
      optIncidentAngle w g3 := by
    rw [← incidentAngle_midBuildingUav_optBuildingHorizDist hz (optIncidentAngle_mem_Ioo hw hg3) hy,
      incidentAngle_midBuildingUav_zero x_UAV y_b z_b hc0,
      incidentAngle_midBuildingUav_zero xOpt y_b z_b hc0]
    rcases lt_or_gt_of_ne hdH_ne with hlt | hgt
    · exact ne_of_gt (arccos_cos_horizDist_strictAnti (by linarith) (distHoriz_nonneg _ _) hlt)
    · exact ne_of_lt (arccos_cos_horizDist_strictAnti (by linarith) (distHoriz_nonneg _ _) hgt)
  rw [userPathLoss_midBuildingUav_zero_eq _ _ _ _ _ _ _ _ _ _ hz hc0,
    userPathLoss_midBuildingUav_zero_eq _ _ _ _ _ _ _ _ _ _ hz hc0,
    incidentAngle_midBuildingUav_optBuildingHorizDist hz (optIncidentAngle_mem_Ioo hw hg3) hy]
  exact anglePathLoss_optIncidentAngle_lt_of_ne hw hg3 (by linarith)
    (incidentAngle_mem_Ioc_of_alt_ne (by rw [midBuildingUav_snd_snd, hc0]; linarith)) hang_ne

/-- Global optimality under the ITU-R M.2135 model constants for `ituUserPathLoss`. -/
theorem ituUserPathLoss_midBuildingUav_ituOptBuildingHorizDist_le
    {z_b y_b : ℝ} (x_b : ℝ) (hz : 0 < z_b)
    (hy : (0.5 * y_b) ^ 2 ≤ (0.5 * z_b / Real.tan ituOptIncidentAngle) ^ 2) (x_UAV : ℝ) :
    ituUserPathLoss (midBuildingUav (-ituOptBuildingHorizDist z_b y_b x_b) y_b z_b)
        (worstCorner00 x_b) ≤
      ituUserPathLoss (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) := by
  rw [ituUserPathLoss_def, ituUserPathLoss_def]; unfold ituOptBuildingHorizDist ituOptIncidentAngle
  exact userPathLoss_midBuildingUav_optBuildingHorizDist_le ituW_pos ituG3_pos hz hy x_UAV

/-- Global optimality for minimum transmit power in dB (`minTransmitPowerDb`) at the ITU-R M.2135
optimal placement. -/
theorem minTransmitPowerDb_midBuildingUav_ituOptBuildingHorizDist_le
    {P_r_th z_b y_b : ℝ} (x_b : ℝ) (hz : 0 < z_b)
    (hy : (0.5 * y_b) ^ 2 ≤ (0.5 * z_b / Real.tan ituOptIncidentAngle) ^ 2) (x_UAV : ℝ) :
    minTransmitPowerDb P_r_th (ituUserPathLoss (midBuildingUav (-ituOptBuildingHorizDist z_b y_b
        x_b) y_b z_b) (worstCorner00 x_b)) ≤ minTransmitPowerDb P_r_th
      (ituUserPathLoss (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b)) := by
  rw [minTransmitPowerDb_def, minTransmitPowerDb_def]
  linarith [ituUserPathLoss_midBuildingUav_ituOptBuildingHorizDist_le x_b hz hy x_UAV]

/-- At the optimal corner-minimizing placement `midBuildingUav (-optBuildingHorizDist ...)` with
$w, g_3, y_b, z_b > 0$, the back-wall midpoint $(x_b, 0.5 y_b, 0)$ incurs strictly higher
`userPathLoss` than `worstCorner00 x_b`. -/
theorem userPathLoss_midBuildingUav_worstCorner00_lt_backMid_at_opt
    {w f_Ghz g1 g2 g3 g4 x_b y_b z_b : ℝ}
    (hw : 0 < w) (hg3 : 0 < g3) (hy_pos : 0 < y_b) (hz : 0 < z_b)
    (hy : (0.5 * y_b) ^ 2 ≤ (0.5 * z_b / Real.tan (optIncidentAngle w g3)) ^ 2) :
    let uav := midBuildingUav (-optBuildingHorizDist z_b y_b x_b (optIncidentAngle w g3)) y_b z_b
    userPathLoss w f_Ghz g1 g2 g3 g4 uav (worstCorner00 x_b) x_b <
      userPathLoss w f_Ghz g1 g2 g3 g4 uav (x_b, 0.5 * y_b, 0) x_b := by
  intro uav
  have hc0 : (worstCorner00 x_b).2.2 = 0 := by rw [worstCorner00_def]
  have hang_c : incidentAngle uav (worstCorner00 x_b) = optIncidentAngle w g3 :=
    incidentAngle_midBuildingUav_optBuildingHorizDist hz (optIncidentAngle_mem_Ioo hw hg3) hy
  have hang_lt : optIncidentAngle w g3 < incidentAngle uav (x_b, 0.5 * y_b, 0) := by
    rw [← hang_c]; exact incidentAngle_midBuildingUav_worstCorner00_lt_backMid hy_pos hz
  rw [userPathLoss_midBuildingUav_zero_eq _ _ _ _ _ _ _ _ _ _ hz hc0,
    userPathLoss_midBuildingUav_zero_eq _ _ _ _ _ _ _ _ _ _ hz rfl, hang_c]
  exact anglePathLoss_optIncidentAngle_lt_of_ne hw hg3 (by linarith)
    (incidentAngle_mem_Ioc_of_alt_ne (by rw [midBuildingUav_snd_snd]; linarith)) (ne_of_gt hang_lt)

/-- Refutation of box-wide path-loss dominance of `worstCorner00 x_b` over
`buildingBox x_b y_b z_b` at the optimal ITU-R M.2135 corner-minimizing UAV placement. -/
theorem disproof_worstCorner_maxPathLoss {x_b y_b z_b : ℝ}
    (hx : 0 ≤ x_b) (hy_pos : 0 < y_b) (hz : 0 < z_b)
    (hy : (0.5 * y_b) ^ 2 ≤ (0.5 * z_b / Real.tan ituOptIncidentAngle) ^ 2) :
    let uav := midBuildingUav (-ituOptBuildingHorizDist z_b y_b x_b) y_b z_b
    ∃ p ∈ buildingBox x_b y_b z_b,
      ituUserPathLoss uav (worstCorner00 x_b) < ituUserPathLoss uav p := by
  refine ⟨(x_b, 0.5 * y_b, 0), backMidBottom_mem_buildingBox hx (le_of_lt hy_pos) (le_of_lt hz), ?_⟩
  rw [ituUserPathLoss_def, ituUserPathLoss_def, indoorDist2D_worstCorner00, indoorDist2D_apply]
  exact userPathLoss_midBuildingUav_worstCorner00_lt_backMid_at_opt ituW_pos ituG3_pos hy_pos hz hy

/-- Positive back-edge dominance regime: when $0.5 z_b / \tan \theta^* \le x_b - x_{\mathrm{UAV}}$,
every point $(x_b, y, 0)$ with $y \in [0, y_b]$ has `userPathLoss` at most `worstCorner00 x_b`. -/
theorem userPathLoss_midBuildingUav_backEdge_le_worstCorner00
    {w f_Ghz g1 g2 g3 g4 x_UAV x_b y_b z_b y d2D : ℝ}
    (hw : 0 < w) (hg3 : 0 < g3) (hz : 0 < z_b) (hy0 : 0 ≤ y) (hyb : y ≤ y_b)
    (hfar : 0.5 * z_b / Real.tan (optIncidentAngle w g3) ≤ x_b - x_UAV) :
    userPathLoss w f_Ghz g1 g2 g3 g4 (midBuildingUav x_UAV y_b z_b) (x_b, y, 0) d2D ≤
      userPathLoss w f_Ghz g1 g2 g3 g4 (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) d2D := by
  let uav := midBuildingUav x_UAV y_b z_b; let thetaStar := optIncidentAngle w g3
  have hc0 : (worstCorner00 x_b).2.2 = 0 := by rw [worstCorner00_def]
  have hopt := optIncidentAngle_mem_Ioo hw hg3
  have htan_pos := Real.tan_pos_of_pos_of_lt_pi_div_two hopt.1 hopt.2
  have hd0_le_y : 0.5 * z_b / Real.tan thetaStar ≤ distHoriz uav (x_b, y, 0) := by
    dsimp only [uav]; rw [distHoriz_def, midBuildingUav_def]; refine le_trans hfar ?_
    rw [← Real.sqrt_sq (le_trans (by positivity : 0 ≤ 0.5 * z_b / Real.tan thetaStar) hfar)]
    apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg (0.5 * y_b - y)]
  have hdy_le_c : distHoriz uav (x_b, y, 0) ≤ distHoriz uav (worstCorner00 x_b) := by
    dsimp only [uav]; rw [distHoriz_def, distHoriz_def, midBuildingUav_def, worstCorner00_def]
    apply Real.sqrt_le_sqrt; nlinarith [mul_nonneg hy0 (sub_nonneg.mpr hyb)]
  have hanti : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → Real.arccos (b / Real.sqrt (b ^ 2 + (0.5 * z_b) ^ 2))
      ≤ Real.arccos (a / Real.sqrt (a ^ 2 + (0.5 * z_b) ^ 2)) := fun {a b} ha hab ↦
    (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
      le_of_lt (arccos_cos_horizDist_strictAnti (by linarith) ha hlt)
  have hang_c_le_y : incidentAngle uav (worstCorner00 x_b) ≤ incidentAngle uav (x_b, y, 0) := by
    rw [incidentAngle_midBuildingUav_zero x_UAV y_b z_b hc0,
      incidentAngle_midBuildingUav_zero x_UAV y_b z_b rfl]
    exact hanti (distHoriz_nonneg _ _) hdy_le_c
  have hang_y_le_opt : incidentAngle uav (x_b, y, 0) ≤ thetaStar := by
    rw [incidentAngle_midBuildingUav_zero x_UAV y_b z_b rfl, ← arccos_div_tan_eq (a := 0.5 * z_b)
      (theta := thetaStar) (by linarith) hopt]; exact hanti (by positivity) hd0_le_y
  rw [userPathLoss_midBuildingUav_zero_eq _ _ _ _ _ _ _ _ _ _ hz rfl,
    userPathLoss_midBuildingUav_zero_eq _ _ _ _ _ _ _ _ _ _ hz hc0]
  exact (anglePathLoss_strictAntiOn_Ioc hw hg3 (by linarith)).antitoneOn
    ⟨(incidentAngle_mem_Ioc_of_alt_ne (by rw [midBuildingUav_snd_snd, hc0]; linarith)).1,
      le_trans hang_c_le_y hang_y_le_opt⟩
    ⟨(incidentAngle_mem_Ioc_of_alt_ne (by rw [midBuildingUav_snd_snd]; linarith)).1,
      hang_y_le_opt⟩ hang_c_le_y

private theorem caseOne_benchmark_horizSq_gt :
    (5000 : ℝ) < (0.5 * 200 / Real.tan ituOptIncidentAngle) ^ 2 := by
  have hcos := ituOptIncidentCos_mem_Ioo
  have hcos_eq : Real.cos ituOptIncidentAngle = ituOptIncidentCos := by
    rw [ituOptIncidentAngle_def, cos_optIncidentAngle ituW_pos ituG3_pos, ituOptIncidentCos_def]
  have hsin_pos : 0 < Real.sin ituOptIncidentAngle := by
    rw [ituOptIncidentAngle_def]; exact sin_optIncidentAngle_pos ituW_pos ituG3_pos
  have hcos_pos : 0 < Real.cos ituOptIncidentAngle := by linarith [hcos.1, hcos_eq]
  have htan_pos : 0 < Real.tan ituOptIncidentAngle := by rw [Real.tan_eq_sin_div_cos]; positivity
  have htan_sq_lt : Real.tan ituOptIncidentAngle ^ 2 < 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow, div_lt_iff₀ (by positivity)]
    nlinarith [hcos.1, hcos_eq, Real.sin_sq_add_cos_sq ituOptIncidentAngle]
  rw [show (0.5 * 200 / Real.tan ituOptIncidentAngle) ^ 2 =
      10000 / Real.tan ituOptIncidentAngle ^ 2 by ring, lt_div_iff₀ (by positivity)]; linarith

/-- Non-vacuity witness for the Pythagorean horizontal-distance condition on the benchmark
building dimensions ($x_b = 20$, $y_b = 50$, $z_b = 200$). -/
theorem caseOne_benchmark_pythag_nonneg :
    (0.5 * caseOneBuildingWidth) ^ 2 ≤ (0.5 * 200 / Real.tan ituOptIncidentAngle) ^ 2 := by
  rw [caseOneBuildingWidth_def]; linarith [caseOne_benchmark_horizSq_gt]

/-- Positivity of the optimal UAV-to-building horizontal distance on the benchmark building
dimensions ($x_b = 20$, $y_b = 50$, $z_b = 200$). -/
theorem caseOne_benchmark_optBuildingHorizDist_pos :
    0 < ituOptBuildingHorizDist 200 caseOneBuildingWidth caseOneBuildingDepth := by
  rw [ituOptBuildingHorizDist_def, optBuildingHorizDist_def, optCornerHorizDist_def,
    caseOneBuildingWidth_def, caseOneBuildingDepth_def, sub_pos]
  exact (Real.lt_sqrt (by norm_num)).mpr (by linarith [caseOne_benchmark_horizSq_gt])

/-- Non-vacuity witness for `ituUserPathLoss_midBuildingUav_ituOptBuildingHorizDist_le` on the
benchmark building dimensions ($x_b = 20$, $y_b = 50$, $z_b = 200$). -/
theorem caseOne_benchmark_ituUserPathLoss_le (x_UAV : ℝ) : ituUserPathLoss (midBuildingUav
    (-ituOptBuildingHorizDist 200 caseOneBuildingWidth caseOneBuildingDepth) caseOneBuildingWidth
    200) (worstCorner00 caseOneBuildingDepth) ≤ ituUserPathLoss (midBuildingUav x_UAV
    caseOneBuildingWidth 200) (worstCorner00 caseOneBuildingDepth) :=
  ituUserPathLoss_midBuildingUav_ituOptBuildingHorizDist_le caseOneBuildingDepth (by norm_num)
    caseOne_benchmark_pythag_nonneg x_UAV

/-- Non-vacuity witness for `disproof_worstCorner_maxPathLoss` on the benchmark building
dimensions ($x_b = 20$, $y_b = 50$, $z_b = 200$). -/
theorem caseOne_benchmark_disproof_worstCorner :
    let uav := midBuildingUav (-ituOptBuildingHorizDist 200 caseOneBuildingWidth
      caseOneBuildingDepth) caseOneBuildingWidth 200;
    ∃ p ∈ buildingBox caseOneBuildingDepth caseOneBuildingWidth 200,
      ituUserPathLoss uav (worstCorner00 caseOneBuildingDepth) < ituUserPathLoss uav p :=
  disproof_worstCorner_maxPathLoss (by rw [caseOneBuildingDepth_def]; norm_num)
    (by rw [caseOneBuildingWidth_def]; norm_num) (by norm_num) caseOne_benchmark_pythag_nonneg

end Papers.arxiv_1705_09770

end
