module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson L. A. de Araujo, Abílio Lemos,
   Alexandre M. Alves, "Conditions to the existence of center in planar systems and center for
   Abel equations", arXiv:1707.02664 (v1), https://arxiv.org/abs/1707.02664. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Papers.arxiv_1707_02664.AbelCenter
public import Papers.arxiv_1707_02664.PlanarSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Analysis.ODE.Gronwall

/-!
# Cherkas Abel-to-Planar Center Bridge and the Odd-Even Planar Center Criterion

This module formalizes under standard Lean axioms the analytic bridge from a Cherkas Abel center
on $[0, 2\pi]$ to a planar center at the origin for homogeneous perturbations of the linear center,
reusable Cherkas shooting, periodic-gluing, and time-reparametrization helpers, and the parity-based
planar center theorem of de Araujo, Lemos, and Alves.

## Main declarations

* `Papers.arxiv_1707_02664.cherkasFIcc`, `Papers.arxiv_1707_02664.cherkasGIcc`:
  continuous restrictions of the Cherkas Abel coefficients to $[0, 2\pi]$.
* `Papers.arxiv_1707_02664.glueTwoPi`, `Papers.arxiv_1707_02664.hasDerivAt_glueTwoPi`,
  `Papers.arxiv_1707_02664.exists_cherkas_lift_on`,
  `Papers.arxiv_1707_02664.exists_isAbelSolIcc_hitting_at`:
  piecewise $2\pi$-gluing of Abel solutions on $[0, 2\pi]$, inverse Cherkas polar lifting and time
  reparametrization, and intermediate-value shooting for initial radii.
* `Papers.arxiv_1707_02664.hasPlanarCenterAtOrigin_of_hasAbelCenterIcc`:
  Cherkas Abel center at $0$ on $[0, 2\pi]$ implies a planar center at $(0, 0)$ with continuous
  polar lifts, unit winding number, and arbitrarily small orbital radius bounds.
* `Papers.arxiv_1707_02664.hasPlanarCenterAtOrigin_of_odd_even`,
  `Papers.arxiv_1707_02664.hasPlanarCenterAtOrigin_of_two_pi_sub`:
  parity-based sufficient conditions ensuring a center at the origin for homogeneous degree-$n$
  perturbations ($n \ge 2$).

## Source correspondence

* Sections 1.1–1.2 (Equations (1.2)–(1.7), lines 189–210) and Section 2.4 (line 732 of
  `arXiv:1707.02664v1`): `cherkasFIcc`, `cherkasGIcc`, `glueTwoPi`, `exists_cherkas_lift_on`,
  `exists_isAbelSolIcc_hitting_at`, `hasPlanarCenterAtOrigin_of_hasAbelCenterIcc`.
* Section 1.2, Theorem 1.1 (Equation (1.8), lines 224–233) and Section 2.4 (Equations (2.9)–(2.10),
  lines 717–734): `hasPlanarCenterAtOrigin_of_odd_even`, `hasPlanarCenterAtOrigin_of_two_pi_sub`.

## Formalization notes

Theorem 1.1 is formalized under the explicit nonlinear degree hypothesis $n \ge 2$ (`hn : 2 ≤ n`),
since $n = 1$ allows linear saddles and the zero vector field. See `README.md`
(`## Formalization Notes`).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_1707_02664

/-! ### 1. Continuous-Map Cherkas Coefficients on `[0, 2π]` -/

/-- Continuous restriction of the cubic Cherkas Abel coefficient `cherkasF n P Q` to $[0, 2\pi]$. -/
noncomputable def cherkasFIcc (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    C(Set.Icc 0 (2 * Real.pi), ℝ) :=
  ⟨fun θ ↦ cherkasF n P Q θ, (contDiff_cherkasF n P Q).continuous.comp continuous_subtype_val⟩

/-- Definitional unfolding of `cherkasFIcc`. -/
theorem cherkasFIcc_def (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    cherkasFIcc n P Q = ⟨fun θ ↦ cherkasF n P Q θ,
      (contDiff_cherkasF n P Q).continuous.comp continuous_subtype_val⟩ := by rfl

/-- Evaluation of `cherkasFIcc n P Q` at a point $\theta \in [0, 2\pi]$. -/
@[simp, grind =]
theorem cherkasFIcc_apply (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ)
    (θ : Set.Icc 0 (2 * Real.pi)) : cherkasFIcc n P Q θ = cherkasF n P Q θ := by rfl

/-- Continuous restriction of the quadratic Cherkas Abel coefficient `cherkasG n P Q` to
$[0, 2\pi]$. -/
noncomputable def cherkasGIcc (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    C(Set.Icc 0 (2 * Real.pi), ℝ) :=
  ⟨fun θ ↦ cherkasG n P Q θ, (contDiff_cherkasG n P Q).continuous.comp continuous_subtype_val⟩

/-- Definitional unfolding of `cherkasGIcc`. -/
theorem cherkasGIcc_def (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    cherkasGIcc n P Q = ⟨fun θ ↦ cherkasG n P Q θ,
      (contDiff_cherkasG n P Q).continuous.comp continuous_subtype_val⟩ := by rfl

/-- Evaluation of `cherkasGIcc n P Q` at a point $\theta \in [0, 2\pi]$. -/
@[simp, grind =]
theorem cherkasGIcc_apply (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ)
    (θ : Set.Icc 0 (2 * Real.pi)) : cherkasGIcc n P Q θ = cherkasG n P Q θ := by rfl

/-! ### 2. Analytic Helpers and the Cherkas Abel-to-Planar Center Bridge -/

/-- Any continuous $2\pi$-periodic real function is globally bounded on $\mathbb{R}$ by a positive
constant. -/
theorem exists_pos_bound_of_continuous_periodic {u : ℝ → ℝ} (hu_cont : Continuous u)
    (hu_per : Function.Periodic u (2 * Real.pi)) : ∃ M : ℝ, 0 < M ∧ ∀ θ : ℝ, |u θ| ≤ M := by
  obtain ⟨θm, -, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr Real.two_pi_pos.le) hu_cont.abs.continuousOn
  refine ⟨max |u θm| 1, by positivity, fun θ ↦ ?_⟩
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋; let φ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have h2pi := Real.two_pi_pos
  have hlo : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have hhi : θ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
  rw [show θ = φ + (k : ℝ) * (2 * Real.pi) by dsimp [φ]; ring, hu_per.int_mul k φ]
  exact (hmax ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩).trans (le_max_left _ _)

/-- Polar representation of any nonzero point $z_0 \in \mathbb{R} \times \mathbb{R}$ with radius
$r_0 > 0$ and angle $\theta_0 \in [0, 2\pi]$. -/
theorem exists_polar_Icc_of_ne_zero {z₀ : ℝ × ℝ} (hz₀ : z₀ ≠ (0, 0)) :
    ∃ r₀ > 0, ∃ θ₀ ∈ Set.Icc 0 (2 * Real.pi),
      r₀ = Real.sqrt (z₀.1 ^ 2 + z₀.2 ^ 2) ∧ (r₀ * Real.cos θ₀, r₀ * Real.sin θ₀) = z₀ := by
  let r₀ : ℝ := Real.sqrt (z₀.1 ^ 2 + z₀.2 ^ 2)
  have hr₀ : 0 < r₀ := Real.sqrt_pos.mpr (by
    rcases ne_or_eq z₀.1 0 with h1 | h1
    · positivity
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero fun h2 ↦ hz₀ (Prod.ext h1 h2)))
  let z : ℂ := ⟨z₀.1, z₀.2⟩
  have hz_ne : z ≠ 0 := fun h ↦ hz₀ (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
  have hnorm : ‖z‖ = r₀ := by rw [Complex.norm_def]; congr 1; simp only [z, Complex.normSq_mk, sq]
  let θ₀ : ℝ := if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
  refine ⟨r₀, hr₀, θ₀, by
    dsimp only [θ₀]; split_ifs with h
    · exact ⟨h, (Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩
    · push Not at h; exact ⟨by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos],
        by linarith [Complex.arg_le_pi z]⟩, rfl, Prod.ext ?_ ?_⟩
  · have hcos : Real.cos θ₀ = z₀.1 / r₀ := by
      dsimp only [θ₀]; split_ifs
      · rw [← hnorm]; exact Complex.cos_arg hz_ne
      · rw [Real.cos_add_two_pi, ← hnorm]; exact Complex.cos_arg hz_ne
    rw [hcos, mul_div_cancel₀ _ hr₀.ne']
  · have hsin : Real.sin θ₀ = z₀.2 / r₀ := by
      dsimp only [θ₀]; split_ifs
      · rw [← hnorm]; exact Complex.sin_arg z
      · rw [Real.sin_add_two_pi, ← hnorm]; exact Complex.sin_arg z
    rw [hsin, mul_div_cancel₀ _ hr₀.ne']

/-- Small-radius polar bound: for $n \ge 2$ and $0 < r_0 < \min(1, 1 / (2 M_B))$, the Cherkas
coordinate $\gamma_{\mathrm{init}} = r_0^{n - 1} / (1 + B(\theta_0) r_0^{n - 1})$ satisfies
$1 / 2 < 1 + B(\theta_0) r_0^{n - 1}$ and $0 < \gamma_{\mathrm{init}} \le 2 r_0$. -/
theorem polar_init_gamma_bound {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ} (hn : 2 ≤ n)
    {M_B θ₀ r₀ : ℝ} (hMB_pos : 0 < M_B) (hMB_bnd : |polarB P Q θ₀| ≤ M_B)
    (hr₀_pos : 0 < r₀) (hr₀_one : r₀ < 1) (hr₀_MB : r₀ < 1 / (2 * M_B)) :
    1 / 2 < 1 + polarB P Q θ₀ * r₀ ^ (n - 1) ∧
      0 < r₀ ^ (n - 1) / (1 + polarB P Q θ₀ * r₀ ^ (n - 1)) ∧
      r₀ ^ (n - 1) / (1 + polarB P Q θ₀ * r₀ ^ (n - 1)) ≤ 2 * r₀ := by
  have hr₀_pow_le : r₀ ^ (n - 1) ≤ r₀ :=
    (pow_le_pow_of_le_one hr₀_pos.le hr₀_one.le (by omega : 1 ≤ n - 1)).trans_eq (pow_one r₀)
  have hr₀_pow_pos : 0 < r₀ ^ (n - 1) := pow_pos hr₀_pos _
  have hMB_r₀ : |polarB P Q θ₀ * r₀ ^ (n - 1)| < 1 / 2 := by
    rw [abs_mul, abs_of_pos hr₀_pow_pos]
    calc |polarB P Q θ₀| * r₀ ^ (n - 1) ≤ M_B * r₀ :=
          mul_le_mul hMB_bnd hr₀_pow_le hr₀_pow_pos.le hMB_pos.le
      _ < M_B * (1 / (2 * M_B)) := mul_lt_mul_of_pos_left hr₀_MB hMB_pos
      _ = 1 / 2 := by field_simp [hMB_pos.ne']
  have hD₀_gt : 1 / 2 < 1 + polarB P Q θ₀ * r₀ ^ (n - 1) := by linarith [abs_lt.mp hMB_r₀]
  refine ⟨hD₀_gt, div_pos hr₀_pow_pos (by linarith), ?_⟩
  calc r₀ ^ (n - 1) / (1 + polarB P Q θ₀ * r₀ ^ (n - 1)) ≤ r₀ / (1 / 2) :=
        div_le_div₀ hr₀_pos.le hr₀_pow_le (by norm_num) hD₀_gt.le
    _ = 2 * r₀ := by ring

/-- Two-sided Grönwall stability estimate between bounded Abel solutions on `[a, b]`. -/
private lemma abs_sub_le_of_isAbelSolIcc {a b R : ℝ} (hab : a ≤ b) (hR : 0 ≤ R)
    {f g x y : C(Set.Icc a b, ℝ)} (hx : IsAbelSolIcc f g x) (hy : IsAbelSolIcc f g y)
    (hxR : ‖x‖ ≤ R) (hyR : ‖y‖ ≤ R) (t₀ t : Set.Icc a b) :
    |x t - y t| ≤ |x t₀ - y t₀| * Real.exp ((‖f‖ * (3 * R ^ 2) + ‖g‖ * (2 * R)) * (b - a)) := by
  rw [isAbelSolIcc_iff_hasDerivWithinAt_iccExtend hab] at hx hy
  let u : ℝ → ℝ := fun s ↦ Set.IccExtend hab x s - Set.IccExtend hab y s
  let d : ℝ → ℝ := fun s ↦
    (Set.IccExtend hab f s * Set.IccExtend hab x s ^ 3 +
        Set.IccExtend hab g s * Set.IccExtend hab x s ^ 2) -
      (Set.IccExtend hab f s * Set.IccExtend hab y s ^ 3 +
        Set.IccExtend hab g s * Set.IccExtend hab y s ^ 2)
  let K : ℝ := ‖f‖ * (3 * R ^ 2) + ‖g‖ * (2 * R)
  have hK : 0 ≤ K := by positivity
  have hderiv : ∀ s ∈ Set.Icc a b, HasDerivWithinAt u (d s) (Set.Icc a b) s := fun s hs ↦ by
    simpa only [u, d, Set.IccExtend_of_mem hab _ hs] using (hx ⟨s, hs⟩).fun_sub (hy ⟨s, hs⟩)
  have hbound : ∀ s ∈ Set.Icc a b, ‖d s‖ ≤ K * ‖u s‖ + 0 := fun s hs ↦ by
    let st : Set.Icc a b := ⟨s, hs⟩
    have hxst : |x st| ≤ R := (x.norm_coe_le_norm st).trans hxR
    have hyst : |y st| ≤ R := (y.norm_coe_le_norm st).trans hyR
    have hfac : d s =
        (f st * (x st ^ 2 + x st * y st + y st ^ 2) + g st * (x st + y st)) * u s := by
      simp only [d, u, st, Set.IccExtend_of_mem hab _ hs]; ring
    rw [add_zero, Real.norm_eq_abs, Real.norm_eq_abs, hfac, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hquad : |x st ^ 2 + x st * y st + y st ^ 2| ≤ 3 * R ^ 2 := calc
      |x st ^ 2 + x st * y st + y st ^ 2| ≤ |x st| ^ 2 + |x st| * |y st| + |y st| ^ 2 := by
            linarith [abs_add_le (x st ^ 2 + x st * y st) (y st ^ 2),
              abs_add_le (x st ^ 2) (x st * y st), abs_pow (x st) 2, abs_mul (x st) (y st),
              abs_pow (y st) 2]
      _ ≤ R ^ 2 + R * R + R ^ 2 := by gcongr
      _ = 3 * R ^ 2 := by ring
    have hlin : |x st + y st| ≤ 2 * R := by linarith [abs_add_le (x st) (y st)]
    calc |f st * (x st ^ 2 + x st * y st + y st ^ 2) + g st * (x st + y st)|
        ≤ |f st| * |x st ^ 2 + x st * y st + y st ^ 2| + |g st| * |x st + y st| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ ‖f‖ * (3 * R ^ 2) + ‖g‖ * (2 * R) := by
          gcongr; exacts [f.norm_coe_le_norm st, g.norm_coe_le_norm st]
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le t₀.2 hderiv le_rfl hbound t.1 t.2
  rw [gronwallBound_ε0] at hgr
  have hdt : |(t : ℝ) - t₀| ≤ b - a := abs_le.mpr ⟨by linarith [t.2.1, t₀.2.2],
    by linarith [t.2.2, t₀.2.1]⟩
  have hexp : Real.exp (K * |(t : ℝ) - t₀|) ≤ Real.exp (K * (b - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdt hK)
  have hu_t : u t = x t - y t := by simp only [u, Set.IccExtend_val]
  have hu_t₀ : u t₀ = x t₀ - y t₀ := by simp only [u, Set.IccExtend_val]
  rw [hu_t, hu_t₀, Real.norm_eq_abs, Real.norm_eq_abs] at hgr
  exact hgr.trans (mul_le_mul_of_nonneg_left hexp (abs_nonneg _))

/-- Piecewise evaluation of a $\mathbb{Z}$-indexed sequence of continuous functions on $[0, 2\pi]$
along consecutive $2\pi$-intervals $[2\pi k, 2\pi (k + 1)]$. -/
noncomputable def glueTwoPi (sol : ℤ → C(Set.Icc 0 (2 * Real.pi), ℝ)) (θ : ℝ) : ℝ :=
  Set.IccExtend Real.two_pi_pos.le (sol ⌊θ / (2 * Real.pi)⌋)
    (θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi))

/-- Definitional unfolding of `glueTwoPi`. -/
theorem glueTwoPi_def (sol : ℤ → C(Set.Icc 0 (2 * Real.pi), ℝ)) (θ : ℝ) :
    glueTwoPi sol θ = Set.IccExtend Real.two_pi_pos.le (sol ⌊θ / (2 * Real.pi)⌋)
      (θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)) := by rfl

/-- On $[2\pi k, 2\pi (k + 1)]$, `glueTwoPi sol` agrees with `sol k` shifted by $2\pi k$ whenever
the endpoint matching condition `sol k (2π) = sol (k + 1) 0` holds. -/
theorem glueTwoPi_eq_on_interval (sol : ℤ → C(Set.Icc 0 (2 * Real.pi), ℝ))
    (k : ℤ) (hmatch : sol k ⟨2 * Real.pi, Set.right_mem_Icc.mpr Real.two_pi_pos.le⟩ =
      sol (k + 1) ⟨0, Set.left_mem_Icc.mpr Real.two_pi_pos.le⟩)
    {s : ℝ} (hs : s ∈ Set.Icc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi))) :
    glueTwoPi sol s = Set.IccExtend Real.two_pi_pos.le (sol k) (s - (k : ℝ) * (2 * Real.pi)) := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
  · have hfl : ⌊((k : ℝ) + 1) * (2 * Real.pi) / (2 * Real.pi)⌋ = k + 1 := by
      rw [show ((k : ℝ) + 1) * (2 * Real.pi) / (2 * Real.pi) = ((k + 1 : ℤ) : ℝ) by
        push_cast; field_simp [h2pi.ne'], Int.floor_intCast]
    dsimp only [glueTwoPi]
    rw [hfl, show ((k : ℝ) + 1) * (2 * Real.pi) - ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) = 0 by
        push_cast; ring,
      show ((k : ℝ) + 1) * (2 * Real.pi) - (k : ℝ) * (2 * Real.pi) = 2 * Real.pi by ring,
      Set.IccExtend_left, Set.IccExtend_right, hmatch]
  · have hfl : ⌊s / (2 * Real.pi)⌋ = k := Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ h2pi).mpr hs.1, by exact_mod_cast (div_lt_iff₀ h2pi).mpr hs_lt⟩
    dsimp only [glueTwoPi]; rw [hfl]

/-- Differentiability of `glueTwoPi sol` at $\theta$ for solutions of the Cherkas Abel equation on
$[0, 2\pi]$ matching at the adjacent endpoints $2\pi k$. -/
theorem hasDerivAt_glueTwoPi {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (sol : ℤ → C(Set.Icc 0 (2 * Real.pi), ℝ)) {θ : ℝ}
    (hk : IsAbelSolIcc (cherkasFIcc n P Q) (cherkasGIcc n P Q) (sol ⌊θ / (2 * Real.pi)⌋))
    (hk1 : IsAbelSolIcc (cherkasFIcc n P Q) (cherkasGIcc n P Q) (sol (⌊θ / (2 * Real.pi)⌋ - 1)))
    (hmatch_k : sol ⌊θ / (2 * Real.pi)⌋ ⟨2 * Real.pi, Set.right_mem_Icc.mpr Real.two_pi_pos.le⟩ =
      sol (⌊θ / (2 * Real.pi)⌋ + 1) ⟨0, Set.left_mem_Icc.mpr Real.two_pi_pos.le⟩)
    (hmatch_k1 : sol (⌊θ / (2 * Real.pi)⌋ - 1)
        ⟨2 * Real.pi, Set.right_mem_Icc.mpr Real.two_pi_pos.le⟩ =
      sol ⌊θ / (2 * Real.pi)⌋ ⟨0, Set.left_mem_Icc.mpr Real.two_pi_pos.le⟩) :
    HasDerivAt (glueTwoPi sol)
      (cherkasF n P Q θ * glueTwoPi sol θ ^ 3 + cherkasG n P Q θ * glueTwoPi sol θ ^ 2) θ := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let φ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hlo : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have hhi : θ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
  have hφ_nonneg : 0 ≤ φ := by dsimp [φ]; linarith
  have hφ_lt : φ < 2 * Real.pi := by dsimp [φ]; linarith
  have hk_deriv := (isAbelSolIcc_iff_hasDerivWithinAt_iccExtend h2pi.le _ _ _).mp hk
  have hF_per : ∀ m : ℤ, cherkasF n P Q (θ - (m : ℝ) * (2 * Real.pi)) = cherkasF n P Q θ :=
    fun m ↦ by simpa [sub_eq_add_neg, neg_mul] using (periodic_cherkasF n P Q).int_mul (-m) θ
  have hG_per : ∀ m : ℤ, cherkasG n P Q (θ - (m : ℝ) * (2 * Real.pi)) = cherkasG n P Q θ :=
    fun m ↦ by simpa [sub_eq_add_neg, neg_mul] using (periodic_cherkasG n P Q).int_mul (-m) θ
  rcases eq_or_lt_of_le hφ_nonneg with hφ0 | hφ_pos
  · have hθ_eq : θ = (k : ℝ) * (2 * Real.pi) := by dsimp [φ] at hφ0; linarith
    have hk1_deriv := (isAbelSolIcc_iff_hasDerivWithinAt_iccExtend h2pi.le _ _ _).mp hk1
    let t0 : Set.Icc 0 (2 * Real.pi) := ⟨0, Set.left_mem_Icc.mpr h2pi.le⟩
    let t2 : Set.Icc 0 (2 * Real.pi) := ⟨2 * Real.pi, Set.right_mem_Icc.mpr h2pi.le⟩
    have hval_k : glueTwoPi sol θ = sol k t0 := by
      rw [glueTwoPi_eq_on_interval sol k hmatch_k ⟨hlo, hhi.le⟩, hθ_eq, sub_self,
        Set.IccExtend_left]
    have hval_k1 : glueTwoPi sol θ = sol (k - 1) t2 := hval_k.trans hmatch_k1.symm
    let dval : ℝ := cherkasF n P Q θ * glueTwoPi sol θ ^ 3 + cherkasG n P Q θ * glueTwoPi sol θ ^ 2
    have hθ_sub_R : θ - (k : ℝ) * (2 * Real.pi) = 0 := by linarith [hθ_eq]
    have hshift_R : HasDerivWithinAt (fun s : ℝ ↦ s - (k : ℝ) * (2 * Real.pi)) 1
        (Set.Icc θ (((k : ℝ) + 1) * (2 * Real.pi))) θ := by
      simpa using ((hasDerivAt_id θ).sub_const ((k : ℝ) * (2 * Real.pi))).hasDerivWithinAt
    have hmaps_R : Set.MapsTo (fun s : ℝ ↦ s - (k : ℝ) * (2 * Real.pi))
        (Set.Icc θ (((k : ℝ) + 1) * (2 * Real.pi))) (Set.Icc 0 (2 * Real.pi)) :=
      fun s hs ↦ ⟨by linarith [hs.1, hlo], by linarith [hs.2]⟩
    have hR_at : HasDerivWithinAt (Set.IccExtend h2pi.le (sol k))
        (cherkasFIcc n P Q t0 * sol k t0 ^ 3 + cherkasGIcc n P Q t0 * sol k t0 ^ 2)
        (Set.Icc 0 (2 * Real.pi)) (θ - (k : ℝ) * (2 * Real.pi)) := by
      rw [hθ_sub_R]; exact hk_deriv t0
    have hR_raw := (hR_at.scomp θ hshift_R hmaps_R).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hhi)
    have hR_val : (1 : ℝ) • (cherkasFIcc n P Q t0 * sol k t0 ^ 3 +
          cherkasGIcc n P Q t0 * sol k t0 ^ 2) = dval := by
      rw [one_smul, cherkasFIcc_apply, cherkasGIcc_apply, ← hval_k]
      have ht0 : (t0 : ℝ) = θ - (k : ℝ) * (2 * Real.pi) := hθ_sub_R.symm
      rw [ht0, hF_per k, hG_per k]
    have hR_raw' : HasDerivWithinAt (Set.IccExtend h2pi.le (sol k) ∘
        fun s ↦ s - (k : ℝ) * (2 * Real.pi)) dval (Set.Ici θ) θ := by
      convert hR_raw using 1; exact hR_val.symm
    have hR_ici : HasDerivWithinAt (glueTwoPi sol) dval (Set.Ici θ) θ :=
      hR_raw'.congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhdsGE hhi) fun s hs ↦
        glueTwoPi_eq_on_interval sol k hmatch_k ⟨hlo.trans hs.1, hs.2⟩)
        (by rw [hval_k, Function.comp_apply, hθ_sub_R, Set.IccExtend_left])
    have hθ_lo_L : (((k - 1 : ℤ) : ℝ) * (2 * Real.pi)) < θ := by push_cast; linarith [hθ_eq, h2pi]
    have hθ_sub_L : θ - ((k - 1 : ℤ) : ℝ) * (2 * Real.pi) = 2 * Real.pi := by
      push_cast; linarith [hθ_eq]
    have hshift_L : HasDerivWithinAt (fun s : ℝ ↦ s - ((k - 1 : ℤ) : ℝ) * (2 * Real.pi)) 1
        (Set.Icc (((k - 1 : ℤ) : ℝ) * (2 * Real.pi)) θ) θ := by
      simpa using ((hasDerivAt_id θ).sub_const (((k - 1 : ℤ) : ℝ) * (2 * Real.pi))).hasDerivWithinAt
    have hmaps_L : Set.MapsTo (fun s : ℝ ↦ s - ((k - 1 : ℤ) : ℝ) * (2 * Real.pi))
        (Set.Icc (((k - 1 : ℤ) : ℝ) * (2 * Real.pi)) θ) (Set.Icc 0 (2 * Real.pi)) :=
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2, hθ_sub_L]⟩
    have hL_at : HasDerivWithinAt (Set.IccExtend h2pi.le (sol (k - 1)))
        (cherkasFIcc n P Q t2 * sol (k - 1) t2 ^ 3 + cherkasGIcc n P Q t2 * sol (k - 1) t2 ^ 2)
        (Set.Icc 0 (2 * Real.pi)) (θ - ((k - 1 : ℤ) : ℝ) * (2 * Real.pi)) := by
      rw [hθ_sub_L]; exact hk1_deriv t2
    have hL_raw := (hL_at.scomp θ hshift_L hmaps_L).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hθ_lo_L)
    have hL_val : (1 : ℝ) • (cherkasFIcc n P Q t2 * sol (k - 1) t2 ^ 3 +
          cherkasGIcc n P Q t2 * sol (k - 1) t2 ^ 2) = dval := by
      rw [one_smul, cherkasFIcc_apply, cherkasGIcc_apply, ← hval_k1]
      have ht2 : (t2 : ℝ) = θ - ((k - 1 : ℤ) : ℝ) * (2 * Real.pi) := hθ_sub_L.symm
      rw [ht2, hF_per (k - 1), hG_per (k - 1)]
    have hL_raw' : HasDerivWithinAt (Set.IccExtend h2pi.le (sol (k - 1)) ∘
        fun s ↦ s - ((k - 1 : ℤ) : ℝ) * (2 * Real.pi)) dval (Set.Iic θ) θ := by
      convert hL_raw using 1; exact hL_val.symm
    have hL_iic : HasDerivWithinAt (glueTwoPi sol) dval (Set.Iic θ) θ := by
      refine hL_raw'.congr_of_eventuallyEq ?_
        (by rw [hval_k1, Function.comp_apply, hθ_sub_L, Set.IccExtend_right])
      filter_upwards [Icc_mem_nhdsLE hθ_lo_L] with s hs
      have hmatch_s : sol (k - 1) ⟨2 * Real.pi, Set.right_mem_Icc.mpr h2pi.le⟩ =
          sol ((k - 1) + 1) ⟨0, Set.left_mem_Icc.mpr h2pi.le⟩ := by
        rw [sub_add_cancel]; exact hmatch_k1
      exact glueTwoPi_eq_on_interval sol (k - 1) hmatch_s
        ⟨hs.1, by push_cast; linarith [hs.2, hθ_eq]⟩
    have hunion := hL_iic.union hR_ici
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · have hθ_lo : (k : ℝ) * (2 * Real.pi) < θ := by dsimp [φ] at hφ_pos; linarith
    have hnhds : Set.Ioo ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi)) ∈ 𝓝 θ :=
      Ioo_mem_nhds hθ_lo hhi
    let tφ : Set.Icc 0 (2 * Real.pi) := ⟨φ, hφ_nonneg, hφ_lt.le⟩
    have hval : glueTwoPi sol θ = sol k tφ := by
      rw [glueTwoPi_eq_on_interval sol k hmatch_k ⟨hlo, hhi.le⟩]
      exact Set.IccExtend_of_mem h2pi.le (sol k) tφ.2
    have hcomp := ((hk_deriv tφ).hasDerivAt (Icc_mem_nhds hφ_pos hφ_lt)).comp θ
      ((hasDerivAt_id θ).sub_const _)
    rw [mul_one, show cherkasFIcc n P Q tφ * sol k tφ ^ 3 + cherkasGIcc n P Q tφ * sol k tφ ^ 2 =
        cherkasF n P Q θ * glueTwoPi sol θ ^ 3 + cherkasG n P Q θ * glueTwoPi sol θ ^ 2 by
      rw [cherkasFIcc_apply, cherkasGIcc_apply, hF_per k, hG_per k, hval]] at hcomp
    exact hcomp.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds fun s hs ↦
      glueTwoPi_eq_on_interval sol k hmatch_k ⟨hs.1.le, hs.2.le⟩)

/-- Unified Cherkas-to-polar lift and time reparametrization on a domain `P_dom : ℝ → Prop`:
constructs the continuous strictly increasing time-angle diffeomorphism $\Theta$ and shows that
$(r(\Theta(t)) \cos\Theta(t),\, r(\Theta(t)) \sin\Theta(t))$ solves the planar differential system
wherever `P_dom t` holds. -/
theorem exists_cherkas_lift_on {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ} (hn : 2 ≤ n)
    (hP : P.IsHomogeneous n) (hQ : Q.IsHomogeneous n)
    {γ w : ℝ → ℝ} {M_B B_γ : ℝ} (θ₀ : ℝ) (P_dom : ℝ → Prop)
    (hMB_pos : 0 < M_B) (hMB_bnd : ∀ θ : ℝ, |polarB P Q θ| ≤ M_B) (hMB_prod : M_B * B_γ < 1 / 2)
    (hγ_mem : ∀ θ : ℝ, P_dom θ → 0 < γ θ ∧ γ θ ≤ B_γ)
    (hγ_deriv : ∀ θ : ℝ, P_dom θ →
      HasDerivAt γ (cherkasF n P Q θ * γ θ ^ 3 + cherkasG n P Q θ * γ θ ^ 2) θ)
    (hw_cont : Continuous w) (hw_half : ∀ φ : ℝ, 1 / 2 < w φ)
    (hw_eq : ∀ φ : ℝ, P_dom φ → w φ = 1 - polarB P Q φ * γ φ)
    (hΘ_closed : ∀ Θ : ℝ → ℝ, StrictMono Θ → Θ 0 = θ₀ → ∀ t : ℝ, P_dom t → P_dom (Θ t)) :
    ∃ Θ : ℝ → ℝ, Continuous Θ ∧ StrictMono Θ ∧ Θ 0 = θ₀ ∧
      (∀ θ : ℝ, Θ (∫ φ in θ₀..θ, w φ) = θ) ∧ (∀ t : ℝ, (∫ φ in θ₀..(Θ t), w φ) = t) ∧
      (∀ θ : ℝ, P_dom θ →
        (γ θ, θ) ∈ cherkasImage P Q ∧
          ((cherkasInv n P Q (γ θ, θ)).1, θ) ∈ polarRegion n P Q ∧
          0 < (cherkasInv n P Q (γ θ, θ)).1) ∧
      (∀ t : ℝ, P_dom t →
        HasDerivAt
          (fun s ↦ ((cherkasInv n P Q (γ (Θ s), Θ s)).1 * Real.cos (Θ s),
            (cherkasInv n P Q (γ (Θ s), Θ s)).1 * Real.sin (Θ s)))
          (planarSystemField P Q
            ((cherkasInv n P Q (γ (Θ t), Θ t)).1 * Real.cos (Θ t),
              (cherkasInv n P Q (γ (Θ t), Θ t)).1 * Real.sin (Θ t))) t) := by
  let r : ℝ → ℝ := fun θ ↦ (cherkasInv n P Q (γ θ, θ)).1
  have hγ_img : ∀ θ : ℝ, P_dom θ → (γ θ, θ) ∈ cherkasImage P Q := fun θ hθ ↦ by
    obtain ⟨hpos, hle⟩ := hγ_mem θ hθ
    rw [mem_cherkasImage_iff]; refine ⟨hpos, ?_⟩
    have hB_bnd : |polarB P Q θ * γ θ| < 1 / 2 := by
      rw [abs_mul, abs_of_pos hpos]
      exact (mul_le_mul (hMB_bnd θ) hle hpos.le hMB_pos.le).trans_lt hMB_prod
    linarith [abs_lt.mp hB_bnd]
  have hr_mem : ∀ θ : ℝ, P_dom θ → (r θ, θ) ∈ polarRegion n P Q := fun θ hθ ↦ by
    simpa [r, cherkasInv_snd] using cherkasInv_mem_polarRegion hn (hγ_img θ hθ)
  have hr_deriv : ∀ θ : ℝ, P_dom θ →
      HasDerivAt r (polarA P Q θ * r θ ^ n / (1 + polarB P Q θ * r θ ^ (n - 1))) θ :=
    fun θ hθ ↦ hasDerivAt_polar_of_cherkas hn (hγ_img θ hθ) (hγ_deriv θ hθ)
  have hw_inv : ∀ φ : ℝ, P_dom φ → (w φ)⁻¹ = 1 + polarB P Q φ * r φ ^ (n - 1) := fun φ hφ ↦ by
    have hmap := congrArg Prod.fst (cherkasMap_cherkasInv hn (hγ_img φ hφ))
    have hD_pos : 0 < 1 + polarB P Q φ * r φ ^ (n - 1) := (mem_polarRegion_iff.mp (hr_mem φ hφ)).2
    have hγ_eq : γ φ = r φ ^ (n - 1) / (1 + polarB P Q φ * r φ ^ (n - 1)) := by
      simpa [r, cherkasMap_fst, cherkasInv_snd] using hmap.symm
    have hD_ne : 1 + polarB P Q φ * r φ ^ (n - 1) ≠ 0 := hD_pos.ne'
    rw [hw_eq φ hφ, hγ_eq, show 1 - polarB P Q φ * (r φ ^ (n - 1) /
        (1 + polarB P Q φ * r φ ^ (n - 1))) =
      (1 + polarB P Q φ * r φ ^ (n - 1))⁻¹ by field_simp [hD_ne]; ring, inv_inv]
  let τ : ℝ → ℝ := fun θ ↦ ∫ φ in θ₀..θ, w φ
  have hτ_deriv : ∀ θ : ℝ, HasDerivAt τ (w θ) θ :=
    fun θ ↦ (hw_cont.integral_hasStrictDerivAt θ₀ θ).hasDerivAt
  have hτ_mono : StrictMono τ :=
    strictMono_of_deriv_pos fun θ ↦ by rw [(hτ_deriv θ).deriv]; linarith [hw_half θ]
  have hτ_surj : Function.Surjective τ := fun t ↦ by
    let a : ℝ := θ₀ + 2 * (min t 0 - 1); let b : ℝ := θ₀ + 2 * (max t 0 + 1)
    have ha_le : a ≤ θ₀ := by dsimp [a]; linarith [min_le_right t 0]
    have hb_ge : θ₀ ≤ b := by dsimp [b]; linarith [le_max_right t 0]
    have hτa : τ a ≤ (a - θ₀) / 2 := by
      dsimp only [τ]; rw [intervalIntegral.integral_symm a θ₀]
      have hm := intervalIntegral.integral_mono_on ha_le
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume a θ₀)
        (hw_cont.intervalIntegrable a θ₀) fun φ _ ↦ (hw_half φ).le
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm; linarith
    have hτb : (b - θ₀) / 2 ≤ τ b := by
      dsimp only [τ]
      have hm := intervalIntegral.integral_mono_on hb_ge
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume θ₀ b)
        (hw_cont.intervalIntegrable θ₀ b) fun φ _ ↦ (hw_half φ).le
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm; linarith
    obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc (ha_le.trans hb_ge)
      (continuous_iff_continuousAt.mpr fun θ ↦ (hτ_deriv θ).continuousAt).continuousOn
      ⟨hτa.trans (by dsimp [a]; linarith [min_le_left t 0]),
        (by dsimp [b]; linarith [le_max_left t 0] : t ≤ (b - θ₀) / 2).trans hτb⟩
    exact ⟨θ, hθ⟩
  let e : ℝ ≃o ℝ :=
    { toEquiv := Equiv.ofBijective τ ⟨hτ_mono.injective, hτ_surj⟩
      map_rel_iff' := hτ_mono.le_iff_le }
  let Θ : ℝ → ℝ := e.symm
  have hΘ_cont : Continuous Θ := OrderIso.continuous e.symm
  have hΘ_0 : Θ 0 = θ₀ := by
    have h0 : τ θ₀ = 0 := intervalIntegral.integral_same
    have h1 : Θ (τ θ₀) = θ₀ := e.symm_apply_apply θ₀
    simpa [h0] using h1
  refine ⟨Θ, hΘ_cont, e.symm.strictMono, hΘ_0, e.symm_apply_apply, e.apply_symm_apply,
    fun θ hθ ↦ ⟨hγ_img θ hθ, hr_mem θ hθ, (mem_polarRegion_iff.mp (hr_mem θ hθ)).1⟩, fun t ht ↦ ?_⟩
  have hPθ : P_dom (Θ t) := hΘ_closed Θ e.symm.strictMono hΘ_0 t ht
  have hΘ_d : HasDerivAt Θ (1 + polarB P Q (Θ t) * r (Θ t) ^ (n - 1)) t := by
    have hd := (hτ_deriv (Θ t)).of_local_left_inverse hΘ_cont.continuousAt
      (by linarith [hw_half (Θ t)]) (Filter.Eventually.of_forall e.apply_symm_apply)
    rwa [hw_inv (Θ t) hPθ] at hd
  have hD_ne : 1 + polarB P Q (Θ t) * r (Θ t) ^ (n - 1) ≠ 0 :=
    (mem_polarRegion_iff.mp (hr_mem (Θ t) hPθ)).2.ne'
  have hr_comp : HasDerivAt (fun s ↦ r (Θ s)) (polarA P Q (Θ t) * r (Θ t) ^ n) t := by
    have hmul := (hr_deriv (Θ t) hPθ).comp t hΘ_d
    rwa [show (polarA P Q (Θ t) * r (Θ t) ^ n / (1 + polarB P Q (Θ t) * r (Θ t) ^ (n - 1))) *
        (1 + polarB P Q (Θ t) * r (Θ t) ^ (n - 1)) =
        polarA P Q (Θ t) * r (Θ t) ^ n by field_simp [hD_ne]] at hmul
  exact hasDerivAt_polar_to_planar (by omega : 0 < n) hP hQ hr_comp hΘ_d

/-- Intermediate-value shooting for the Cherkas Abel equation on $[0, 2\pi]$: if every initial
value $|\rho| < \delta_{\mathrm{abel}}$ admits an Abel solution on $[0, 2\pi]$, then for any
$\theta_0 \in [0, 2\pi]$ and $\gamma_{\mathrm{init}} \in (0, \frac{2}{3} \rho_{\mathrm{top}})$
there exist $\rho \in (0, \rho_{\mathrm{top}}]$ and an Abel solution $\gamma_0$ on $[0, 2\pi]$
satisfying $\gamma_0(0) = \rho$, $\gamma_0(\theta_0) = \gamma_{\mathrm{init}}$, and
$0 < \gamma_0(\theta) \le 2 \rho_{\mathrm{top}}$ everywhere on $[0, 2\pi]$. -/
theorem exists_isAbelSolIcc_hitting_at {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    {δ_abel ρ_top : ℝ} (hρ_top_pos : 0 < ρ_top) (hρ_top_abel : ρ_top < δ_abel)
    (h2ρ_top_lt : 2 * ρ_top < 1)
    (h4ρ_top_C : 4 * (2 * Real.pi - 0) *
      (‖cherkasFIcc n P Q‖ + ‖cherkasGIcc n P Q‖) * ρ_top < 1)
    (hsol : ∀ ρ : ℝ, |ρ| < δ_abel →
      ∃ x : C(Set.Icc 0 (2 * Real.pi), ℝ),
        IsAbelSolIcc (cherkasFIcc n P Q) (cherkasGIcc n P Q) x ∧
          x ⟨0, Set.left_mem_Icc.mpr Real.two_pi_pos.le⟩ = ρ)
    {θ₀ : ℝ} (hθ₀_mem : θ₀ ∈ Set.Icc 0 (2 * Real.pi))
    {γ_init : ℝ} (hγ_lt : γ_init < (2 / 3) * ρ_top) (hγ_pos : 0 < γ_init) :
    ∃ ρ ∈ Set.Ioc 0 ρ_top, ∃ γ₀ : C(Set.Icc 0 (2 * Real.pi), ℝ),
      IsAbelSolIcc (cherkasFIcc n P Q) (cherkasGIcc n P Q) γ₀ ∧
        γ₀ ⟨0, Set.left_mem_Icc.mpr Real.two_pi_pos.le⟩ = ρ ∧
        γ₀ ⟨θ₀, hθ₀_mem⟩ = γ_init ∧
        ∀ θ : Set.Icc 0 (2 * Real.pi), 0 < γ₀ θ ∧ γ₀ θ ≤ 2 * ρ_top := by
  let f := cherkasFIcc n P Q
  let g := cherkasGIcc n P Q
  classical
  let sol : ℝ → C(Set.Icc 0 (2 * Real.pi), ℝ) := fun ρ ↦
    if h : |ρ| < δ_abel then (hsol ρ h).choose else 0
  have hsol_spec : ∀ ρ ∈ Set.Icc 0 ρ_top, IsAbelSolIcc f g (sol ρ) ∧
      sol ρ ⟨0, Set.left_mem_Icc.mpr Real.two_pi_pos.le⟩ = ρ ∧ ‖sol ρ‖ ≤ 2 * ρ := by
    intro ρ hρ
    have hρ_abs : |ρ| = ρ := abs_of_nonneg hρ.1
    have hρ_lt : |ρ| < δ_abel := by rw [hρ_abs]; exact hρ.2.trans_lt hρ_top_abel
    have hch := (hsol ρ hρ_lt).choose_spec
    have hsol_eq : sol ρ = (hsol ρ hρ_lt).choose := by dsimp [sol]; split_ifs; rfl
    rw [hsol_eq]
    have hC_nn : 0 ≤ 4 * (2 * Real.pi - 0) * (‖f‖ + ‖g‖) := by
      have := Real.two_pi_pos; have := norm_nonneg f; have := norm_nonneg g; positivity
    have hnorm := norm_le_two_abs_of_isAbelSolIcc Real.two_pi_pos.le
      hch.1 hch.2 (by linarith [hρ.2])
      (by rw [hρ_abs]; exact (mul_le_mul_of_nonneg_left hρ.2 hC_nn).trans_lt h4ρ_top_C)
    exact ⟨hch.1, hch.2, by rwa [hρ_abs] at hnorm⟩
  let tθ₀ : Set.Icc 0 (2 * Real.pi) := ⟨θ₀, hθ₀_mem⟩
  let Φ : ℝ → ℝ := fun ρ ↦ sol ρ tθ₀
  let K : ℝ := ‖f‖ * (3 * 1 ^ 2) + ‖g‖ * (2 * 1)
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 ρ_top) := by
    rw [Metric.continuousOn_iff]; intro ρ₁ hρ₁ ε hε
    let L : ℝ := Real.exp (K * (2 * Real.pi)); have hL : 0 < L := Real.exp_pos _
    refine ⟨ε / L, div_pos hε hL, fun ρ₂ hρ₂ hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    obtain ⟨hsol₁, hinit₁, hnorm₁⟩ := hsol_spec ρ₁ hρ₁
    obtain ⟨hsol₂, hinit₂, hnorm₂⟩ := hsol_spec ρ₂ hρ₂
    have hgr := abs_sub_le_of_isAbelSolIcc Real.two_pi_pos.le zero_le_one hsol₂ hsol₁
      (hnorm₂.trans (by linarith [hρ₂.2])) (hnorm₁.trans (by linarith [hρ₁.2]))
      ⟨0, Set.left_mem_Icc.mpr Real.two_pi_pos.le⟩ tθ₀
    have hlip : |Φ ρ₂ - Φ ρ₁| ≤ |ρ₂ - ρ₁| * L := by
      simpa only [Φ, hinit₂, hinit₁, sub_zero] using hgr
    exact hlip.trans_lt (by simpa [div_mul_cancel₀ ε hL.ne'] using mul_lt_mul_of_pos_right hdist hL)
  have hΦ0 : Φ 0 = 0 := by
    obtain ⟨hsol0, hinit0, -⟩ := hsol_spec 0 ⟨le_rfl, hρ_top_pos.le⟩
    simp [Φ, eq_of_isAbelSolIcc_of_eq_at Real.two_pi_pos.le hsol0 (isAbelSolIcc_zero f g) hinit0]
  have hΦ_top : (2 / 3) * ρ_top < Φ ρ_top := by
    obtain ⟨hsolT, hinitT, hnormT⟩ := hsol_spec ρ_top ⟨hρ_top_pos.le, le_rfl⟩
    obtain ⟨hD_pos, hsolT_eq⟩ := ((isAbelSolIcc_and_init_iff_integral_eq Real.two_pi_pos.le f g
      (sol ρ_top) ρ_top).mp ⟨hsolT, hinitT⟩) tθ₀
    have hbnd : ∀ s ∈ Set.uIoc 0 θ₀, ‖Set.IccExtend Real.two_pi_pos.le f s *
        Set.IccExtend Real.two_pi_pos.le (sol ρ_top) s +
          Set.IccExtend Real.two_pi_pos.le g s‖ ≤ ‖f‖ + ‖g‖ := fun s _ ↦ by
      let p := Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le s
      calc ‖f p * sol ρ_top p + g p‖ ≤ ‖f p‖ * ‖sol ρ_top p‖ + ‖g p‖ :=
            (norm_add_le _ _).trans_eq (by rw [norm_mul])
        _ ≤ ‖f‖ * 1 + ‖g‖ := by
            gcongr; exacts [f.norm_coe_le_norm p,
              ((sol ρ_top).norm_coe_le_norm p).trans (hnormT.trans h2ρ_top_lt.le),
              g.norm_coe_le_norm p]
        _ = ‖f‖ + ‖g‖ := by ring
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    have hD_lt : abelIntegralDenom Real.two_pi_pos.le f g ρ_top (sol ρ_top) tθ₀ < 3 / 2 := by
      rw [abelIntegralDenom_def]
      have hprod : |ρ_top * ∫ s in (0 : ℝ)..θ₀, (Set.IccExtend Real.two_pi_pos.le f s *
          Set.IccExtend Real.two_pi_pos.le (sol ρ_top) s +
            Set.IccExtend Real.two_pi_pos.le g s)| < 1 / 2 := by
        rw [abs_mul, abs_of_pos hρ_top_pos, ← Real.norm_eq_abs (∫ _ in _.._, _)]
        calc ρ_top * ‖∫ s in (0 : ℝ)..θ₀, (Set.IccExtend Real.two_pi_pos.le f s *
                Set.IccExtend Real.two_pi_pos.le (sol ρ_top) s +
                Set.IccExtend Real.two_pi_pos.le g s)‖
            ≤ ρ_top * ((‖f‖ + ‖g‖) * |θ₀ - 0|) := by gcongr
          _ ≤ ρ_top * ((‖f‖ + ‖g‖) * (2 * Real.pi)) := by
                gcongr; rw [sub_zero, abs_of_nonneg hθ₀_mem.1]; exact hθ₀_mem.2
          _ = (4 * (2 * Real.pi - 0) * (‖f‖ + ‖g‖) * ρ_top) / 4 := by ring
          _ < 1 / 2 := by linarith
      linarith [neg_lt_of_abs_lt hprod]
    calc (2 / 3) * ρ_top = ρ_top / (3 / 2) := by ring
      _ < ρ_top / abelIntegralDenom Real.two_pi_pos.le f g ρ_top (sol ρ_top) tθ₀ :=
          div_lt_div_of_pos_left hρ_top_pos hD_pos hD_lt
      _ = Φ ρ_top := hsolT_eq.symm
  obtain ⟨ρ, hρ_mem, hΦ_eq⟩ := intermediate_value_Icc hρ_top_pos.le hΦ_cont
    ⟨by linarith, hγ_lt.le.trans hΦ_top.le⟩
  obtain ⟨hγ₀_sol, hγ₀_init, hγ₀_norm⟩ := hsol_spec ρ hρ_mem
  let γ₀ := sol ρ
  have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_mem.1 fun h0 ↦ by
    have : Φ ρ = 0 := by rw [← h0, hΦ0]
    linarith [hΦ_eq]
  refine ⟨ρ, ⟨hρ_pos, hρ_mem.2⟩, γ₀, hγ₀_sol, hγ₀_init, hΦ_eq, fun θ ↦ ?_⟩
  have hIntEq := (isAbelSolIcc_and_init_iff_integral_eq Real.two_pi_pos.le f g γ₀ ρ).mp
    ⟨hγ₀_sol, hγ₀_init⟩
  obtain ⟨hD_pos, hγ_eq⟩ := hIntEq θ
  have hle := (γ₀.norm_coe_le_norm θ).trans hγ₀_norm; rw [Real.norm_eq_abs] at hle
  exact ⟨by rw [hγ_eq]; exact div_pos hρ_pos hD_pos,
    (le_abs_self (γ₀ θ)).trans (hle.trans (by linarith [hρ_mem.2]))⟩

/-- **Cherkas Bridge**: if the Cherkas Abel equation associated with homogeneous degree-$n$
polynomials $P, Q$ ($n \ge 2$) has a center at $0$ on $[0, 2\pi]$, then the planar polynomial
system $\dot{x} = -y + P(x, y)$, $\dot{y} = x + Q(x, y)$ has a center at the origin. -/
theorem hasPlanarCenterAtOrigin_of_hasAbelCenterIcc {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hn : 2 ≤ n) (hP : P.IsHomogeneous n) (hQ : Q.IsHomogeneous n)
    (hcenter : HasAbelCenterIcc (cherkasFIcc n P Q) (cherkasGIcc n P Q)) :
    HasPlanarCenterAtOrigin P Q := by
  rw [hasPlanarCenterAtOrigin_iff]
  refine ⟨planarSystemField_zero_of_isHomogeneous (by omega) hP hQ, fun ε hε ↦ ?_⟩
  obtain ⟨_, δ_abel, hδ_abel, habel⟩ := (hasAbelCenterIcc_iff _ _).mp hcenter
  obtain ⟨M_B, hMB_pos, hMB_bnd⟩ :=
    exists_pos_bound_of_continuous_periodic (contDiff_polarB P Q).continuous (periodic_polarB P Q)
  let ε₁ : ℝ := min (ε / 2) 1
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₁_lt_ε : ε₁ < ε := (min_le_left _ _).trans_lt (by linarith)
  let f := cherkasFIcc n P Q; let g := cherkasGIcc n P Q
  let C_bnd : ℝ := 4 * (2 * Real.pi) * (‖f‖ + ‖g‖ + 1)
  have hC_bnd : 0 < C_bnd := by positivity
  let ρ_top : ℝ :=
    min (δ_abel / 2) (min (1 / 4) (min (1 / (2 * C_bnd)) (min (1 / (8 * M_B)) (ε₁ ^ (n - 1) / 8))))
  have hρ_top_pos : 0 < ρ_top := by positivity
  have hρ_top_abel : ρ_top < δ_abel := (min_le_left _ _).trans_lt (by linarith)
  have hρ_top_quarter : ρ_top ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have h4ρ_top_C : 4 * (2 * Real.pi - 0) * (‖f‖ + ‖g‖) * ρ_top < 1 := by
    have hle : ρ_top ≤ 1 / (2 * C_bnd) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hm : C_bnd * ρ_top ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hle hC_bnd.le).trans_eq (by field_simp [hC_bnd.ne'])
    dsimp [C_bnd] at hm; have := Real.two_pi_pos; have := norm_nonneg f; have := norm_nonneg g
    nlinarith
  have hMB_prod : M_B * (2 * ρ_top) < 1 / 2 := by
    have hle : ρ_top ≤ 1 / (8 * M_B) :=
      (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hm : M_B * ρ_top ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_left hle hMB_pos.le).trans_eq (by field_simp [hMB_pos.ne'])
    linarith
  have h4ρ_top_ε₁ : 4 * ρ_top < ε₁ ^ (n - 1) := by
    have hle : ρ_top ≤ ε₁ ^ (n - 1) / 8 :=
      (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hpow : 0 < ε₁ ^ (n - 1) := pow_pos hε₁_pos _
    linarith
  let δ_planar : ℝ := min 1 (min (1 / (2 * M_B)) (ρ_top / 3))
  have hδ_planar : 0 < δ_planar := by positivity
  refine ⟨δ_planar, hδ_planar, fun z₀ hz₀ hz₀_norm ↦ ?_⟩
  obtain ⟨r₀, hr₀_pos, θ₀, hθ₀_mem, hr₀_def, hz₀_polar⟩ := exists_polar_Icc_of_ne_zero hz₀
  have hr₀_lt_δ : r₀ < δ_planar := by rw [hr₀_def]; exact (Real.sqrt_lt' hδ_planar).mpr hz₀_norm
  obtain ⟨_, hγ_init_pos, hγ_init_le⟩ :=
    polar_init_gamma_bound hn hMB_pos (hMB_bnd θ₀) hr₀_pos
      (hr₀_lt_δ.trans_le (min_le_left _ _))
      (hr₀_lt_δ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hr₀_lt_ρ : r₀ < ρ_top / 3 := hr₀_lt_δ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let γ_init : ℝ := r₀ ^ (n - 1) / (1 + polarB P Q θ₀ * r₀ ^ (n - 1))
  obtain ⟨ρ, hρ_mem, γ₀, hγ₀_sol, hγ₀_init, hγ₀_θ₀, hγ₀_bounds⟩ :=
    exists_isAbelSolIcc_hitting_at hρ_top_pos hρ_top_abel (by linarith) h4ρ_top_C
      (fun ρ hρ ↦ let ⟨x, hx_cl, hx_init⟩ := (habel ρ hρ).1
        ⟨x, ((isClosedAbelSolIcc_iff _ _ _).mp hx_cl).2.1, hx_init⟩)
      hθ₀_mem (by linarith : γ_init < (2 / 3) * ρ_top) hγ_init_pos
  have hρ_lt : |ρ| < δ_abel := by rw [abs_of_pos hρ_mem.1]; exact hρ_mem.2.trans_lt hρ_top_abel
  have hγ₀_ends : γ₀ ⟨0, Set.left_mem_Icc.mpr Real.two_pi_pos.le⟩ =
      γ₀ ⟨2 * Real.pi, Set.right_mem_Icc.mpr Real.two_pi_pos.le⟩ :=
    (habel ρ hρ_lt).2 γ₀ hγ₀_sol hγ₀_init
  let γ_per : ℝ → ℝ := glueTwoPi (fun _ ↦ γ₀)
  have hγ_per_periodic : Function.Periodic γ_per (2 * Real.pi) := fun θ ↦ by
    dsimp only [γ_per, glueTwoPi]
    rw [show (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 by
      field_simp [Real.two_pi_pos.ne'], Int.floor_add_one]
    congr 1; push_cast; ring
  have hγ_per_deriv : ∀ θ : ℝ,
      HasDerivAt γ_per (cherkasF n P Q θ * γ_per θ ^ 3 + cherkasG n P Q θ * γ_per θ ^ 2) θ :=
    fun θ ↦ hasDerivAt_glueTwoPi (fun _ ↦ γ₀) hγ₀_sol hγ₀_sol hγ₀_ends.symm hγ₀_ends.symm
  have hγ_per_cont : Continuous γ_per :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hγ_per_deriv θ).continuousAt
  have hγ_per_bounds : ∀ θ : ℝ, 0 < γ_per θ ∧ γ_per θ ≤ 2 * ρ_top := fun θ ↦
    hγ₀_bounds (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le
      (θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)))
  have hγ_per_θ₀ : γ_per θ₀ = γ_init := by
    have heq := glueTwoPi_eq_on_interval (fun _ ↦ γ₀) 0 hγ₀_ends.symm (by simpa using hθ₀_mem)
    change γ_per θ₀ = Set.IccExtend Real.two_pi_pos.le γ₀ (θ₀ - (0 : ℤ) * (2 * Real.pi)) at heq
    rw [Int.cast_zero, zero_mul, sub_zero, Set.IccExtend_of_mem Real.two_pi_pos.le γ₀ hθ₀_mem]
      at heq
    exact heq.trans hγ₀_θ₀
  let w : ℝ → ℝ := fun φ ↦ 1 - polarB P Q φ * γ_per φ
  have hw_cont : Continuous w :=
    continuous_const.sub ((contDiff_polarB P Q).continuous.mul hγ_per_cont)
  have hw_half : ∀ φ : ℝ, 1 / 2 < w φ := fun φ ↦ by
    obtain ⟨hpos, hle⟩ := hγ_per_bounds φ
    have hB_bnd : |polarB P Q φ * γ_per φ| < 1 / 2 := by
      rw [abs_mul, abs_of_pos hpos]
      exact (mul_le_mul (hMB_bnd φ) hle hpos.le hMB_pos.le).trans_lt hMB_prod
    dsimp [w]; linarith [abs_lt.mp hB_bnd]
  obtain ⟨Θ, hΘ_cont, _, hΘ_0, hΘτ, hτΘ, hreg, hΘ_c⟩ :=
    exists_cherkas_lift_on hn hP hQ θ₀ (fun _ ↦ True) hMB_pos hMB_bnd hMB_prod
      (fun θ _ ↦ hγ_per_bounds θ) (fun θ _ ↦ hγ_per_deriv θ)
      hw_cont hw_half (fun _ _ ↦ rfl) (fun _ _ _ _ _ ↦ trivial)
  let r_per : ℝ → ℝ := fun θ ↦ (cherkasInv n P Q (γ_per θ, θ)).1
  have hr_per_cont : Continuous r_per :=
    continuous_fst.comp <| (contDiffOn_cherkasInv n P Q).continuousOn.comp_continuous
      (hγ_per_cont.prodMk continuous_id) fun θ ↦ (hreg θ trivial).1
  have hr_per_per : Function.Periodic r_per (2 * Real.pi) := fun θ ↦ by
    simp only [r_per, cherkasInv_fst, hγ_per_periodic θ, periodic_polarB P Q θ]
  have hr_per_θ₀ : r_per θ₀ = r₀ := by
    have hp₀ : (r₀, θ₀) ∈ polarRegion n P Q := mem_polarRegion_iff.mpr ⟨hr₀_pos, by linarith⟩
    have hmap : cherkasMap n P Q (r₀, θ₀) = (γ_per θ₀, θ₀) := by
      ext <;> simp [cherkasMap_fst, cherkasMap_snd, hγ_per_θ₀, γ_init]
    simpa [r_per, hmap] using congrArg Prod.fst (cherkasInv_cherkasMap hn hp₀)
  have hr_per_lt : ∀ θ : ℝ, r_per θ < ε := fun θ ↦ by
    obtain ⟨hγ_pos, hγ_le⟩ := hγ_per_bounds θ
    have hw_θ : 1 / 2 < 1 - polarB P Q θ * γ_per θ := hw_half θ
    have hq_pos : 0 < γ_per θ / (1 - polarB P Q θ * γ_per θ) := div_pos hγ_pos (by linarith)
    have hq_lt : γ_per θ / (1 - polarB P Q θ * γ_per θ) < ε₁ ^ (n - 1) := calc
      γ_per θ / (1 - polarB P Q θ * γ_per θ) ≤ (2 * ρ_top) / (1 / 2) :=
        div_le_div₀ (by positivity) hγ_le (by norm_num) hw_θ.le
      _ = 4 * ρ_top := by ring
      _ < ε₁ ^ (n - 1) := h4ρ_top_ε₁
    have hn_pos : 0 < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
    have hε₁_rpow : (ε₁ ^ (n - 1)) ^ (1 / ((n : ℝ) - 1)) = ε₁ := by
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
        ← Real.rpow_mul hε₁_pos.le, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    have hr_lt_ε₁ : r_per θ < ε₁ := by
      simpa only [r_per, cherkasInv_fst, hε₁_rpow] using
        Real.rpow_lt_rpow hq_pos.le hq_lt (one_div_pos.mpr hn_pos)
    exact hr_lt_ε₁.trans hε₁_lt_ε
  let T : ℝ := ∫ φ in θ₀..(θ₀ + 2 * Real.pi), w φ
  have hT_pos : 0 < T := by
    have hm := intervalIntegral.integral_mono_on (by linarith [Real.two_pi_pos] :
        θ₀ ≤ θ₀ + 2 * Real.pi) (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume θ₀ (θ₀ + 2 * Real.pi))
      (hw_cont.intervalIntegrable (μ := volume) θ₀ (θ₀ + 2 * Real.pi)) fun φ _ ↦ (hw_half φ).le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm; linarith [Real.pi_pos]
  have hΘ_shift : ∀ t : ℝ, Θ (t + T) = Θ t + 2 * Real.pi := fun t ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hw_cont.intervalIntegrable (μ := volume) θ₀ (θ₀ + 2 * Real.pi))
      (hw_cont.intervalIntegrable (μ := volume) (θ₀ + 2 * Real.pi) (Θ t + 2 * Real.pi))
    have hcomp : (∫ φ in (θ₀ + 2 * Real.pi)..(Θ t + 2 * Real.pi), w φ) =
        ∫ φ in θ₀..(Θ t), w φ := by
      have h := intervalIntegral.integral_comp_add_right w (2 * Real.pi) (a := θ₀) (b := Θ t)
      simpa [w, periodic_polarB P Q _, hγ_per_periodic _] using h.symm
    have hτ_eq : (∫ φ in θ₀..(Θ t + 2 * Real.pi), w φ) = T + t := by rw [← hadj, hcomp, hτΘ t]
    rw [show t + T = T + t by ring, ← hτ_eq, hΘτ]
  let c : ℝ → ℝ × ℝ := fun t ↦ (r_per (Θ t) * Real.cos (Θ t), r_per (Θ t) * Real.sin (Θ t))
  have hc_nonconst : ∃ t : ℝ, c t ≠ c 0 :=
    exists_ne_of_polar_winding hT_pos hΘ_cont (fun t ↦ (hreg (Θ t) trivial).2.2) (fun _ ↦ rfl)
      one_ne_zero (by simpa only [zero_add, Int.cast_one, one_mul] using hΘ_shift 0)
  refine ⟨c, isClosedPlanarOrbit_iff.mpr ⟨isPlanarTrajectory_iff.mpr fun t ↦ hΘ_c t trivial,
      hc_nonconst, T, hT_pos,
      fun t ↦ by simp only [c, hΘ_shift t, hr_per_per _, Real.cos_add_two_pi, Real.sin_add_two_pi],
      fun t ↦ r_per (Θ t), Θ, hr_per_cont.comp hΘ_cont, hΘ_cont,
      fun t ↦ (hreg (Θ t) trivial).2.2, fun _ ↦ rfl, 1, one_ne_zero,
      fun t ↦ by simpa only [Int.cast_one, one_mul] using hΘ_shift t⟩,
    by simp only [c, hΘ_0, hr_per_θ₀, hz₀_polar], fun t ↦ ?_⟩
  have hsq : (c t).1 ^ 2 + (c t).2 ^ 2 = r_per (Θ t) ^ 2 := by
    calc (r_per (Θ t) * Real.cos (Θ t)) ^ 2 + (r_per (Θ t) * Real.sin (Θ t)) ^ 2
        = r_per (Θ t) ^ 2 * (Real.sin (Θ t) ^ 2 + Real.cos (Θ t) ^ 2) := by ring
      _ = r_per (Θ t) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [hsq]
  nlinarith [hr_per_lt (Θ t), (hreg (Θ t) trivial).2.2]

/-! ### 3. Odd-Even Planar Center Criterion -/

private lemma mem_Icc_pi_sub_pi (t : Set.Icc 0 (2 * Real.pi)) :
    (t : ℝ) - Real.pi ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

private lemma mem_Icc_zero_two_pi_add_pi (t : Set.Icc (-Real.pi) Real.pi) :
    (t : ℝ) + Real.pi ∈ Set.Icc 0 (2 * Real.pi) := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

/-- Pullback of a continuous function on `[-π, π]` to `[0, 2π]` via `θ ↦ θ - π`. -/
private noncomputable def shiftPiToZeroTwoPi (u : C(Set.Icc (-Real.pi) Real.pi, ℝ)) :
    C(Set.Icc 0 (2 * Real.pi), ℝ) :=
  ⟨fun t ↦ u ⟨(t : ℝ) - Real.pi, mem_Icc_pi_sub_pi t⟩,
    u.continuous.comp (Continuous.subtype_mk
      (f := fun t : Set.Icc 0 (2 * Real.pi) ↦ (t : ℝ) - Real.pi)
      (continuous_subtype_val.sub continuous_const) mem_Icc_pi_sub_pi)⟩

/-- Pullback of a continuous function on `[0, 2π]` to `[-π, π]` via `t ↦ t + π`. -/
private noncomputable def shiftZeroTwoPiToPi (u : C(Set.Icc 0 (2 * Real.pi), ℝ)) :
    C(Set.Icc (-Real.pi) Real.pi, ℝ) :=
  ⟨fun t ↦ u ⟨(t : ℝ) + Real.pi, mem_Icc_zero_two_pi_add_pi t⟩,
    u.continuous.comp (Continuous.subtype_mk
      (f := fun t : Set.Icc (-Real.pi) Real.pi ↦ (t : ℝ) + Real.pi)
      (continuous_subtype_val.add continuous_const) mem_Icc_zero_two_pi_add_pi)⟩

private lemma isAbelSolIcc_shiftPi_iff (f g x : C(Set.Icc (-Real.pi) Real.pi, ℝ)) :
    IsAbelSolIcc f g x ↔
      IsAbelSolIcc (shiftPiToZeroTwoPi f) (shiftPiToZeroTwoPi g) (shiftPiToZeroTwoPi x) := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have h2pi_le : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
  constructor
  · intro hx
    rw [isAbelSolIcc_iff_hasDerivWithinAt_iccExtend hpi_le] at hx; rw [isAbelSolIcc_iff]
    refine ⟨fun t ↦ Set.IccExtend hpi_le x (t - Real.pi), fun t ↦ ?_, fun t ↦ ?_⟩
    · simp only [shiftPiToZeroTwoPi, ContinuousMap.coe_mk]
      exact Set.IccExtend_of_mem hpi_le x (mem_Icc_pi_sub_pi t)
    · let t' : Set.Icc (-Real.pi) Real.pi := ⟨(t : ℝ) - Real.pi, mem_Icc_pi_sub_pi t⟩
      have hsh : HasDerivWithinAt (fun s : ℝ ↦ s - Real.pi) 1 (Set.Icc 0 (2 * Real.pi))
          (t : ℝ) := by
        simpa using ((hasDerivAt_id _).sub_const Real.pi).hasDerivWithinAt
      have hm : Set.MapsTo (fun s : ℝ ↦ s - Real.pi) (Set.Icc 0 (2 * Real.pi))
          (Set.Icc (-Real.pi) Real.pi) := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simpa only [Function.comp_def, shiftPiToZeroTwoPi, ContinuousMap.coe_mk, one_smul, t']
        using (hx t').scomp (t : ℝ) hsh hm
  · intro hx
    rw [isAbelSolIcc_iff_hasDerivWithinAt_iccExtend h2pi_le] at hx; rw [isAbelSolIcc_iff]
    refine ⟨fun t ↦ Set.IccExtend h2pi_le (shiftPiToZeroTwoPi x) (t + Real.pi),
        fun t ↦ ?_, fun t ↦ ?_⟩
    · change Set.IccExtend h2pi_le (shiftPiToZeroTwoPi x) ((t : ℝ) + Real.pi) = x t
      rw [Set.IccExtend_of_mem h2pi_le _ (mem_Icc_zero_two_pi_add_pi t)]
      dsimp only [shiftPiToZeroTwoPi, ContinuousMap.coe_mk]; congr 1; ext; simp
    · let t' : Set.Icc 0 (2 * Real.pi) := ⟨(t : ℝ) + Real.pi, mem_Icc_zero_two_pi_add_pi t⟩
      have hsh : HasDerivWithinAt (fun s : ℝ ↦ s + Real.pi) 1 (Set.Icc (-Real.pi) Real.pi)
          (t : ℝ) := by
        simpa using ((hasDerivAt_id _).add_const Real.pi).hasDerivWithinAt
      have hm : Set.MapsTo (fun s : ℝ ↦ s + Real.pi) (Set.Icc (-Real.pi) Real.pi)
          (Set.Icc 0 (2 * Real.pi)) := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simpa only [Function.comp_def, shiftPiToZeroTwoPi, ContinuousMap.coe_mk,
        add_sub_cancel_right, one_smul, t'] using (hx t').scomp (t : ℝ) hsh hm

private lemma hasAbelCenterIcc_zero_two_pi_of_symm_pi
    (f g : C(Set.Icc (-Real.pi) Real.pi, ℝ)) (hc : HasAbelCenterIcc f g) :
    HasAbelCenterIcc (shiftPiToZeroTwoPi f) (shiftPiToZeroTwoPi g) := by
  obtain ⟨hpi_lt, δ, hδ, hcenter⟩ := (hasAbelCenterIcc_iff f g).mp hc
  rw [hasAbelCenterIcc_iff]
  refine ⟨Real.two_pi_pos, δ, hδ, fun ρ hρ ↦ ?_⟩
  obtain ⟨⟨x, hx_cl, hx_init⟩, hx_uniq⟩ := hcenter ρ hρ
  obtain ⟨_, hx_sol, hx_ends⟩ := (isClosedAbelSolIcc_iff f g x).mp hx_cl
  refine ⟨⟨shiftPiToZeroTwoPi x, (isClosedAbelSolIcc_iff _ _ _).mpr
      ⟨Real.two_pi_pos.le, (isAbelSolIcc_shiftPi_iff f g x).mp hx_sol, ?_⟩, ?_⟩, ?_⟩
  · simpa only [shiftPiToZeroTwoPi, ContinuousMap.coe_mk, zero_sub, two_mul, add_sub_cancel_right]
      using hx_ends
  · simpa only [shiftPiToZeroTwoPi, ContinuousMap.coe_mk, zero_sub] using hx_init
  · intro y hy_sol hy_init
    let y_back := shiftZeroTwoPiToPi y
    have hy_eq : shiftPiToZeroTwoPi y_back = y := by
      ext t; simp [shiftPiToZeroTwoPi, shiftZeroTwoPiToPi, y_back]
    have hy_back_sol : IsAbelSolIcc f g y_back :=
      (isAbelSolIcc_shiftPi_iff f g y_back).mpr (hy_eq ▸ hy_sol)
    have hy_back_init : y_back ⟨-Real.pi, Set.left_mem_Icc.mpr hpi_lt.le⟩ = ρ := by
      simpa [y_back, shiftZeroTwoPiToPi] using hy_init
    simpa [y_back, shiftZeroTwoPiToPi, two_mul] using hx_uniq y_back hy_back_sol hy_back_init

/-- **Odd-Even Planar Center Criterion**: for $n \ge 2$ and homogeneous degree-$n$ polynomials
$P, Q$, if $\theta \mapsto P(\cos\theta, \sin\theta)$ is odd and
$\theta \mapsto Q(\cos\theta, \sin\theta)$ is even, then the planar system
$\dot{x} = -y + P(x, y)$, $\dot{y} = x + Q(x, y)$ has a center at the origin. -/
theorem hasPlanarCenterAtOrigin_of_odd_even {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hn : 2 ≤ n) (hP : P.IsHomogeneous n) (hQ : Q.IsHomogeneous n)
    (hPodd : Function.Odd (trigEval P)) (hQeven : Function.Even (trigEval Q)) :
    HasPlanarCenterAtOrigin P Q := by
  let f_shift : C(Set.Icc (-Real.pi) Real.pi, ℝ) :=
    ⟨fun t ↦ cherkasF n P Q (Real.pi + (t : ℝ)),
      (contDiff_cherkasF n P Q).continuous.comp (continuous_const.add continuous_subtype_val)⟩
  let g_shift : C(Set.Icc (-Real.pi) Real.pi, ℝ) :=
    ⟨fun t ↦ cherkasG n P Q (Real.pi + (t : ℝ)),
      (contDiff_cherkasG n P Q).continuous.comp (continuous_const.add continuous_subtype_val)⟩
  have hshift := hasAbelCenterIcc_zero_two_pi_of_symm_pi f_shift g_shift
    (hasAbelCenterIcc_of_isOddIcc Real.pi_pos
      ((isOddIcc_iff _).mpr fun t ↦ by simpa [f_shift] using odd_cherkasF_pi_add n hPodd hQeven t.1)
      ((isOddIcc_iff _).mpr fun t ↦ by
        simpa [g_shift] using odd_cherkasG_pi_add n hPodd hQeven t.1))
  rw [show shiftPiToZeroTwoPi f_shift = cherkasFIcc n P Q by
        ext t; simp [shiftPiToZeroTwoPi, f_shift, cherkasFIcc_apply],
      show shiftPiToZeroTwoPi g_shift = cherkasGIcc n P Q by
        ext t; simp [shiftPiToZeroTwoPi, g_shift, cherkasGIcc_apply]] at hshift
  exact hasPlanarCenterAtOrigin_of_hasAbelCenterIcc hn hP hQ hshift

/-- Variant of the odd-even planar center criterion expressed via reflection symmetry on
$[0, 2\pi]$: $P(\cos(2\pi - \theta), \sin(2\pi - \theta)) = -P(\cos\theta, \sin\theta)$ and
$Q(\cos(2\pi - \theta), \sin(2\pi - \theta)) = Q(\cos\theta, \sin\theta)$. -/
theorem hasPlanarCenterAtOrigin_of_two_pi_sub {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hn : 2 ≤ n) (hP : P.IsHomogeneous n) (hQ : Q.IsHomogeneous n)
    (hPodd : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      trigEval P (2 * Real.pi - θ) = -trigEval P θ)
    (hQeven : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      trigEval Q (2 * Real.pi - θ) = trigEval Q θ) :
    HasPlanarCenterAtOrigin P Q :=
  hasPlanarCenterAtOrigin_of_odd_even hn hP hQ
    ((odd_iff_two_pi_sub (periodic_trigEval P)).mpr hPodd)
    ((even_iff_two_pi_sub (periodic_trigEval Q)).mpr hQeven)

end Papers.arxiv_1707_02664
