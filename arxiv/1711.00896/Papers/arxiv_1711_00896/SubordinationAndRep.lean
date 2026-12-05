module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahim Kargar, Hesam Mahzoon, "Notes on the
   starlike log--harmonic mappings of order alpha", arXiv:1711.00896 (v4),
   https://arxiv.org/abs/1711.00896, DOI: https://doi.org/10.1007/s40590-019-00249-z. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1711_00896.Defs
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Example 1.1, Subordination, and Integral Representation of $\mathcal{S}^*_{LH}(\alpha)$

Formalizes Example 1.1 (with Figure 1 cases $\beta = i$ and $\beta = -1/3 + 4i$), Theorem 2.1
(Eq. (2.1)), Lemma 2.1 (Eq. (2.5)), and Theorem 2.2 (Eq. (2.6)) from Rahim Kargar and Hesam
Mahzoon, *"Notes on the starlike log--harmonic mappings of order alpha"* (`arXiv:1711.00896v4`).

## Main declarations

* `example11Fun`, `example11Fun_satisfiesLogHarmonicEqOn`, `example11Fun_isLogHarmonic`,
  `example11Fun_isStarlikeLogHarmonicOfOrder`, `example11Fun_bijOn_ball`,
  `example11Fun_image_ball`, `example11Fun_I_image_ball`,
  `example11Fun_neg_third_add_four_I_image_ball`:
  Example 1.1 (`f_β(z) = z |z|^{2β}`) and its unit-disc bijection property.
* `theorem_2_1_subordination`: Theorem 2.1 characterization of $\mathcal{S}^*_{LH}(\alpha)$ via
  Lindelöf subordination `z h'/h - z g'/g ≺ 2(1 - α)z / (1 - z)` (Eq. (2.1)).
* `lemma_2_1_re_part`: Lemma 2.1 real-part characterization
  `α < 1 + Re(z h'/h - z g'/g)` (Eq. (2.5)).
* `radialIntegral_hasDerivAt`, `theorem_2_2_representation`: parametric radial integral
  differentiation and Theorem 2.2 integral representation of $h$ in terms of $g$ and a Schwarz
  map $\psi$ (Eq. (2.6)).

## Source correspondence

Compiled source: `logharmonic_KM_.tex` (`arXiv:1711.00896v4`):
* Lines 81–87, Figure 1 (`\label{Fig1}`): `example11Fun` and `example11Fun_*`.
* Lines 157–196 (Theorem 2.1, Eq. (2.1), `\label{th. sub}`, `\label{eq. sub th.}`):
  `theorem_2_1_subordination`, `not_isSubordinate_re_logDeriv_example`.
* Lines 200–205 (Lemma 2.1, Eq. (2.5), `\label{lemma re part}`, `\label{Real part}`):
  `lemma_2_1_re_part`.
* Lines 210–228 (Theorem 2.2, Eqs. (2.6)–(2.7), `\label{repres.}`, `\label{log hg}`):
  `radialIntegral_hasDerivAt`, `theorem_2_2_representation`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the proof-line typo (`\mathrm{Re}` inside the
subordination relation on line 192) witnessed by `not_isSubordinate_re_logDeriv_example`.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Interval

namespace Papers.arxiv_1711_00896

/-! ### Example 1.1: `f_β(z) = z |z|^{2β}` -/

section Example11

/-- Model starlike log-harmonic mapping `f_β(z) = z |z|^{2β}` with `h ≡ 1` and `g ≡ 1`. -/
noncomputable def example11Fun (β : ℂ) (z : ℂ) : ℂ :=
  logHarmonicRep β (fun _ ↦ 1) (fun _ ↦ 1) z

/-- Definitional formula for `example11Fun`. -/
lemma example11Fun_def (β : ℂ) :
    example11Fun β = fun z ↦ z * ((‖z‖ : ℂ) ^ (2 * β)) := by
  ext z
  simp [example11Fun, logHarmonicRep_apply]

/-- Pointwise evaluation of `example11Fun`. -/
@[simp, grind =]
lemma example11Fun_apply (β z : ℂ) :
    example11Fun β z = z * ((‖z‖ : ℂ) ^ (2 * β)) := by
  simp [example11Fun, logHarmonicRep_apply]

/-- Correspondence between `example11Fun` and `logHarmonicRep`. -/
lemma example11Fun_eq_logHarmonicRep (β : ℂ) :
    example11Fun β = logHarmonicRep β (fun _ ↦ 1) (fun _ ↦ 1) := by
  ext z
  simp [example11Fun_apply, logHarmonicRep_apply]

/-- Normalization `example11Fun β 0 = 0`. -/
lemma example11Fun_zero (β : ℂ) : example11Fun β 0 = 0 := by
  simp

/-- Normalization `example11Fun β 1 = 1`. -/
lemma example11Fun_one (β : ℂ) : example11Fun β 1 = 1 := by
  simp

/-- The radial power mapping `example11Fun β` satisfies the log-harmonic PDE on `ℂ \ {0}` with
constant dilatation `conj β / (1 + β)` whenever `-1 / 2 < β.re`. -/
theorem example11Fun_satisfiesLogHarmonicEqOn {β : ℂ} (hβ : -1 / 2 < β.re) :
    SatisfiesLogHarmonicEqOn (example11Fun β) (fun _ ↦ conj β / (1 + β)) {0}ᶜ := by
  rw [satisfiesLogHarmonicEqOn_iff]
  intro z hz
  have hz_ne : z ≠ 0 := hz
  have hd : DifferentiableAt ℝ (example11Fun β) z := by
    rw [example11Fun_eq_logHarmonicRep]
    exact differentiableAt_real_logHarmonicRep β hz_ne
      (differentiableAt_const 1) (differentiableAt_const 1)
  have hne : example11Fun β z ≠ 0 := by
    rw [example11Fun_eq_logHarmonicRep]
    exact (logHarmonicRep_ne_zero_iff β hz_ne).mpr ⟨one_ne_zero, one_ne_zero⟩
  refine ⟨hd, hne, ?_⟩
  have hfz : z * planarWirtingerDeriv (example11Fun β) z / example11Fun β z = 1 + β := by
    rw [example11Fun_eq_logHarmonicRep]
    simpa [deriv_const] using planarWirtingerDeriv_logHarmonicRep_div β hz_ne
      (differentiableAt_const 1) (differentiableAt_const 1) one_ne_zero one_ne_zero
  have hfzbar :
      conj z * planarWirtingerDerivBar (example11Fun β) z / example11Fun β z = β := by
    rw [example11Fun_eq_logHarmonicRep]
    simpa [deriv_const] using planarWirtingerDerivBar_logHarmonicRep_div β hz_ne
      (differentiableAt_const 1) (differentiableAt_const 1) one_ne_zero one_ne_zero
  have hcz : conj (planarWirtingerDerivBar (example11Fun β) z) / conj (example11Fun β z) =
      conj β / z := by
    have hconj := congrArg conj hfzbar
    simp only [map_div₀, map_mul, conj_conj] at hconj
    rw [← hconj]
    field_simp [hz_ne]
  have hfz' : planarWirtingerDeriv (example11Fun β) z / example11Fun β z = (1 + β) / z := by
    rw [← hfz]
    field_simp [hz_ne]
  have h1β : 1 + β ≠ 0 := (norm_conj_div_one_add_lt_one hβ).1
  rw [hcz, hfz']
  field_simp [h1β, hz_ne]

/-- The radial power mapping `example11Fun β` is log-harmonic on the unit disc `Metric.ball 0 1`
when `-1 / 2 < β.re`. -/
theorem example11Fun_isLogHarmonic {β : ℂ} (hβ : -1 / 2 < β.re) :
    IsLogHarmonic (example11Fun β) := by
  rw [isLogHarmonic_iff]
  exact ⟨fun _ ↦ conj β / (1 + β), isUnitBallMap_const (norm_conj_div_one_add_lt_one hβ).2,
    satisfiesLogHarmonicEqOn_iff.mpr fun z hz ↦
      satisfiesLogHarmonicEqOn_iff.mp (example11Fun_satisfiesLogHarmonicEqOn hβ) z hz.2⟩

/-- The radial power mapping `example11Fun β` belongs to $\mathcal{S}^*_{LH}(\alpha)$ for all
`0 ≤ α < 1` and `-1 / 2 < β.re`. -/
theorem example11Fun_isStarlikeLogHarmonicOfOrder {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {β : ℂ} (hβ : -1 / 2 < β.re) :
    IsStarlikeLogHarmonicOfOrder α (example11Fun β) := by
  rw [example11Fun_eq_logHarmonicRep]
  rw [isStarlikeLogHarmonicOfOrder_logHarmonicRep_iff hα0 hα1 hβ
    (differentiableOn_const 1) (differentiableOn_const 1) rfl rfl
    (by rw [← example11Fun_eq_logHarmonicRep]; exact example11Fun_isLogHarmonic hβ)]
  intro z _
  simpa [deriv_const] using hα1

private lemma norm_mul_norm_cpow_eq_rpow (γ : ℂ) (z : ℂ) (hγ : 0 < 1 + γ.re) :
    ‖z * ((‖z‖ : ℂ) ^ γ)‖ = ‖z‖ ^ (1 + γ.re) := by
  by_cases hz : z = 0
  · subst hz
    simp [Real.zero_rpow hγ.ne']
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hnorm_cpow : ‖((‖z‖ : ℂ) ^ γ)‖ = ‖z‖ ^ γ.re := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hz_pos.ne'), Complex.norm_exp]
      have hlog : Complex.log (‖z‖ : ℂ) = ((Real.log ‖z‖ : ℝ) : ℂ) :=
        (Complex.ofReal_log (norm_nonneg z)).symm
      rw [hlog, mul_comm, Real.rpow_def_of_pos hz_pos]
      simp [mul_re, mul_comm]
    rw [norm_mul, hnorm_cpow, ← Real.rpow_one_add' (norm_nonneg z) (by linarith)]

private lemma mul_norm_cpow_comp {γ₁ γ₂ : ℂ} (hγ₁ : 0 < 1 + γ₁.re)
    (hγ₂ : (1 + γ₁.re : ℂ) * γ₂ + γ₁ = 0) (z : ℂ) :
    let w := z * ((‖z‖ : ℂ) ^ γ₁)
    w * ((‖w‖ : ℂ) ^ γ₂) = z := by
  intro w
  by_cases hz : z = 0
  · subst hz
    simp [w]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hw_norm : ‖w‖ = ‖z‖ ^ (1 + γ₁.re) := norm_mul_norm_cpow_eq_rpow γ₁ z hγ₁
    have hw_pos : 0 < ‖w‖ := by
      rw [hw_norm]
      exact Real.rpow_pos_of_pos hz_pos _
    have hc_prod : ((‖z‖ : ℂ) ^ γ₁) * ((‖w‖ : ℂ) ^ γ₂) = 1 := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hz_pos.ne'),
        cpow_def_of_ne_zero (ofReal_ne_zero.mpr hw_pos.ne'), ← Complex.exp_add]
      have hlogz : Complex.log (‖z‖ : ℂ) = ((Real.log ‖z‖ : ℝ) : ℂ) :=
        (Complex.ofReal_log (norm_nonneg z)).symm
      have hlogw : Complex.log (‖w‖ : ℂ) =
          ((1 + γ₁.re : ℝ) : ℂ) * ((Real.log ‖z‖ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_log (norm_nonneg w), hw_norm, Real.log_rpow hz_pos, ofReal_mul]
      rw [hlogz, hlogw]
      have hexp0 : ((Real.log ‖z‖ : ℝ) : ℂ) * γ₁ +
          ((1 + γ₁.re : ℝ) : ℂ) * ((Real.log ‖z‖ : ℝ) : ℂ) * γ₂ = 0 := by
        calc ((Real.log ‖z‖ : ℝ) : ℂ) * γ₁ +
              ((1 + γ₁.re : ℝ) : ℂ) * ((Real.log ‖z‖ : ℝ) : ℂ) * γ₂
            = ((Real.log ‖z‖ : ℝ) : ℂ) * (((1 + γ₁.re : ℝ) : ℂ) * γ₂ + γ₁) := by ring
          _ = 0 := by
            have hγ₂' : ((1 + γ₁.re : ℝ) : ℂ) * γ₂ + γ₁ = 0 := by
              simpa [ofReal_add, ofReal_one] using hγ₂
            rw [hγ₂', mul_zero]
      rw [hexp0, Complex.exp_zero]
    calc w * ((‖w‖ : ℂ) ^ γ₂)
        = z * (((‖z‖ : ℂ) ^ γ₁) * ((‖w‖ : ℂ) ^ γ₂)) := by simp only [w]; ring
      _ = z * 1 := by rw [hc_prod]
      _ = z := mul_one z

/-- For `-1 / 2 < β.re`, `example11Fun β` maps `Metric.ball 0 1` bijectively onto itself. -/
theorem example11Fun_bijOn_ball {β : ℂ} (hβ : -1 / 2 < β.re) :
    Set.BijOn (example11Fun β) (Metric.ball 0 1) (Metric.ball 0 1) := by
  let c : ℝ := 1 + 2 * β.re
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hγ₁ : 0 < 1 + (2 * β).re := by
    simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith
  let γ₂ : ℂ := -2 * β / (c : ℂ)
  have hγ₂_re : γ₂.re = -2 * β.re / c := by
    simp [γ₂, div_ofReal_re]
  have hγ₂_pos : 0 < 1 + γ₂.re := by
    rw [hγ₂_re]
    have h1 : 1 + -2 * β.re / c = 1 / c := by
      have hc0 : c ≠ 0 := hc_pos.ne'
      field_simp [hc0]
      dsimp [c]
      ring
    rw [h1]
    exact one_div_pos.mpr hc_pos
  have hc_ne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc_pos.ne'
  have hid₁ : (1 + (2 * β).re : ℂ) * γ₂ + 2 * β = 0 := by
    have hcr : (1 + (2 * β).re : ℂ) = (c : ℂ) := by simp [c]
    rw [hcr]
    dsimp [γ₂]
    field_simp [hc_ne]
    ring
  have hid₂ : (1 + γ₂.re : ℂ) * (2 * β) + γ₂ = 0 := by
    have h1c : (1 + γ₂.re : ℂ) = (1 / c : ℂ) := by
      rw [hγ₂_re]
      push_cast
      field_simp [hc_ne]
      dsimp [c]
      push_cast
      ring
    rw [h1c]
    dsimp [γ₂]
    field_simp [hc_ne]
    ring
  let invFun : ℂ → ℂ := fun w ↦ w * ((‖w‖ : ℂ) ^ γ₂)
  refine ⟨fun z hz ↦ ?_, ?_, ?_⟩
  · rw [mem_ball_zero_iff, example11Fun_apply, norm_mul_norm_cpow_eq_rpow (2 * β) z hγ₁]
    by_cases hz0 : z = 0
    · subst hz0
      have hpow0 : 1 + 2 * β.re ≠ 0 := hc_pos.ne'
      simp [Real.zero_rpow hpow0]
    · exact Real.rpow_lt_one (norm_nonneg z) (mem_ball_zero_iff.mp hz) hγ₁
  · intro z₁ _ z₂ _ heq
    have h1 := mul_norm_cpow_comp hγ₁ hid₁ z₁
    have h2 := mul_norm_cpow_comp hγ₁ hid₁ z₂
    simp only [example11Fun_apply] at heq
    dsimp only at h1 h2
    rw [← h1, ← h2, heq]
  · intro w hw
    refine ⟨invFun w, ?_, ?_⟩
    · rw [mem_ball_zero_iff]
      dsimp [invFun]
      rw [norm_mul_norm_cpow_eq_rpow γ₂ w hγ₂_pos]
      by_cases hw0 : w = 0
      · subst hw0; simp [Real.zero_rpow hγ₂_pos.ne']
      · exact Real.rpow_lt_one (norm_nonneg w) (mem_ball_zero_iff.mp hw) hγ₂_pos
    · rw [example11Fun_apply]
      exact mul_norm_cpow_comp hγ₂_pos hid₂ w

/-- For `-1 / 2 < β.re`, `example11Fun β '' Metric.ball 0 1 = Metric.ball 0 1`. -/
theorem example11Fun_image_ball {β : ℂ} (hβ : -1 / 2 < β.re) :
    example11Fun β '' Metric.ball 0 1 = Metric.ball 0 1 :=
  (example11Fun_bijOn_ball hβ).image_eq

/-- Specialization at `β = Complex.I`: `example11Fun Complex.I` maps `Metric.ball 0 1` onto
itself. -/
theorem example11Fun_I_image_ball :
    example11Fun Complex.I '' Metric.ball 0 1 = Metric.ball 0 1 :=
  example11Fun_image_ball (by norm_num)

/-- Specialization at `β = -1 / 3 + 4 * Complex.I`: `example11Fun ((-1 / 3 : ℂ) + 4 * Complex.I)`
maps `Metric.ball 0 1` onto itself. -/
theorem example11Fun_neg_third_add_four_I_image_ball :
    example11Fun ((-1 / 3 : ℂ) + 4 * Complex.I) '' Metric.ball 0 1 = Metric.ball 0 1 :=
  example11Fun_image_ball (by norm_num)

end Example11

/-! ### Theorem 2.1 and Lemma 2.1: Subordination and real-part characterizations -/

section SubordinationAndRePart

/-- Subordination characterization of $\mathcal{S}^*_{LH}(\alpha)$: for `0 ≤ α < 1`,
`-1 / 2 < β.re`, and a log-harmonic mapping `f = logHarmonicRep β h g` (`h, g` holomorphic on
`Metric.ball 0 1`, `h 0 = g 0 = 1`), `f` belongs to $\mathcal{S}^*_{LH}(\alpha)$ if and only if
`z * h'(z) / h(z) - z * g'(z) / g(z)` is subordinate to `2 * (1 - α) * z / (1 - z)`. -/
theorem theorem_2_1_subordination {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {β : ℂ} (hβ : -1 / 2 < β.re) {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hh0 : h 0 = 1) (hg0 : g 0 = 1)
    (hlog : IsLogHarmonic (logHarmonicRep β h g)) :
    IsStarlikeLogHarmonicOfOrder α (logHarmonicRep β h g) ↔
      Complex.IsSubordinate (fun z ↦ z * deriv h z / h z - z * deriv g z / g z)
        (fun z ↦ 2 * ((1 - α : ℝ) : ℂ) * z / (1 - z)) := by
  have hne := isLogHarmonic_nonvanishing_factors hlog (by simp [hh0]) (by simp [hg0])
  let φ : ℂ → ℂ := fun z ↦ z * deriv h z / h z - z * deriv g z / g z
  have hφ_diff : DifferentiableOn ℂ φ (ball 0 1) := by
    have hh' : DifferentiableOn ℂ (deriv h) (ball 0 1) := hh.deriv isOpen_ball
    have hg' : DifferentiableOn ℂ (deriv g) (ball 0 1) := hg.deriv isOpen_ball
    exact ((differentiableOn_id.mul hh').div hh (fun z hz ↦ (hne z hz).1)).sub
      ((differentiableOn_id.mul hg').div hg (fun z hz ↦ (hne z hz).2))
  have hφ0 : φ 0 = 0 := by simp [φ]
  have ha : 0 < 2 * (1 - α) := by linarith
  have hsub := Complex.isSubordinate_mul_div_one_sub_iff ha hφ_diff hφ0
  have hcast : (fun z : ℂ ↦ ((2 * (1 - α) : ℝ) : ℂ) * z / (1 - z)) =
      (fun z : ℂ ↦ 2 * ((1 - α : ℝ) : ℂ) * z / (1 - z)) := by
    ext z
    push_cast
    ring
  rw [hcast] at hsub
  rw [isStarlikeLogHarmonicOfOrder_logHarmonicRep_iff hα0 hα1 hβ hh hg hh0 hg0 hlog, hsub]
  constructor
  · intro hre z hz
    have hz_re := hre z hz
    dsimp [φ]
    rw [sub_re] at hz_re
    linarith
  · intro hre z hz
    have hz_re := hre z hz
    dsimp [φ] at hz_re
    rw [sub_re]
    linarith

/-- Counterexample showing that taking `Re` inside the subordination left-hand side breaks the
subordination relation: for `h z = exp (z / 4)` and `g ≡ 1`, `z * h'(z) / h(z) - z * g'(z) / g(z)`
equals `z / 4` (which is subordinate to `2 * z / (1 - z)`), whereas `z ↦ ((z / 4).re : ℂ)` is not
complex-differentiable at `0` and hence cannot be subordinate to `2 * z / (1 - z)`. -/
theorem not_isSubordinate_re_logDeriv_example :
    let h : ℂ → ℂ := fun z ↦ Complex.exp (z / 4)
    let g : ℂ → ℂ := fun _ ↦ 1
    Complex.IsSubordinate (fun z ↦ z * deriv h z / h z - z * deriv g z / g z)
        (fun z ↦ 2 * z / (1 - z)) ∧
      ¬ Complex.IsSubordinate (fun z ↦ (((z * deriv h z / h z - z * deriv g z / g z).re : ℝ) : ℂ))
        (fun z ↦ 2 * z / (1 - z)) := by
  dsimp only
  let h : ℂ → ℂ := fun z ↦ Complex.exp (z / 4)
  let g : ℂ → ℂ := fun _ ↦ 1
  have hratio : ∀ z : ℂ, z * deriv h z / h z - z * deriv g z / g z = z / 4 := fun z ↦ by
    have hd : HasDerivAt h (Complex.exp (z / 4) * (1 / 4)) z := by
      simpa using ((hasDerivAt_id z).div_const (4 : ℂ)).cexp
    have hdg : deriv g z = 0 := deriv_const z (1 : ℂ)
    rw [hd.deriv, hdg]
    have he : Complex.exp (z / 4) ≠ 0 := Complex.exp_ne_zero _
    dsimp only [h, g]
    field_simp [he]
    ring
  refine ⟨?_, ?_⟩
  · have hfun : (fun z : ℂ ↦ z * deriv h z / h z - z * deriv g z / g z) =
        fun z ↦ z / 4 := funext hratio
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ z / 4) (ball 0 1) :=
      (differentiable_id.div_const 4).differentiableOn
    have hcast : (fun z : ℂ ↦ 2 * z / (1 - z)) =
        fun z : ℂ ↦ ((2 : ℝ) : ℂ) * z / (1 - z) := by
      ext z; simp
    rw [hfun, hcast, Complex.isSubordinate_mul_div_one_sub_iff (a := 2) zero_lt_two hdiff
      (by simp)]
    intro z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hre : -(1 : ℝ) < z.re := by linarith [(abs_lt.mp ((abs_re_le_norm z).trans_lt hz_lt)).1]
    have hre4 : (z / 4 : ℂ).re = z.re / 4 := by simp [div_eq_mul_inv]
    rw [hre4]
    linarith
  · intro hsub
    rw [Complex.isSubordinate_iff] at hsub
    obtain ⟨ψ, hψ, heq⟩ := hsub
    have hden : ∀ z ∈ ball (0 : ℂ) 1, 1 - ψ z ≠ 0 := fun z hz ↦
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hψ.mapsTo hz))).ne_zero
    have hcomp_diff : DifferentiableOn ℂ (fun z ↦ 2 * ψ z / (1 - ψ z)) (ball 0 1) :=
      ((differentiableOn_const 2).mul hψ.differentiableOn).div
        ((differentiableOn_const 1).sub hψ.differentiableOn) hden
    have hev : (fun z : ℂ ↦ ((z.re / 4 : ℝ) : ℂ)) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ 2 * ψ z / (1 - ψ z) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
      have h1 := heq hz
      simp only [Function.comp_apply] at h1
      change (((z * deriv h z / h z - z * deriv g z / g z).re : ℝ) : ℂ) =
        2 * ψ z / (1 - ψ z) at h1
      have hre4 : (z / 4 : ℂ).re = z.re / 4 := by simp [div_eq_mul_inv]
      rw [hratio z, hre4] at h1
      exact h1
    have hdiff_at : DifferentiableAt ℂ (fun z : ℂ ↦ ((z.re / 4 : ℝ) : ℂ)) 0 :=
      (hcomp_diff.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).congr_of_eventuallyEq hev
    have hid := (hdiff_at.hasDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ rfl))
    have h1 := hasDerivAt_iff_tendsto_slope.mp hid
    have ht1 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun _ ht ↦ ofReal_ne_zero.mpr ht⟩
    have ht2_cont : Tendsto (fun t : ℝ ↦ (t : ℂ) * I) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      have hc : ContinuousAt (fun t : ℝ ↦ (t : ℂ) * I) 0 :=
        Complex.continuous_ofReal.continuousAt.mul continuousAt_const
      simpa using hc.tendsto
    have ht2 : Tendsto (fun t : ℝ ↦ (t : ℂ) * I) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨ht2_cont.mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun _ ht ↦
            mul_ne_zero (ofReal_ne_zero.mpr ht) I_ne_zero⟩
    have hl1 : Tendsto (fun t : ℝ ↦ slope (fun z : ℂ ↦ ((z.re / 4 : ℝ) : ℂ)) 0 (t : ℂ))
        (𝓝[≠] 0) (𝓝 (1 / 4 : ℂ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht
      rw [slope_def_field]
      simp only [zero_re, zero_div, ofReal_zero, sub_zero, ofReal_re, ofReal_div, ofReal_ofNat]
      field_simp [htc]
    have hl2 : Tendsto (fun t : ℝ ↦ slope (fun z : ℂ ↦ ((z.re / 4 : ℝ) : ℂ)) 0 ((t : ℂ) * I))
        (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [slope_def_field]
      simp
    have heq_lim : deriv (fun z : ℂ ↦ ((z.re / 4 : ℝ) : ℂ)) 0 = (1 / 4 : ℂ) :=
      tendsto_nhds_unique (h1.comp ht1) hl1
    have heq_lim2 : deriv (fun z : ℂ ↦ ((z.re / 4 : ℝ) : ℂ)) 0 = 0 :=
      tendsto_nhds_unique (h1.comp ht2) hl2
    have hcontra : (1 / 4 : ℂ) = 0 := heq_lim.symm.trans heq_lim2
    norm_num at hcontra

/-- Lemma 2.1 (Eq. (2.5)): real-part characterization of $\mathcal{S}^*_{LH}(\alpha)$: a
log-harmonic mapping `logHarmonicRep β h g` (`-1 / 2 < β.re`, `h 0 = g 0 = 1`) belongs to
$\mathcal{S}^*_{LH}(\alpha)$ (`0 ≤ α < 1`) if and only if
`α < 1 + Re(z * h'(z) / h(z) - z * g'(z) / g(z))` throughout `Metric.ball 0 1`. -/
theorem lemma_2_1_re_part {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {β : ℂ} (hβ : -1 / 2 < β.re) {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hh0 : h 0 = 1) (hg0 : g 0 = 1)
    (hlog : IsLogHarmonic (logHarmonicRep β h g)) :
    IsStarlikeLogHarmonicOfOrder α (logHarmonicRep β h g) ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, α < 1 + (z * deriv h z / h z - z * deriv g z / g z).re := by
  have hne := isLogHarmonic_nonvanishing_factors hlog (by simp [hh0]) (by simp [hg0])
  have hφ_diff : DifferentiableOn ℂ (fun z ↦ z * deriv h z / h z - z * deriv g z / g z)
      (ball 0 1) :=
    ((differentiableOn_id.mul (hh.deriv isOpen_ball)).div hh (fun z hz ↦ (hne z hz).1)).sub
      ((differentiableOn_id.mul (hg.deriv isOpen_ball)).div hg (fun z hz ↦ (hne z hz).2))
  have hsub := Complex.isSubordinate_mul_div_one_sub_iff (a := 2 * (1 - α)) (by linarith)
    hφ_diff (by simp)
  have hcast : (fun z : ℂ ↦ ((2 * (1 - α) : ℝ) : ℂ) * z / (1 - z)) =
      (fun z : ℂ ↦ 2 * ((1 - α : ℝ) : ℂ) * z / (1 - z)) := by
    ext z; push_cast; ring
  rw [hcast] at hsub
  rw [theorem_2_1_subordination hα0 hα1 hβ hh hg hh0 hg0 hlog, hsub]
  constructor <;> intro H z hz <;> linarith [H z hz]

end SubordinationAndRePart

/-! ### Theorem 2.2: Integral representation of `h` in terms of `g` and a Schwarz map -/

section IntegralRepresentation

/-- Differentiation of the radial primitive `z ↦ ∫ t in (0 : ℝ)..1, z * F (t * z)` for `F`
holomorphic on `Metric.ball 0 1`: its complex derivative at any `z₀ ∈ Metric.ball 0 1` equals
`F z₀`. -/
theorem radialIntegral_hasDerivAt {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun z ↦ ∫ t in (0 : ℝ)..1, z * F ((t : ℂ) * z)) (F z₀) z₀ := by
  let R : ℝ := (‖z₀‖ + 1) / 2
  have hz₀_lt_R : ‖z₀‖ < R := by
    dsimp [R]
    linarith [mem_ball_zero_iff.mp hz₀]
  have hR_lt_one : R < 1 := by
    dsimp [R]
    linarith [mem_ball_zero_iff.mp hz₀]
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg z₀) hz₀_lt_R
  have hclosed_sub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball hR_lt_one
  have hF_cont : ContinuousOn F (closedBall (0 : ℂ) R) :=
    hF.continuousOn.mono hclosed_sub
  have hF'_diff : DifferentiableOn ℂ (deriv F) (ball (0 : ℂ) 1) :=
    hF.deriv isOpen_ball
  have hF'_cont : ContinuousOn (deriv F) (closedBall (0 : ℂ) R) :=
    hF'_diff.continuousOn.mono hclosed_sub
  have hne_cball : (closedBall (0 : ℂ) R).Nonempty := ⟨0, mem_closedBall_self hR_pos.le⟩
  obtain ⟨w₁, _, hw₁_max⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn hne_cball
    (continuous_norm.comp_continuousOn hF_cont)
  obtain ⟨w₂, _, hw₂_max⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn hne_cball
    (continuous_norm.comp_continuousOn hF'_cont)
  let M₁ : ℝ := ‖F w₁‖
  let M₂ : ℝ := ‖deriv F w₂‖
  let G : ℂ → ℝ → ℂ := fun z t ↦ z * F ((t : ℂ) * z)
  let G' : ℂ → ℝ → ℂ := fun z t ↦ F ((t : ℂ) * z) + (t : ℂ) * z * deriv F ((t : ℂ) * z)
  have ht_mem_cball : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) R → ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      (t : ℂ) * z ∈ closedBall (0 : ℂ) R := by
    intro z hz t ht
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖z‖ ≤ 1 * R :=
          mul_le_mul ht.2 (mem_closedBall_zero_iff.mp hz) (norm_nonneg z) zero_le_one
      _ = R := one_mul R
  have hG_meas : ∀ᶠ x in 𝓝 z₀, AEStronglyMeasurable (G x) (volume.restrict (Ι 0 1)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz₀_lt_R)] with x hx
    have hcont : ContinuousOn (G x) (Icc 0 1) := by
      refine continuousOn_const.mul (hF_cont.comp
        ((Complex.continuous_ofReal.continuousOn).mul continuousOn_const) ?_)
      intro t ht
      exact ht_mem_cball (ball_subset_closedBall hx) ht
    have hcont_ioc : ContinuousOn (G x) (Ι 0 1) := by
      rw [uIoc_of_le zero_le_one]
      exact hcont.mono Ioc_subset_Icc_self
    exact hcont_ioc.aestronglyMeasurable measurableSet_uIoc
  have hG_int : IntervalIntegrable (G z₀) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    refine continuousOn_const.mul (hF_cont.comp
      ((Complex.continuous_ofReal.continuousOn).mul continuousOn_const) ?_)
    intro t ht
    exact ht_mem_cball (ball_subset_closedBall (mem_ball_zero_iff.mpr hz₀_lt_R)) ht
  have hG'_meas : AEStronglyMeasurable (G' z₀) (volume.restrict (Ι 0 1)) := by
    have hcont : ContinuousOn (G' z₀) (Icc 0 1) := by
      have h1 : ContinuousOn (fun t : ℝ ↦ F ((t : ℂ) * z₀)) (Icc 0 1) :=
        hF_cont.comp ((Complex.continuous_ofReal.continuousOn).mul continuousOn_const)
          fun _ ht ↦ ht_mem_cball (ball_subset_closedBall (mem_ball_zero_iff.mpr hz₀_lt_R)) ht
      have h2 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * z₀ * deriv F ((t : ℂ) * z₀)) (Icc 0 1) :=
        ((Complex.continuous_ofReal.continuousOn).mul continuousOn_const).mul
          (hF'_cont.comp ((Complex.continuous_ofReal.continuousOn).mul continuousOn_const)
            fun _ ht ↦ ht_mem_cball (ball_subset_closedBall (mem_ball_zero_iff.mpr hz₀_lt_R)) ht)
      exact h1.add h2
    have hcont_ioc : ContinuousOn (G' z₀) (Ι 0 1) := by
      rw [uIoc_of_le zero_le_one]
      exact hcont.mono Ioc_subset_Icc_self
    exact hcont_ioc.aestronglyMeasurable measurableSet_uIoc
  have h_bound : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ x ∈ ball (0 : ℂ) R,
      ‖G' x t‖ ≤ M₁ + R * M₂ := by
    refine Eventually.of_forall fun t ht x hx ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have htx : (t : ℂ) * x ∈ closedBall (0 : ℂ) R :=
      ht_mem_cball (ball_subset_closedBall hx) (Ioc_subset_Icc_self ht)
    have hb1 : ‖F ((t : ℂ) * x)‖ ≤ M₁ := hw₁_max htx
    have hb2 : ‖deriv F ((t : ℂ) * x)‖ ≤ M₂ := hw₂_max htx
    have htx_norm : ‖(t : ℂ) * x‖ ≤ R := mem_closedBall_zero_iff.mp htx
    calc ‖G' x t‖
        ≤ ‖F ((t : ℂ) * x)‖ + ‖(t : ℂ) * x * deriv F ((t : ℂ) * x)‖ := norm_add_le _ _
      _ = ‖F ((t : ℂ) * x)‖ + ‖(t : ℂ) * x‖ * ‖deriv F ((t : ℂ) * x)‖ := by rw [norm_mul]
      _ ≤ M₁ + R * M₂ := add_le_add hb1 (mul_le_mul htx_norm hb2 (norm_nonneg _) hR_pos.le)
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ x ∈ ball (0 : ℂ) R,
      HasDerivAt (fun y ↦ G y t) (G' x t) x := by
    refine Eventually.of_forall fun t ht x hx ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have htx_ball : (t : ℂ) * x ∈ ball (0 : ℂ) 1 :=
      hclosed_sub (ht_mem_cball (ball_subset_closedBall hx) (Ioc_subset_Icc_self ht))
    have hFt : HasDerivAt F (deriv F ((t : ℂ) * x)) ((t : ℂ) * x) :=
      (hF.differentiableAt (isOpen_ball.mem_nhds htx_ball)).hasDerivAt
    have hmul : HasDerivAt (fun y : ℂ ↦ (t : ℂ) * y) (t : ℂ) x := by
      simpa using (hasDerivAt_id x).const_mul (t : ℂ)
    have hcomp : HasDerivAt (fun y : ℂ ↦ F ((t : ℂ) * y))
        (deriv F ((t : ℂ) * x) * (t : ℂ)) x := hFt.comp x hmul
    have hprod := (hasDerivAt_id x).mul hcomp
    refine hprod.congr_deriv ?_
    simp only [G', id_eq, one_mul]
    ring
  obtain ⟨hG'_int, hderiv⟩ :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz₀_lt_R))
      hG_meas hG_int hG'_meas h_bound intervalIntegrable_const h_diff
  have hint_eq : ∫ t in (0 : ℝ)..1, G' z₀ t = F z₀ := by
    let H : ℝ → ℂ := fun t ↦ (t : ℂ) * F ((t : ℂ) * z₀)
    have hH_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt H (G' z₀ t) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have htz : (t : ℂ) * z₀ ∈ ball (0 : ℂ) 1 :=
        hclosed_sub (ht_mem_cball (ball_subset_closedBall (mem_ball_zero_iff.mpr hz₀_lt_R)) ht)
      have hFt : HasDerivAt F (deriv F ((t : ℂ) * z₀)) ((t : ℂ) * z₀) :=
        (hF.differentiableAt (isOpen_ball.mem_nhds htz)).hasDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z₀) z₀ t := by
        simpa using (hasDerivAt_id t).ofReal_comp.mul_const z₀
      have hcomp : HasDerivAt (fun s : ℝ ↦ F ((s : ℂ) * z₀))
          (z₀ * deriv F ((t : ℂ) * z₀)) t := by
        have hsc : HasDerivAt (F ∘ fun s : ℝ ↦ (s : ℂ) * z₀)
            (z₀ • deriv F ((t : ℂ) * z₀)) t := hFt.scomp t hline
        rw [smul_eq_mul] at hsc
        exact hsc
      have hprod := (hasDerivAt_id t).ofReal_comp.mul hcomp
      refine hprod.congr_deriv ?_
      simp only [G', id_eq, ofReal_one, one_mul]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hG'_int
    simpa [H] using hftc
  rwa [hint_eq] at hderiv

private lemma schwarz_integrand_eq_radialIntegral {α : ℝ} {ψ : ℂ → ℂ}
    (hψ : Complex.IsSchwarzMap ψ) (z : ℂ) :
    (∫ t in (0 : ℝ)..1, z * (2 * ((1 - α : ℝ) : ℂ) * ψ ((t : ℂ) * z) /
      (((t : ℂ) * z) * (1 - ψ ((t : ℂ) * z))))) =
      ∫ t in (0 : ℝ)..1,
        z * (2 * ((1 - α : ℝ) : ℂ) * dslope ψ 0 ((t : ℂ) * z) / (1 - ψ ((t : ℂ) * z))) := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  by_cases hz0 : z = 0
  · subst hz0; simp
  · have htz : (t : ℂ) * z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr ht.1.ne') hz0
    rw [dslope_of_ne ψ htz, slope_def_field, hψ.map_zero, sub_zero, sub_zero]
    rw [← div_div]
    ring

private lemma schwarz_radialFactor_differentiableOn {α : ℝ} {ψ : ℂ → ℂ}
    (hψ : Complex.IsSchwarzMap ψ) :
    DifferentiableOn ℂ (fun w ↦ 2 * ((1 - α : ℝ) : ℂ) * dslope ψ 0 w / (1 - ψ w))
      (ball 0 1) := by
  have hdsl : DifferentiableOn ℂ (dslope ψ 0) (ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hψ.differentiableOn
  refine ((differentiableOn_const _).mul hdsl).div
    ((differentiableOn_const 1).sub hψ.differentiableOn) fun w hw ↦ ?_
  exact (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hψ.mapsTo hw))).ne_zero

private lemma mul_schwarz_radialFactor_eq {α : ℝ} {ψ : ℂ → ℂ}
    (hψ : Complex.IsSchwarzMap ψ) (w : ℂ) :
    w * (2 * ((1 - α : ℝ) : ℂ) * dslope ψ 0 w / (1 - ψ w)) =
      2 * ((1 - α : ℝ) : ℂ) * ψ w / (1 - ψ w) := by
  have hd : w * dslope ψ 0 w = ψ w := by
    have h := sub_smul_dslope ψ 0 w
    rw [sub_zero, smul_eq_mul, hψ.map_zero, sub_zero] at h
    exact h
  calc w * (2 * ((1 - α : ℝ) : ℂ) * dslope ψ 0 w / (1 - ψ w))
      = 2 * ((1 - α : ℝ) : ℂ) * (w * dslope ψ 0 w) / (1 - ψ w) := by ring
    _ = 2 * ((1 - α : ℝ) : ℂ) * ψ w / (1 - ψ w) := by rw [hd]

/-- Integral representation of $\mathcal{S}^*_{LH}(\alpha)$: for `0 ≤ α < 1`, `-1 / 2 < β.re`,
and a log-harmonic mapping `f = logHarmonicRep β h g` (`h, g` holomorphic on `Metric.ball 0 1`
with `h 0 = g 0 = 1`), `f` belongs to $\mathcal{S}^*_{LH}(\alpha)$ if and only if there exists a
Schwarz map `ψ` such that
`h z = g z * exp (∫ t in (0 : ℝ)..1, z * (2 * (1 - α) * ψ (t * z) / (t * z * (1 - ψ (t * z)))))`
for all `z ∈ Metric.ball 0 1`. -/
theorem theorem_2_2_representation {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {β : ℂ} (hβ : -1 / 2 < β.re) {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hh0 : h 0 = 1) (hg0 : g 0 = 1)
    (hlog : IsLogHarmonic (logHarmonicRep β h g)) :
    IsStarlikeLogHarmonicOfOrder α (logHarmonicRep β h g) ↔
      ∃ ψ : ℂ → ℂ, Complex.IsSchwarzMap ψ ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
        h z = g z * Complex.exp (∫ t in (0 : ℝ)..1,
          z * (2 * ((1 - α : ℝ) : ℂ) * ψ ((t : ℂ) * z) /
            (((t : ℂ) * z) * (1 - ψ ((t : ℂ) * z))))) := by
  have hne := isLogHarmonic_nonvanishing_factors hlog (by simp [hh0]) (by simp [hg0])
  constructor
  · intro hstar
    have hsub := (theorem_2_1_subordination hα0 hα1 hβ hh hg hh0 hg0 hlog).mp hstar
    rw [Complex.isSubordinate_iff] at hsub
    obtain ⟨ψ, hψ, heq⟩ := hsub
    refine ⟨ψ, hψ, fun z hz ↦ ?_⟩
    let F : ℂ → ℂ := fun w ↦ 2 * ((1 - α : ℝ) : ℂ) * dslope ψ 0 w / (1 - ψ w)
    have hF_diff : DifferentiableOn ℂ F (ball 0 1) := schwarz_radialFactor_differentiableOn hψ
    let Φ : ℂ → ℂ := fun w ↦ ∫ t in (0 : ℝ)..1, w * F ((t : ℂ) * w)
    have hΦ_deriv : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt Φ (F w) w := fun w hw ↦
      radialIntegral_hasDerivAt hF_diff hw
    have hΦ_diff : DifferentiableOn ℂ Φ (ball 0 1) := fun w hw ↦
      (hΦ_deriv w hw).differentiableAt.differentiableWithinAt
    let Q : ℂ → ℂ := fun w ↦ g w * Complex.exp (Φ w) / h w
    have hQ_diff : DifferentiableOn ℂ Q (ball 0 1) :=
      (hg.mul (Complex.differentiable_exp.comp_differentiableOn hΦ_diff)).div hh
        fun w hw ↦ (hne w hw).1
    have hQ_deriv_ne : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → deriv Q w = 0 := fun w hw hw0 ↦ by
      have hg_d : HasDerivAt g (deriv g w) w :=
        (hg.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      have hh_d : HasDerivAt h (deriv h w) w :=
        (hh.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      have hexp_d : HasDerivAt (fun x ↦ Complex.exp (Φ x)) (Complex.exp (Φ w) * F w) w :=
        (hasDerivAt_exp (Φ w)).comp w (hΦ_deriv w hw)
      have hnum_d : HasDerivAt (fun x ↦ g x * Complex.exp (Φ x))
          (deriv g w * Complex.exp (Φ w) + g w * (Complex.exp (Φ w) * F w)) w :=
        hg_d.mul hexp_d
      have hQ_d : HasDerivAt Q
          (((deriv g w * Complex.exp (Φ w) + g w * (Complex.exp (Φ w) * F w)) * h w -
            g w * Complex.exp (Φ w) * deriv h w) / h w ^ 2) w :=
        hnum_d.div hh_d (hne w hw).1
      rw [hQ_d.deriv]
      have hrel := heq hw
      simp only [Function.comp_apply] at hrel
      have hwF : w * F w = 2 * ((1 - α : ℝ) : ℂ) * ψ w / (1 - ψ w) :=
        mul_schwarz_radialFactor_eq hψ w
      have hcomb : w * ((deriv g w * Complex.exp (Φ w) + g w * (Complex.exp (Φ w) * F w)) * h w -
          g w * Complex.exp (Φ w) * deriv h w) =
          g w * h w * Complex.exp (Φ w) *
            (w * F w - (w * deriv h w / h w - w * deriv g w / g w)) := by
        have hhw : h w ≠ 0 := (hne w hw).1
        have hgw : g w ≠ 0 := (hne w hw).2
        field_simp [hhw, hgw]
        ring
      rw [hwF, ← hrel, sub_self, mul_zero] at hcomb
      have hnum0 : (deriv g w * Complex.exp (Φ w) + g w * (Complex.exp (Φ w) * F w)) * h w -
          g w * Complex.exp (Φ w) * deriv h w = 0 := mul_left_cancel₀ hw0 (by simpa using hcomb)
      rw [hnum0, zero_div]
    have hQ_deriv_zero : EqOn (deriv Q) 0 (ball 0 1) := by
      intro w hw
      by_cases hw0 : w = 0
      · subst hw0
        have hcont : ContinuousAt (deriv Q) 0 :=
          ((hQ_diff.deriv isOpen_ball).differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt
        have hev : ∀ᶠ x : ℂ in 𝓝[≠] 0, deriv Q x = 0 := by
          filter_upwards [nhdsWithin_mono (0 : ℂ) (fun _ hx ↦ hx)
            (inter_mem_nhdsWithin {0}ᶜ (isOpen_ball.mem_nhds (mem_ball_self one_pos)))]
            with x hx
          exact hQ_deriv_ne x hx.2 hx.1
        have hlim : Tendsto (deriv Q) (𝓝[≠] 0) (𝓝 0) :=
          tendsto_const_nhds.congr' (hev.mono fun _ hx ↦ hx.symm)
        exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlim
      · exact hQ_deriv_ne w hw hw0
    have hQ_const : Q z = Q 0 :=
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected hQ_diff
        hQ_deriv_zero hz (mem_ball_self one_pos)
    have hQ0 : Q 0 = 1 := by
      have hΦ0 : Φ 0 = 0 := by simp [Φ]
      simp [Q, hΦ0, hh0, hg0]
    rw [hQ0] at hQ_const
    have hhz : h z ≠ 0 := (hne z hz).1
    have hrep : h z = g z * Complex.exp (Φ z) := by
      dsimp [Q] at hQ_const
      exact ((div_eq_one_iff_eq hhz).mp hQ_const).symm
    rw [schwarz_integrand_eq_radialIntegral hψ z]
    exact hrep
  · rintro ⟨ψ, hψ, hrep⟩
    rw [theorem_2_1_subordination hα0 hα1 hβ hh hg hh0 hg0 hlog, Complex.isSubordinate_iff]
    refine ⟨ψ, hψ, fun z hz ↦ ?_⟩
    let F : ℂ → ℂ := fun w ↦ 2 * ((1 - α : ℝ) : ℂ) * dslope ψ 0 w / (1 - ψ w)
    have hF_diff : DifferentiableOn ℂ F (ball 0 1) := schwarz_radialFactor_differentiableOn hψ
    let Φ : ℂ → ℂ := fun w ↦ ∫ t in (0 : ℝ)..1, w * F ((t : ℂ) * w)
    have heq_on : EqOn (fun w ↦ g w * Complex.exp (Φ w)) h (ball 0 1) := fun w hw ↦ by
      rw [hrep w hw, schwarz_integrand_eq_radialIntegral hψ w]
    have hev : (fun w ↦ g w * Complex.exp (Φ w)) =ᶠ[𝓝 z] h :=
      heq_on.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    have hg_d : HasDerivAt g (deriv g z) z :=
      (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hΦ_d : HasDerivAt Φ (F z) z := radialIntegral_hasDerivAt hF_diff hz
    have hprod_d : HasDerivAt (fun w ↦ g w * Complex.exp (Φ w))
        (deriv g z * Complex.exp (Φ z) + g z * (Complex.exp (Φ z) * F z)) z :=
      hg_d.mul ((hasDerivAt_exp (Φ z)).comp z hΦ_d)
    have hh_d : deriv h z =
        deriv g z * Complex.exp (Φ z) + g z * (Complex.exp (Φ z) * F z) := by
      rw [← hev.deriv_eq, hprod_d.deriv]
    have hhz_eq : h z = g z * Complex.exp (Φ z) := (heq_on hz).symm
    have hgz_ne : g z ≠ 0 := (hne z hz).2
    have hexp_ne : Complex.exp (Φ z) ≠ 0 := Complex.exp_ne_zero _
    have hdiv : z * deriv h z / h z - z * deriv g z / g z = z * F z := by
      rw [hh_d, hhz_eq]
      field_simp [hgz_ne, hexp_ne]
      ring
    simp only [Function.comp_apply]
    rw [hdiv, mul_schwarz_radialFactor_eq hψ z]

end IntegralRepresentation

end Papers.arxiv_1711_00896
