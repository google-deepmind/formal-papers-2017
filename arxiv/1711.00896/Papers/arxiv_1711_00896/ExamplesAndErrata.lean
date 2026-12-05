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
public import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
public import PaperLib.Analysis.Prestarlike.Basic

import PaperLib.Analysis.Complex.UnivalentDistortion.BoundaryUnivalence
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Examples, Counterexamples, and Repaired Results in Section 2

Formalizes Example 2.1 (Eq. (2.8)), Remark 2.1, and Example 2.2 (with Figure 2) of
Rahim Kargar and Hesam Mahzoon, *"Notes on the starlike log--harmonic mappings of order alpha"*
(`arXiv:1711.00896v4`), under standard Lean axioms.

## Main declarations

* `example21Fun`, `example21Fun_eq_div`, `example21Fun_isStarlikeLogHarmonicOfOrder`:
  Example 2.1 mapping and its verified repair assuming `g` is holomorphic with `g 0 = 1`,
  `-1 / 2 < β.re`, and `example21Fun α β g` is log-harmonic on `Metric.ball 0 1`.
* `example21Fun_not_isStarlikeLogHarmonicOfOrder_zero_zero_exp_ten`,
  `example21Fun_not_isStarlikeLogHarmonicOfOrder_zero_neg_third_one`,
  `example21Fun_not_isStarlikeLogHarmonicOfOrder_of_zero`: genuine counterexamples to the
  unqualified Example 2.1 statement.
* `remark21_eqOn_ruscheweyhKernel`, `isLogHarmonic_ruscheweyhKernel`,
  `isStarlikeLogHarmonicOfOrder_ruscheweyhKernel`, `remark21_eqOn_koebeFun`,
  `isStarlikeLogHarmonicOfOrder_koebeFun`: Remark 2.1 identification with the Koebe function
  of order `α` (`Complex.ruscheweyhKernel (2 * (1 - α))`) and `Complex.koebeFun`.
* `example22Psi`, `example22F`, `example22FHat`: Example 2.2 functions.
* `not_isSchwarzMapOn_example22Psi`, `not_isSchwarzMapOn_pos`,
  `not_isStarlikeLogHarmonicOfOrderOn_example22FHat`,
  `not_injOn_example22FHat_zero_zero_sixtyFive`: disproofs on `|z| < 0.65`.
* `mapsTo_example22Psi_half`, `isStarlikeLogHarmonicOfOrderOn_example22F_half_of_isLogHarmonicOn`,
  `isStarlikeLogHarmonicOfOrderOn_example22FHat_half`: sharp repairs on `|z| < 1 / 2`.
* `injOn_example22FHat_zero_zero_half`, `not_injOn_example22FHat_zero_zero_of_one_half_lt`,
  `radiusOfInjectivity_example22FHat_zero_zero`: proof that `z ↦ z * exp (2 * z)` has exact
  radius of injectivity `1 / 2`.

## Source correspondence

Compiled source: `logharmonic_KM_.tex` (`arXiv:1711.00896v4`):
* Lines 233–239 (Example 2.1, Eq. (2.8), `\label{f(z)=}`): `example21Fun` and accompanying lemmas.
* Lines 241–247: Remark 2.1 (`isStarlikeLogHarmonicOfOrder_ruscheweyhKernel`,
  `isStarlikeLogHarmonicOfOrder_koebeFun`).
* Lines 249–283 (Figure 2): Example 2.2 (`example22Psi`, `example22F`, `example22FHat`,
  disproofs on `ball 0 (65 / 100)`, repairs on `ball 0 (1 / 2)`, and injectivity radius `1 / 2`).

## Formalization notes

See `README.md` (`## Formalization Notes`) for detailed documentation of the discrepancies and
repairs in Examples 2.1 and 2.2 formalized here.
-/

public section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate Real

namespace Papers.arxiv_1711_00896

/-! ### Private helper lemmas -/

private lemma hasDerivAt_one_sub_cpow_neg (c : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    HasDerivAt (fun w : ℂ ↦ (1 - w) ^ (-c)) (c * (1 - z) ^ (-c - 1)) z := by
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
  exact (hsub.cpow_const hz).congr_deriv (by ring)

private lemma one_sub_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left
  have hre : z.re < 1 := (re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
  simp only [sub_re, one_re]; linarith

private lemma differentiableOn_one_sub_cpow_neg (c : ℂ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ (1 - w) ^ (-c)) (ball 0 1) :=
  fun _ hz ↦ (hasDerivAt_one_sub_cpow_neg c
    (one_sub_mem_slitPlane_of_mem_ball hz)).differentiableAt.differentiableWithinAt

private lemma isLogHarmonicOn_of_holomorphic_ne_zero {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball 0 r))
    (hf_ne : ∀ z ∈ ball (0 : ℂ) r \ {0}, f z ≠ 0) :
    IsLogHarmonicOn r f := by
  rw [isLogHarmonicOn_iff]
  refine ⟨fun _ ↦ 0, isUnitBallMapOn_const hr (by norm_num), ?_⟩
  rw [satisfiesLogHarmonicEqOn_iff]
  intro z hz
  have hfc : DifferentiableAt ℂ f z := hf_diff.differentiableAt (isOpen_ball.mem_nhds hz.1)
  refine ⟨hfc.restrictScalars ℝ, hf_ne z hz, ?_⟩
  rw [planarWirtingerDerivBar_of_differentiableAt hfc]
  simp

private lemma re_one_add_div_one_sub_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < ((1 + z) / (1 - z)).re := by
  have hnorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 1 - z ≠ 0 := fun h0 ↦ by
    have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
    rw [hz1, norm_one] at hnorm; exact lt_irrefl 1 hnorm
  have hpos_ns : 0 < ‖1 - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1z)
  rw [Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]
  have hnum : (1 + z).re * (1 - z).re + (1 + z).im * (1 - z).im = 1 - ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, one_re, sub_re, add_im, one_im, sub_im]; ring
  rw [hnum]
  exact div_pos (by nlinarith [norm_nonneg z]) hpos_ns

/-! ### Example 2.1: Mapping, verified repair, and counterexamples -/

section Example21

/-- Koebe-normalized log-harmonic family:
`z * |z|^(2β) * g(z) * (1 - z)^(-2(1 - α)) * conj(g(z))`. -/
noncomputable def example21Fun (α : ℝ) (β : ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  logHarmonicRep β (fun w ↦ g w * (1 - w) ^ (-((2 * (1 - α) : ℝ) : ℂ))) g z

/-- Definitional unfolding of `example21Fun`. -/
lemma example21Fun_def (α : ℝ) (β : ℂ) (g : ℂ → ℂ) :
    example21Fun α β g =
      logHarmonicRep β (fun w ↦ g w * (1 - w) ^ (-((2 * (1 - α) : ℝ) : ℂ))) g := by
  rfl

/-- Pointwise evaluation of `example21Fun`. -/
@[simp, grind =]
lemma example21Fun_apply (α : ℝ) (β : ℂ) (g : ℂ → ℂ) (z : ℂ) :
    example21Fun α β g z =
      logHarmonicRep β (fun w ↦ g w * (1 - w) ^ (-((2 * (1 - α) : ℝ) : ℂ))) g z := by
  rfl

/-- Quotient form `z * |z|^(2β) * |g(z)|^2 / (1 - z)^(2(1 - α))` of `example21Fun`. -/
theorem example21Fun_eq_div (α : ℝ) (β : ℂ) (g : ℂ → ℂ) (z : ℂ) :
    example21Fun α β g z =
      z * ((‖z‖ : ℂ) ^ (2 * β)) * ((‖g z‖ ^ 2 : ℝ) : ℂ) /
        (1 - z) ^ ((2 * (1 - α) : ℝ) : ℂ) := by
  rw [example21Fun_apply, logHarmonicRep_apply, Complex.cpow_neg, ← div_eq_mul_inv]
  have hgz : g z * conj (g z) = ((‖g z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
  calc z * ((‖z‖ : ℂ) ^ (2 * β)) * (g z * ((1 - z) ^ ((2 * (1 - α) : ℝ) : ℂ))⁻¹) * conj (g z)
      = z * ((‖z‖ : ℂ) ^ (2 * β)) * (g z * conj (g z)) /
          (1 - z) ^ ((2 * (1 - α) : ℝ) : ℂ) := by rw [div_eq_mul_inv]; ring
    _ = z * ((‖z‖ : ℂ) ^ (2 * β)) * ((‖g z‖ ^ 2 : ℝ) : ℂ) /
          (1 - z) ^ ((2 * (1 - α) : ℝ) : ℂ) := by rw [hgz]

/-- When `0 ≤ α < 1`, `-1 / 2 < β.re`, `g` is holomorphic on `Metric.ball 0 1` with `g 0 = 1`, and
`example21Fun α β g` is log-harmonic on `Metric.ball 0 1`, `example21Fun α β g` belongs to
`IsStarlikeLogHarmonicOfOrder α`. -/
theorem example21Fun_isStarlikeLogHarmonicOfOrder {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {β : ℂ} (hβ : -1 / 2 < β.re) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hg0 : g 0 = 1) (hlog : IsLogHarmonic (example21Fun α β g)) :
    IsStarlikeLogHarmonicOfOrder α (example21Fun α β g) := by
  let c : ℂ := ((2 * (1 - α) : ℝ) : ℂ)
  let h : ℂ → ℂ := fun w ↦ g w * (1 - w) ^ (-c)
  have hh : DifferentiableOn ℂ h (ball 0 1) := hg.mul (differentiableOn_one_sub_cpow_neg c)
  have hh0 : h 0 = 1 := by simp [h, hg0]
  have hlog' : IsLogHarmonic (logHarmonicRep β h g) := by rwa [← example21Fun_def]
  have hne := isLogHarmonic_nonvanishing_factors hlog' (hh0 ▸ one_ne_zero) (hg0 ▸ one_ne_zero)
  rw [example21Fun_def]
  rw [isStarlikeLogHarmonicOfOrder_logHarmonicRep_iff hα0 hα1 hβ hh hg hh0 hg0 hlog']
  intro z hz
  have hslit : 1 - z ∈ slitPlane := one_sub_mem_slitPlane_of_mem_ball hz
  have h1z : 1 - z ≠ 0 := slitPlane_ne_zero hslit
  have hg_at : DifferentiableAt ℂ g z := hg.differentiableAt (isOpen_ball.mem_nhds hz)
  have hp_at : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ (-c)) (c * (1 - z) ^ (-c - 1)) z :=
    hasDerivAt_one_sub_cpow_neg c hslit
  have hh_deriv : deriv h z =
      deriv g z * (1 - z) ^ (-c) + g z * (c * (1 - z) ^ (-c - 1)) :=
    (hg_at.hasDerivAt.mul hp_at).deriv
  have hpow_ne : (1 - z) ^ (-c) ≠ 0 :=
    fun h0 ↦ h1z ((Complex.cpow_eq_zero_iff _ _).mp h0).1
  have hgz_ne : g z ≠ 0 := (hne z hz).2
  have hpow_sub : (1 - z) ^ (-c - 1) = (1 - z) ^ (-c) * (1 - z)⁻¹ := by
    rw [show -c - 1 = -c + (-1 : ℂ) by ring, Complex.cpow_add _ _ h1z, Complex.cpow_neg_one]
  have hratio : 1 + z * deriv h z / h z - z * deriv g z / g z =
      (α : ℂ) + ((1 - α : ℝ) : ℂ) * ((1 + z) / (1 - z)) := by
    change 1 + z * deriv h z / (g z * (1 - z) ^ (-c)) - z * deriv g z / g z = _
    rw [hh_deriv, hpow_sub, show c = 2 * ((1 - α : ℝ) : ℂ) by simp [c]]
    push_cast; field_simp [h1z, hgz_ne, hpow_ne]; ring
  have hre : 1 + (z * deriv h z / h z - z * deriv g z / g z).re =
      (1 + z * deriv h z / h z - z * deriv g z / g z).re := by
    simp only [add_re, one_re, sub_re]; ring
  rw [hre, hratio, add_re, ofReal_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  nlinarith [sub_pos.mpr hα1, re_one_add_div_one_sub_pos hz]

/-- Counterexample with `g z = exp (10 * z)`, `α = 0`, `β = 0`: even when `g` is entire and
nonvanishing with `g 0 = 1`, `example21Fun 0 0 g` fails to be log-harmonic (at `z = -1 / 5`,
the PDE forces `w (-1 / 5) = 3 / 2`, of norm `≥ 1`) and hence does not belong to
`IsStarlikeLogHarmonicOfOrder 0`. -/
theorem example21Fun_not_isStarlikeLogHarmonicOfOrder_zero_zero_exp_ten :
    ¬ IsLogHarmonic (example21Fun 0 0 (fun z ↦ Complex.exp (10 * z))) ∧
      ¬ IsStarlikeLogHarmonicOfOrder 0 (example21Fun 0 0 (fun z ↦ Complex.exp (10 * z))) := by
  have hnot : ¬ IsLogHarmonic (example21Fun 0 0 (fun z ↦ Complex.exp (10 * z))) := by
    intro hlog
    rw [example21Fun_def, isLogHarmonic_iff] at hlog
    obtain ⟨w, hw, hpde⟩ := hlog
    let g : ℂ → ℂ := fun z ↦ Complex.exp (10 * z)
    let c : ℂ := ((2 * (1 - (0 : ℝ)) : ℝ) : ℂ)
    let h : ℂ → ℂ := fun w ↦ g w * (1 - w) ^ (-c)
    let z₀ : ℂ := -1 / 5
    have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num [z₀]
    have hz₀_ne : z₀ ≠ 0 := by norm_num [z₀]
    have hslit : 1 - z₀ ∈ slitPlane := one_sub_mem_slitPlane_of_mem_ball hz₀_ball
    have hg_at : HasDerivAt g (10 * Complex.exp (10 * z₀)) z₀ :=
      (((hasDerivAt_id' z₀).const_mul (10 : ℂ)).cexp).congr_deriv (by ring)
    have hp_at : HasDerivAt (fun u : ℂ ↦ (1 - u) ^ (-c)) (c * (1 - z₀) ^ (-c - 1)) z₀ :=
      hasDerivAt_one_sub_cpow_neg c hslit
    have hmul := logHarmonic_dilatation_mul_eq (β := 0) (h := h) (g := g) hpde
      ⟨hz₀_ball, hz₀_ne⟩ hz₀_ne (hg_at.differentiableAt.mul hp_at.differentiableAt)
      hg_at.differentiableAt
    have h1z₀ : 1 - z₀ ≠ 0 := slitPlane_ne_zero hslit
    have hpow_ne : (1 - z₀) ^ (-c) ≠ 0 :=
      fun h0 ↦ h1z₀ ((Complex.cpow_eq_zero_iff _ _).mp h0).1
    have hpow_sub : (1 - z₀) ^ (-c - 1) = (1 - z₀) ^ (-c) * (1 - z₀)⁻¹ := by
      rw [show -c - 1 = -c + (-1 : ℂ) by ring, Complex.cpow_add _ _ h1z₀, Complex.cpow_neg_one]
    have hg_div : z₀ * deriv g z₀ / g z₀ = -2 := by
      rw [hg_at.deriv]; dsimp only [g, z₀]
      have hexp_ne : Complex.exp (10 * (-1 / 5 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      field_simp [hexp_ne]; norm_num
    have hh_deriv : deriv h z₀ =
        (10 * Complex.exp (10 * z₀)) * (1 - z₀) ^ (-c) +
          g z₀ * (c * (1 - z₀) ^ (-c - 1)) := (hg_at.mul hp_at).deriv
    have hh_div : z₀ * deriv h z₀ / h z₀ = -7 / 3 := by
      rw [hh_deriv, hpow_sub]; dsimp only [h, g, c]
      have hexp_ne : Complex.exp (10 * z₀) ≠ 0 := Complex.exp_ne_zero _
      have hz_calc : z₀ * (10 * Complex.exp (10 * z₀) * (1 - z₀) ^ (-c) +
            Complex.exp (10 * z₀) * (c * ((1 - z₀) ^ (-c) * (1 - z₀)⁻¹))) /
          (Complex.exp (10 * z₀) * (1 - z₀) ^ (-c)) = 10 * z₀ + c * z₀ / (1 - z₀) := by
        field_simp [hexp_ne, hpow_ne, h1z₀]
      rw [hz_calc]; dsimp only [z₀, c]; norm_num
    rw [hh_div, hg_div, map_zero, zero_add] at hmul
    have hw_val : w z₀ = 3 / 2 := by linear_combination -((3 / 4 : ℂ) * hmul)
    have hnorm := hw.norm_lt_one hz₀_ball
    rw [hw_val] at hnorm; norm_num at hnorm
  exact ⟨hnot, fun hs ↦ hnot (isStarlikeLogHarmonicOfOrder_iff.mp hs).2.2.1⟩

/-- Counterexample with `α = 0`, `β = -1 / 3`, `g = 1`: even for `g ≡ 1` and `-1 / 2 < β.re`,
`example21Fun 0 (-1 / 3) (fun _ ↦ 1)` fails to be log-harmonic (at `z = -1 / 2`, the PDE forces
`0 = -1 / 3`) and hence does not belong to `IsStarlikeLogHarmonicOfOrder 0`. -/
theorem example21Fun_not_isStarlikeLogHarmonicOfOrder_zero_neg_third_one :
    ¬ IsLogHarmonic (example21Fun 0 (-1 / 3) (fun _ ↦ 1)) ∧
      ¬ IsStarlikeLogHarmonicOfOrder 0 (example21Fun 0 (-1 / 3) (fun _ ↦ 1)) := by
  have hnot : ¬ IsLogHarmonic (example21Fun 0 (-1 / 3) (fun _ ↦ 1)) := by
    intro hlog
    rw [example21Fun_def, isLogHarmonic_iff] at hlog
    obtain ⟨w, _, hpde⟩ := hlog
    let g : ℂ → ℂ := fun _ ↦ 1
    let c : ℂ := ((2 * (1 - (0 : ℝ)) : ℝ) : ℂ)
    let h : ℂ → ℂ := fun w ↦ g w * (1 - w) ^ (-c)
    let z₀ : ℂ := -1 / 2
    have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num [z₀]
    have hz₀_ne : z₀ ≠ 0 := by norm_num [z₀]
    have hslit : 1 - z₀ ∈ slitPlane := one_sub_mem_slitPlane_of_mem_ball hz₀_ball
    have hp_at : HasDerivAt (fun u : ℂ ↦ (1 - u) ^ (-c)) (c * (1 - z₀) ^ (-c - 1)) z₀ :=
      hasDerivAt_one_sub_cpow_neg c hslit
    have hmul := logHarmonic_dilatation_mul_eq (β := -1 / 3) (h := h) (g := g) hpde
      ⟨hz₀_ball, hz₀_ne⟩ hz₀_ne (by simpa [h, g] using hp_at.differentiableAt)
      (differentiableAt_const 1)
    have h1z₀ : 1 - z₀ ≠ 0 := slitPlane_ne_zero hslit
    have hpow_ne : (1 - z₀) ^ (-c) ≠ 0 :=
      fun h0 ↦ h1z₀ ((Complex.cpow_eq_zero_iff _ _).mp h0).1
    have hpow_sub : (1 - z₀) ^ (-c - 1) = (1 - z₀) ^ (-c) * (1 - z₀)⁻¹ := by
      rw [show -c - 1 = -c + (-1 : ℂ) by ring, Complex.cpow_add _ _ h1z₀, Complex.cpow_neg_one]
    have hh_eq : h = fun u : ℂ ↦ (1 - u) ^ (-c) := funext fun _ ↦ one_mul _
    have hh_div : z₀ * deriv h z₀ / h z₀ = -2 / 3 := by
      rw [hh_eq, hp_at.deriv, hpow_sub]
      have hz_calc : z₀ * (c * ((1 - z₀) ^ (-c) * (1 - z₀)⁻¹)) / (1 - z₀) ^ (-c) =
          c * z₀ / (1 - z₀) := by field_simp [hpow_ne, h1z₀]
      rw [hz_calc]; dsimp only [z₀, c]; norm_num
    rw [hh_div, deriv_const z₀ 1, mul_zero, zero_div, add_zero] at hmul
    have hconj : conj ((-1 / 3 : ℂ)) = -1 / 3 := by
      rw [show (-1 / 3 : ℂ) = ((-1 / 3 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    rw [hconj, show (1 : ℂ) + (-1 / 3 : ℂ) + (-2 / 3 : ℂ) = 0 by norm_num, mul_zero] at hmul
    norm_num at hmul
  exact ⟨hnot, fun hs ↦ hnot (isStarlikeLogHarmonicOfOrder_iff.mp hs).2.2.1⟩

/-- Counterexample with `g z = 1 + 2 * z`: `g (-1 / 2) = 0` gives an interior zero of
`example21Fun 0 0 g`, violating `IsLogHarmonic` and `IsStarlikeLogHarmonicOfOrder 0`. -/
theorem example21Fun_not_isStarlikeLogHarmonicOfOrder_of_zero :
    ¬ IsLogHarmonic (example21Fun 0 0 (fun z ↦ 1 + 2 * z)) ∧
      ¬ IsStarlikeLogHarmonicOfOrder 0 (example21Fun 0 0 (fun z ↦ 1 + 2 * z)) := by
  have hnot : ¬ IsLogHarmonic (example21Fun 0 0 (fun z ↦ 1 + 2 * z)) := by
    intro hlog
    rw [isLogHarmonic_iff] at hlog
    obtain ⟨w, _, hpde⟩ := hlog
    have hz_mem : (-1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 \ {0} :=
      ⟨by rw [mem_ball_zero_iff]; norm_num, by norm_num⟩
    have hne := ((satisfiesLogHarmonicEqOn_iff.mp hpde) (-1 / 2) hz_mem).2.1
    apply hne
    rw [example21Fun_apply, logHarmonicRep_apply]
    norm_num
  exact ⟨hnot, fun hs ↦ hnot (isStarlikeLogHarmonicOfOrder_iff.mp hs).2.2.1⟩

end Example21

/-! ### Remark 2.1: Koebe functions of order `α` and the Koebe function -/

section Remark21

/-- Setting `β = 0` and `g ≡ 1` in `example21Fun` yields `Complex.ruscheweyhKernel (2 * (1 - α))`
on `Metric.ball 0 1`. -/
theorem remark21_eqOn_ruscheweyhKernel (α : ℝ) :
    EqOn (example21Fun α 0 (fun _ ↦ 1)) (ruscheweyhKernel (2 * (1 - α))) (ball 0 1) := by
  intro z _
  simp [example21Fun_apply, logHarmonicRep_apply, ruscheweyhKernel_apply]

/-- For every `α : ℝ`, the Koebe function of order `α` (`Complex.ruscheweyhKernel (2 * (1 - α))`)
is log-harmonic on `Metric.ball 0 1` (with zero dilatation). -/
theorem isLogHarmonic_ruscheweyhKernel (α : ℝ) :
    IsLogHarmonic (ruscheweyhKernel (2 * (1 - α))) := by
  rw [← isLogHarmonicOn_one_iff]
  refine isLogHarmonicOn_of_holomorphic_ne_zero one_pos
    (isNormalizedHolomorphicOn_ball_ruscheweyhKernel (2 * (1 - α))).1 fun z hz ↦ ?_
  have h1z : 1 - z ≠ 0 := slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz.1)
  have hpow : (1 - z) ^ (-((2 * (1 - α) : ℝ) : ℂ)) ≠ 0 :=
    fun h0 ↦ h1z ((Complex.cpow_eq_zero_iff _ _).mp h0).1
  rw [ruscheweyhKernel_apply]
  exact mul_ne_zero hz.2 hpow

/-- For `0 ≤ α < 1`, `Complex.ruscheweyhKernel (2 * (1 - α))` belongs to both
`IsStarlikeLogHarmonicOfOrder α` and `Complex.IsStarlikeOfOrder α`. -/
theorem isStarlikeLogHarmonicOfOrder_ruscheweyhKernel {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsStarlikeLogHarmonicOfOrder α (ruscheweyhKernel (2 * (1 - α))) ∧
      IsStarlikeOfOrder α (ruscheweyhKernel (2 * (1 - α))) := by
  have hlog_ker : IsLogHarmonic (ruscheweyhKernel (2 * (1 - α))) :=
    isLogHarmonic_ruscheweyhKernel α
  have hlog_ex : IsLogHarmonic (example21Fun α 0 (fun _ ↦ 1)) :=
    hlog_ker.congr (remark21_eqOn_ruscheweyhKernel α).symm
  have hstar_ex : IsStarlikeLogHarmonicOfOrder α (example21Fun α 0 (fun _ ↦ 1)) :=
    example21Fun_isStarlikeLogHarmonicOfOrder hα0 hα1 (by norm_num)
      (differentiableOn_const 1) rfl hlog_ex
  exact ⟨hstar_ex.congr (remark21_eqOn_ruscheweyhKernel α),
    isStarlikeOfOrder_ruscheweyhKernel hα1⟩

/-- For `α = 0`, `β = 0`, and `g ≡ 1`, `example21Fun` coincides with `Complex.koebeFun` on
`Metric.ball 0 1`. -/
theorem remark21_eqOn_koebeFun :
    EqOn (example21Fun 0 0 (fun _ ↦ 1)) koebeFun (ball 0 1) := by
  intro z hz
  rw [remark21_eqOn_ruscheweyhKernel 0 hz, ruscheweyhKernel_apply, koebeFun_apply]
  have htwo : -((2 * (1 - (0 : ℝ)) : ℝ) : ℂ) = -(2 : ℂ) := by norm_num
  rw [htwo, Complex.cpow_neg, Complex.cpow_two, div_eq_mul_inv]

/-- `Complex.koebeFun` belongs to `IsStarlikeLogHarmonicOfOrder 0` and is schlicht
(`Complex.IsSchlicht`). -/
theorem isStarlikeLogHarmonicOfOrder_koebeFun :
    IsStarlikeLogHarmonicOfOrder 0 koebeFun ∧ IsSchlicht koebeFun := by
  have h0 := (isStarlikeLogHarmonicOfOrder_ruscheweyhKernel le_rfl zero_lt_one).1
  have heq : EqOn (ruscheweyhKernel (2 * (1 - (0 : ℝ)))) koebeFun (ball 0 1) :=
    (remark21_eqOn_ruscheweyhKernel 0).symm.trans remark21_eqOn_koebeFun
  exact ⟨h0.congr heq, isSchlicht_koebeFun⟩

end Remark21

/-! ### Example 2.2: Disproofs on `|z| < 0.65`, repairs on `|z| < 1 / 2`, radius `1 / 2` -/

section Example22

/-- Auxiliary rational map `ψ(z) = z / (1 + z)`. -/
noncomputable def example22Psi (z : ℂ) : ℂ := z / (1 + z)

/-- Pointwise evaluation of `example22Psi`. -/
@[simp, grind =]
lemma example22Psi_apply (z : ℂ) : example22Psi z = z / (1 + z) := by
  rw [example22Psi]

/-- Definitional unfolding of `example22Psi`. -/
lemma example22Psi_def : example22Psi = fun z : ℂ ↦ z / (1 + z) := by
  ext z; exact example22Psi_apply z

/-- Exponentially twisted family `f_{α, β}(z) = z |z|^{2β} e^{2(1 - α)z} |g(z)|^2`. -/
noncomputable def example22F (α : ℝ) (β : ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  logHarmonicRep β (fun w ↦ g w * Complex.exp (2 * ((1 - α : ℝ) : ℂ) * w)) g z

/-- Definitional unfolding of `example22F`. -/
lemma example22F_def (α : ℝ) (β : ℂ) (g : ℂ → ℂ) :
    example22F α β g =
      logHarmonicRep β (fun w ↦ g w * Complex.exp (2 * ((1 - α : ℝ) : ℂ) * w)) g := by
  rfl

/-- Pointwise evaluation of `example22F`. -/
@[simp, grind =]
lemma example22F_apply (α : ℝ) (β : ℂ) (g : ℂ → ℂ) (z : ℂ) :
    example22F α β g z =
      logHarmonicRep β (fun w ↦ g w * Complex.exp (2 * ((1 - α : ℝ) : ℂ) * w)) g z := by
  rfl

/-- Explicit formula `z * |z|^(2β) * exp(2(1 - α)z) * |g(z)|^2` for `example22F`. -/
theorem example22F_apply_eq (α : ℝ) (β : ℂ) (g : ℂ → ℂ) (z : ℂ) :
    example22F α β g z =
      z * ((‖z‖ : ℂ) ^ (2 * β)) * Complex.exp (2 * ((1 - α : ℝ) : ℂ) * z) *
        ((‖g z‖ ^ 2 : ℝ) : ℂ) := by
  rw [example22F_apply, logHarmonicRep_apply]
  have hgz : g z * conj (g z) = ((‖g z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
  calc z * ((‖z‖ : ℂ) ^ (2 * β)) * (g z * Complex.exp (2 * ((1 - α : ℝ) : ℂ) * z)) * conj (g z)
      = z * ((‖z‖ : ℂ) ^ (2 * β)) * Complex.exp (2 * ((1 - α : ℝ) : ℂ) * z) *
          (g z * conj (g z)) := by ring
    _ = z * ((‖z‖ : ℂ) ^ (2 * β)) * Complex.exp (2 * ((1 - α : ℝ) : ℂ) * z) *
          ((‖g z‖ ^ 2 : ℝ) : ℂ) := by rw [hgz]

/-- Specialized exponentially twisted mapping `\widehat{f}_{α, β}(z) = z |z|^{2β} e^{2(1 - α)z}`.
-/
noncomputable def example22FHat (α : ℝ) (β : ℂ) (z : ℂ) : ℂ :=
  example22F α β (fun _ ↦ 1) z

/-- Definitional unfolding of `example22FHat`. -/
lemma example22FHat_def (α : ℝ) (β : ℂ) :
    example22FHat α β = example22F α β (fun _ ↦ 1) := by
  rfl

/-- Pointwise evaluation of `example22FHat`. -/
@[simp, grind =]
lemma example22FHat_apply (α : ℝ) (β : ℂ) (z : ℂ) :
    example22FHat α β z = example22F α β (fun _ ↦ 1) z := by
  rfl

/-- Explicit formula `\widehat{f}_{0, 0}(z) = z * exp (2 * z)`. -/
theorem example22FHat_zero_zero_apply (z : ℂ) :
    example22FHat 0 0 z = z * Complex.exp (2 * z) := by
  rw [example22FHat_apply, example22F_apply_eq]
  simp

/-- Counterexample showing that on `Metric.ball 0 (65 / 100)`, `example22Psi` is neither a
Schwarz self-map of `Metric.ball 0 (65 / 100)` nor bounded in norm by `1` (at `z = -3 / 5`,
`‖example22Psi (-3 / 5)‖ = 3 / 2 > 1`). -/
theorem not_isSchwarzMapOn_example22Psi :
    ¬ IsSchwarzMapOn (65 / 100) example22Psi ∧
      ¬ (∀ z ∈ ball (0 : ℂ) (65 / 100), ‖example22Psi z‖ < 1) := by
  have hz_mem : (-3 / 5 : ℂ) ∈ ball (0 : ℂ) (65 / 100) := by rw [mem_ball_zero_iff]; norm_num
  have hval : ‖example22Psi (-3 / 5)‖ = 3 / 2 := by rw [example22Psi_apply]; norm_num
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [isSchwarzMapOn_iff] at h
    have hm := mem_ball_zero_iff.mp (h.2.2.1 hz_mem)
    rw [hval] at hm; norm_num at hm
  · have hm := h (-3 / 5) hz_mem
    rw [hval] at hm; norm_num at hm

/-- For **every** `r > 0`, `example22Psi` fails `IsSchwarzMapOn r`: `example22Psi` never maps
`Metric.ball 0 r` into `Metric.ball 0 r`. -/
theorem not_isSchwarzMapOn_pos {r : ℝ} (hr : 0 < r) :
    ¬ IsSchwarzMapOn r example22Psi := by
  intro h
  rw [isSchwarzMapOn_iff] at h
  by_cases hr1 : r ≤ 1
  · let t : ℝ := (r / (1 + r) + r) / 2
    have h1r : 0 < 1 + r := by linarith
    have hlt : r / (1 + r) < r := by rw [div_lt_iff₀ h1r]; nlinarith
    have ht_gt : r / (1 + r) < t := by dsimp [t]; linarith
    have ht_lt : t < r := by dsimp [t]; linarith
    have ht_pos : 0 < t := lt_trans (div_pos hr h1r) ht_gt
    have h1t_pos : 0 < 1 - t := by linarith
    have hz_mem : (-(t : ℂ)) ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact ht_lt
    have hm := mem_ball_zero_iff.mp (h.2.2.1 hz_mem)
    have hpsi : ‖example22Psi (-(t : ℂ))‖ = t / (1 - t) := by
      rw [example22Psi_apply, show (1 : ℂ) + -(t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_neg, ← ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_neg, abs_of_pos ht_pos, abs_of_pos h1t_pos]
    rw [hpsi, div_lt_iff₀ h1t_pos] at hm
    have hgt : r * (1 - t) < t := by have := (div_lt_iff₀ h1r).mp ht_gt; linarith
    linarith
  · push Not at hr1
    let t : ℝ := 1 - 1 / (2 * r)
    have ht_pos : 0 < t := by
      have : 1 / (2 * r) < 1 / 2 := by rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
      dsimp [t]; linarith
    have h1t : 1 - t = 1 / (2 * r) := by dsimp [t]; ring
    have h1t_pos : 0 < 1 - t := by rw [h1t]; positivity
    have hz_mem : (-(t : ℂ)) ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      dsimp [t]; linarith [show (0 : ℝ) < 1 / (2 * r) by positivity]
    have hm := mem_ball_zero_iff.mp (h.2.2.1 hz_mem)
    have hpsi : ‖example22Psi (-(t : ℂ))‖ = 2 * r - 1 := by
      rw [example22Psi_apply, show (1 : ℂ) + -(t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_neg, ← ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_neg, abs_of_pos ht_pos, abs_of_pos h1t_pos, h1t]
      dsimp [t]; field_simp [hr.ne']
    rw [hpsi] at hm; linarith

/-- Counterexample showing that for every `α : ℝ` and `β : ℂ`, `example22FHat α β` fails
`IsStarlikeLogHarmonicOfOrderOn (65 / 100) α` (at `z = -3 / 5`, the radial logarithmic
derivative real part equals `α - (1 - α) / 5 < α`). -/
theorem not_isStarlikeLogHarmonicOfOrderOn_example22FHat (α : ℝ) (β : ℂ) :
    ¬ IsStarlikeLogHarmonicOfOrderOn (65 / 100) α (example22FHat α β) := by
  intro hf
  rw [isStarlikeLogHarmonicOfOrderOn_iff] at hf
  have hα1 : α < 1 := hf.2.2.1
  have hstar := hf.2.2.2.2.2
  let z₀ : ℂ := -3 / 5
  have hz₀_mem : z₀ ∈ ball (0 : ℂ) (65 / 100) \ {0} :=
    ⟨by rw [mem_ball_zero_iff]; norm_num [z₀], by norm_num [z₀]⟩
  let c : ℂ := 2 * ((1 - α : ℝ) : ℂ)
  let h : ℂ → ℂ := fun w ↦ 1 * Complex.exp (c * w)
  let g : ℂ → ℂ := fun _ ↦ 1
  have hh_at : HasDerivAt h (c * Complex.exp (c * z₀)) z₀ :=
    ((((hasDerivAt_id' z₀).const_mul c).cexp).const_mul 1).congr_deriv (by ring)
  have hhz_ne : h z₀ ≠ 0 := by simp only [h, one_mul]; exact Complex.exp_ne_zero _
  have hlt := hstar z₀ hz₀_mem
  rw [example22FHat_def, example22F_def,
    re_logHarmonic_radial_deriv_ratio β hz₀_mem.2 hh_at.differentiableAt
      (differentiableAt_const 1) hhz_ne one_ne_zero,
    hh_at.deriv, deriv_const] at hlt
  have hcalc : (z₀ * (c * Complex.exp (c * z₀)) / h z₀ - z₀ * 0 / 1).re =
      -(6 / 5 : ℝ) * (1 - α) := by
    have hsimp : z₀ * (c * Complex.exp (c * z₀)) / h z₀ - z₀ * 0 / 1 = c * z₀ := by
      dsimp only [h]
      have hexp_ne : Complex.exp (c * z₀) ≠ 0 := Complex.exp_ne_zero _
      field_simp [hexp_ne]; ring
    rw [hsimp]
    dsimp only [c, z₀]
    rw [show 2 * ((1 - α : ℝ) : ℂ) * (-3 / 5 : ℂ) = ((-(6 / 5 : ℝ) * (1 - α) : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re]
  rw [hcalc] at hlt; linarith

/-- **Verified boundary repair for `example22Psi`:** on `Metric.ball 0 (1 / 2)`, `example22Psi` is
holomorphic, fixes `0`, and maps `Metric.ball 0 (1 / 2)` into the unit disc `Metric.ball 0 1`. -/
theorem mapsTo_example22Psi_half :
    DifferentiableOn ℂ example22Psi (ball 0 (1 / 2)) ∧
      example22Psi 0 = 0 ∧ MapsTo example22Psi (ball 0 (1 / 2)) (ball 0 1) := by
  have hden : ∀ z ∈ ball (0 : ℂ) (1 / 2), 1 + z ≠ 0 := fun z hz h0 ↦ by
    have hnorm := mem_ball_zero_iff.mp hz
    have hz1 : z = -1 := eq_neg_of_add_eq_zero_right h0
    rw [hz1, norm_neg, norm_one] at hnorm; norm_num at hnorm
  refine ⟨differentiableOn_id.div ((differentiableOn_const 1).add differentiableOn_id) hden,
    by simp [example22Psi_apply], fun z hz ↦ ?_⟩
  rw [mem_ball_zero_iff, example22Psi_apply, norm_div]
  have hz_lt : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz
  have htri := norm_sub_le (1 + z) z
  rw [add_sub_cancel_right, norm_one] at htri
  have h1z_pos : 0 < ‖1 + z‖ := by linarith
  rw [div_lt_one h1z_pos]; linarith

/-- **Verified domain repair for `example22F`:** for `0 ≤ α < 1`, `-1 / 2 < β.re`, `g` analytic on
`Metric.ball 0 (1 / 2)` with `g 0 = 1`, if `example22F α β g` is log-harmonic on
`Metric.ball 0 (1 / 2)`, then it belongs to `IsStarlikeLogHarmonicOfOrderOn (1 / 2) α`. -/
theorem isStarlikeLogHarmonicOfOrderOn_example22F_half_of_isLogHarmonicOn {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {β : ℂ} (hβ : -1 / 2 < β.re) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 (1 / 2))) (hg0 : g 0 = 1)
    (hlog : IsLogHarmonicOn (1 / 2) (example22F α β g)) :
    IsStarlikeLogHarmonicOfOrderOn (1 / 2) α (example22F α β g) := by
  let c : ℂ := 2 * ((1 - α : ℝ) : ℂ)
  let h : ℂ → ℂ := fun w ↦ g w * Complex.exp (c * w)
  have hh : DifferentiableOn ℂ h (ball 0 (1 / 2)) :=
    hg.mul (((differentiableOn_const c).mul differentiableOn_id).cexp)
  have hh0 : h 0 = 1 := by simp [h, hg0]
  have hlog' : IsLogHarmonicOn (1 / 2) (logHarmonicRep β h g) := by rwa [← example22F_def]
  have hne := isLogHarmonicOn_nonvanishing_factors hlog' (hh0 ▸ one_ne_zero) (hg0 ▸ one_ne_zero)
  rw [example22F_def]
  rw [isStarlikeLogHarmonicOfOrderOn_logHarmonicRep_iff (by norm_num) hα0 hα1 hβ hh hg
    hh0 hg0 hlog']
  intro z hz
  have hg_at : DifferentiableAt ℂ g z := hg.differentiableAt (isOpen_ball.mem_nhds hz)
  have hexp_at : HasDerivAt (fun w : ℂ ↦ Complex.exp (c * w)) (c * Complex.exp (c * z)) z :=
    (((hasDerivAt_id' z).const_mul c).cexp).congr_deriv (by ring)
  have hh_deriv : deriv h z =
      deriv g z * Complex.exp (c * z) + g z * (c * Complex.exp (c * z)) :=
    (hg_at.hasDerivAt.mul hexp_at).deriv
  have hexp_ne : Complex.exp (c * z) ≠ 0 := Complex.exp_ne_zero _
  have hgz_ne : g z ≠ 0 := (hne z hz).2
  have hcalc : 1 + (z * deriv h z / h z - z * deriv g z / g z).re = 1 + 2 * (1 - α) * z.re := by
    have hratio : z * deriv h z / h z - z * deriv g z / g z = c * z := by
      change z * deriv h z / (g z * Complex.exp (c * z)) - z * deriv g z / g z = c * z
      rw [hh_deriv]; field_simp [hgz_ne, hexp_ne]; ring
    rw [hratio]
    rw [show c * z = (((2 * (1 - α) : ℝ) : ℂ)) * z by dsimp only [c]; push_cast; ring,
      mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [hcalc]
  have hnorm : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz
  have hz_re : -1 / 2 < z.re := by
    have hle : -‖z‖ ≤ z.re := neg_le.mp ((neg_re z).symm ▸ re_le_norm (-z) |>.trans_eq
      (norm_neg z))
    linarith
  nlinarith [sub_pos.mpr hα1]

/-- **Verified domain repair for `example22FHat`:** for `0 ≤ α < 1`, `example22FHat α 0` belongs
to `IsStarlikeLogHarmonicOfOrderOn (1 / 2) α`. -/
theorem isStarlikeLogHarmonicOfOrderOn_example22FHat_half {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsStarlikeLogHarmonicOfOrderOn (1 / 2) α (example22FHat α 0) := by
  have hlog : IsLogHarmonicOn (1 / 2) (example22FHat α 0) := by
    have heq : EqOn (fun z : ℂ ↦ z * Complex.exp (2 * ((1 - α : ℝ) : ℂ) * z))
        (example22FHat α 0) (ball 0 (1 / 2)) := fun z _ ↦ by
      rw [example22FHat_apply, example22F_apply_eq]; simp
    refine (isLogHarmonicOn_of_holomorphic_ne_zero (by norm_num) ?_ fun z hz ↦ ?_).congr heq
    · exact differentiableOn_id.mul (((differentiableOn_const _).mul differentiableOn_id).cexp)
    · exact mul_ne_zero hz.2 (Complex.exp_ne_zero _)
  exact isStarlikeLogHarmonicOfOrderOn_example22F_half_of_isLogHarmonicOn hα0 hα1 (by norm_num)
    (differentiableOn_const 1) rfl hlog

/-! #### Exact radius of injectivity `1 / 2` for `\widehat{f}_{0, 0}(z) = z e^{2z}` -/

private lemma monotone_add_sin : Monotone (fun t : ℝ ↦ t + Real.sin t) := by
  intro s t hst
  have h := Real.lipschitzWith_sin.dist_le_mul t s
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr hst)] at h
  linarith [neg_le_of_abs_le h]

private lemma sin_nonpos_of_pi_le_of_le_two_pi {x : ℝ} (h1 : Real.pi ≤ x) (h2 : x ≤ 2 * Real.pi) :
    Real.sin x ≤ 0 := by
  have hshift : x = (x - Real.pi) + Real.pi := by ring
  rw [hshift, Real.sin_add_pi]
  exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

private lemma injOn_mul_exp_unitBall :
    InjOn (fun w : ℂ ↦ w * Complex.exp w) (ball 0 1) := by
  let f : ℂ → ℂ := fun w ↦ w * Complex.exp w
  have hf_entire : Differentiable ℂ f := differentiable_id.mul differentiable_id.cexp
  have hf_an : AnalyticOnNhd ℂ f (closedBall 0 1) :=
    (hf_entire.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
  have hf_nc : ¬ EqOn f (fun _ ↦ f 0) (ball 0 1) := by
    intro heq
    have h1 := heq (by rw [mem_ball_zero_iff]; norm_num : (1 / 2 : ℂ) ∈ ball 0 1)
    simp only [f, zero_mul] at h1
    exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _) h1
  refine injOn_ball_of_re_unitCircleWindingNumber_le_one hf_an hf_nc fun w hw ↦ ?_
  let γ : ℝ → ℂ := fun t ↦ f (Complex.exp ((t : ℂ) * I))
  let η : ℝ → ℂ := fun t ↦ γ t - w
  have hγ_pc1 : ∀ a b : ℝ, TauCeti.IsPiecewiseC1On γ a b := fun a b ↦
    isPiecewiseC1On_comp_exp_mul_I (hf_an.mono sphere_subset_closedBall) a b
  have hη_pc1 : ∀ a b : ℝ, TauCeti.IsPiecewiseC1On η a b := fun a b ↦
    (hγ_pc1 a b).sub (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const)
  have hη_avoid : ∀ t : ℝ, η t ≠ 0 := fun t h0 ↦ hw
    ⟨Complex.exp ((t : ℂ) * I), by rw [mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I],
      sub_eq_zero.mp h0⟩
  have hη_per : Function.Periodic η (2 * Real.pi) := fun t ↦ by
    dsimp only [η, γ]
    rw [show (((t + 2 * Real.pi : ℝ) : ℂ) * I) = (t : ℂ) * I + 2 * Real.pi * I by
      push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  let θ : ℝ → ℝ := fun t ↦ t + Real.sin t
  have hγ_polar : ∀ t : ℝ,
      γ t = ((Real.exp (Real.cos t) : ℝ) : ℂ) * Complex.exp ((θ t : ℂ) * I) := fun t ↦ by
    have harg : (t : ℂ) * I + Complex.exp ((t : ℂ) * I) =
        ((Real.cos t : ℝ) : ℂ) + ((θ t : ℝ) : ℂ) * I := by
      rw [Complex.exp_mul_I]; dsimp only [θ]; push_cast; ring
    dsimp only [γ, f]; rw [← Complex.exp_add, harg, Complex.exp_add, Complex.ofReal_exp]
  have hθ_cont : Continuous θ := continuous_id.add Real.continuous_sin
  have hθ_per : ∀ t : ℝ, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi := fun t ↦ by
    dsimp only [θ]; rw [Real.sin_add_two_pi]; ring
  rw [re_unitCircleWindingNumber_eq_pathAngleVar_div, div_le_one (by positivity)]
  change pathAngleVar η (-Real.pi) Real.pi ≤ 2 * Real.pi
  by_cases hw0 : w = 0
  · subst hw0
    have hη_eq : η = γ := funext fun t ↦ sub_zero _
    rw [hη_eq]
    have him_nonneg : ∀ t ∈ Icc (0 : ℝ) Real.pi, 0 ≤ (γ t).im := fun t ht ↦ by
      rw [hγ_polar t, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
      exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi
        (by simpa [θ] using monotone_add_sin ht.1) (by simpa [θ] using monotone_add_sin ht.2))
    have him_nonpos : ∀ t ∈ Icc (-Real.pi) 0, 0 ≤ (-γ t).im := fun t ht ↦ by
      rw [neg_im, hγ_polar t, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
      have hneg : 0 ≤ -(θ t) ∧ -(θ t) ≤ Real.pi := by
        have hlo := monotone_add_sin ht.1
        have hhi := monotone_add_sin ht.2
        simp only [Real.sin_neg, Real.sin_pi, Real.sin_zero, neg_zero, add_zero] at hlo hhi
        constructor <;> linarith
      rw [← mul_neg, ← Real.sin_neg]
      exact mul_nonneg (Real.exp_pos _).le
        (Real.sin_nonneg_of_nonneg_of_le_pi hneg.1 hneg.2)
    have h1 : pathAngleVar γ (-Real.pi) 0 ≤ Real.pi := by
      rw [← pathAngleVar_const_mul (u := (-1 : ℂ)) (by norm_num)]
      refine pathAngleVar_le_pi_of_im_nonneg
        (((contDiff_const.mul contDiff_id).contDiffOn).comp_isPiecewiseC1On
          (hγ_pc1 (-Real.pi) 0) fun _ _ ↦ mem_univ _)
        fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
      exact ⟨mul_ne_zero (by norm_num) (by simpa [hη_eq] using hη_avoid t),
        by simpa using him_nonpos t ht⟩
    have h2 : pathAngleVar γ 0 Real.pi ≤ Real.pi := by
      refine pathAngleVar_le_pi_of_im_nonneg (hγ_pc1 0 Real.pi) fun t ht ↦ ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at ht
      exact ⟨by simpa [hη_eq] using hη_avoid t, him_nonneg t ht⟩
    have hsplit := pathAngleVar_add_of_mem_Icc (hγ_pc1 (-Real.pi) Real.pi)
      ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩ fun t _ ↦ by simpa [hη_eq] using hη_avoid t
    linarith
  · let φ : ℝ := Complex.arg w
    have hφ_mem : φ ∈ Icc (θ (-Real.pi)) (θ Real.pi) := by
      simp only [θ, Real.sin_neg, Real.sin_pi, neg_zero, add_zero]
      exact ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩
    obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc (by linarith [Real.pi_pos])
      hθ_cont.continuousOn hφ_mem
    have hφ_pi_mem : φ + Real.pi ∈ Icc (θ t₀) (θ (t₀ + 2 * Real.pi)) := by
      rw [ht₀, hθ_per, ht₀]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    obtain ⟨t₁, ht₁_mem, ht₁⟩ := intermediate_value_Icc (by linarith [Real.pi_pos])
      hθ_cont.continuousOn hφ_pi_mem
    have hper_var : pathAngleVar η (-Real.pi) Real.pi = pathAngleVar η t₀ (t₀ + 2 * Real.pi) := by
      rw [pathAngleVar_eq_integral (hη_pc1 (-Real.pi) Real.pi) fun t _ ↦ hη_avoid t,
        pathAngleVar_eq_integral (hη_pc1 t₀ (t₀ + 2 * Real.pi)) fun t _ ↦ hη_avoid t]
      have hg_per : Function.Periodic (fun t : ℝ ↦ (deriv η t / η t).im) (2 * Real.pi) :=
        fun t ↦ by
          dsimp only
          have hd : deriv η (t + 2 * Real.pi) = deriv η t := by
            have hcomp : (fun s : ℝ ↦ η (s + 2 * Real.pi)) = η := funext hη_per
            simpa only [Function.comp_def, hcomp] using
              (deriv_comp_add_const η (2 * Real.pi) t).symm
          rw [hd, hη_per t]
      simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
        hg_per.intervalIntegral_add_eq (-Real.pi) t₀
    have him_formula : ∀ t : ℝ, (w⁻¹ * η t).im =
        ‖w‖⁻¹ * Real.exp (Real.cos t) * Real.sin (θ t - φ) := fun t ↦ by
      have hw_polar : w = ((‖w‖ : ℂ)) * Complex.exp ((φ : ℂ) * I) :=
        (Complex.norm_mul_exp_arg_mul_I w).symm
      have hexp_diff : Complex.exp (-((φ : ℂ) * I)) * Complex.exp ((θ t : ℂ) * I) =
          Complex.exp (((θ t - φ : ℝ) : ℂ) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hdiv : w⁻¹ * γ t =
          (((‖w‖⁻¹ * Real.exp (Real.cos t) : ℝ) : ℂ)) *
            Complex.exp (((θ t - φ : ℝ) : ℂ) * I) := by
        conv_lhs => rw [hw_polar, hγ_polar t]
        rw [mul_inv, ← Complex.exp_neg]
        rw [show ((‖w‖ : ℂ)⁻¹ * Complex.exp (-((φ : ℂ) * I))) *
              (((Real.exp (Real.cos t) : ℝ) : ℂ) * Complex.exp ((θ t : ℂ) * I)) =
            ((‖w‖ : ℂ)⁻¹ * ((Real.exp (Real.cos t) : ℝ) : ℂ)) *
              (Complex.exp (-((φ : ℂ) * I)) * Complex.exp ((θ t : ℂ) * I)) by ring,
          hexp_diff, ofReal_mul, ofReal_inv]
      dsimp only [η]
      rw [mul_sub, inv_mul_cancel₀ hw0, sub_im, one_im, sub_zero, hdiv, mul_im, ofReal_re,
        ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    have hcoeff_pos : ∀ t : ℝ, 0 < ‖w‖⁻¹ * Real.exp (Real.cos t) := fun t ↦
      mul_pos (inv_pos.mpr (norm_pos_iff.mpr hw0)) (Real.exp_pos _)
    have h1 : pathAngleVar η t₀ t₁ ≤ Real.pi := by
      rw [← pathAngleVar_const_mul (u := w⁻¹) (inv_ne_zero hw0)]
      refine pathAngleVar_le_pi_of_im_nonneg
        (((contDiff_const.mul contDiff_id).contDiffOn).comp_isPiecewiseC1On
          (hη_pc1 t₀ t₁) fun _ _ ↦ mem_univ _)
        fun t ht ↦ ?_
      rw [Set.uIcc_of_le ht₁_mem.1] at ht
      refine ⟨mul_ne_zero (inv_ne_zero hw0) (hη_avoid t), ?_⟩
      rw [him_formula t]
      exact mul_nonneg (hcoeff_pos t).le (Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith [monotone_add_sin ht.1, ht₀]) (by linarith [monotone_add_sin ht.2, ht₁]))
    have h2 : pathAngleVar η t₁ (t₀ + 2 * Real.pi) ≤ Real.pi := by
      rw [← pathAngleVar_const_mul (u := -w⁻¹) (neg_ne_zero.mpr (inv_ne_zero hw0))]
      refine pathAngleVar_le_pi_of_im_nonneg
        (((contDiff_const.mul contDiff_id).contDiffOn).comp_isPiecewiseC1On
          (hη_pc1 t₁ (t₀ + 2 * Real.pi)) fun _ _ ↦ mem_univ _)
        fun t ht ↦ ?_
      rw [Set.uIcc_of_le ht₁_mem.2] at ht
      refine ⟨mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hw0)) (hη_avoid t), ?_⟩
      rw [neg_mul, neg_im, him_formula t]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hcoeff_pos t).le
        (sin_nonpos_of_pi_le_of_le_two_pi (by linarith [monotone_add_sin ht.1, ht₁])
          (by linarith [monotone_add_sin ht.2, hθ_per t₀, ht₀])))
    have hsplit := pathAngleVar_add_of_mem_Icc (hη_pc1 t₀ (t₀ + 2 * Real.pi)) ht₁_mem
      fun t _ ↦ hη_avoid t
    linarith

/-- **Injectivity of `\widehat{f}_{0, 0}` on `|z| < 1 / 2`.** -/
theorem injOn_example22FHat_zero_zero_half :
    InjOn (example22FHat 0 0) (ball 0 (1 / 2)) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hw₁ : 2 * z₁ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]; linarith [mem_ball_zero_iff.mp hz₁]
  have hw₂ : 2 * z₂ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]; linarith [mem_ball_zero_iff.mp hz₂]
  have heqw : (2 * z₁) * Complex.exp (2 * z₁) = (2 * z₂) * Complex.exp (2 * z₂) := by
    simp only [example22FHat_zero_zero_apply] at heq; linear_combination 2 * heq
  exact mul_left_cancel₀ two_ne_zero (injOn_mul_exp_unitBall hw₁ hw₂ heqw)

/-- **Non-injectivity of `\widehat{f}_{0, 0}` on every larger disc `|z| < r` (`1 / 2 < r`).** -/
theorem not_injOn_example22FHat_zero_zero_of_one_half_lt {r : ℝ} (hr : 1 / 2 < r) :
    ¬ InjOn (example22FHat 0 0) (ball 0 r) := by
  intro hinj
  let δ : ℝ := min (r - 1 / 2) (1 / 4) / 2
  have hδ_pos : 0 < δ := half_pos (lt_min (sub_pos.mpr hr) (by norm_num))
  have hδ_lt_r : δ < r - 1 / 2 := (half_lt_self (lt_min (sub_pos.mpr hr) (by norm_num))).trans_le
    (min_le_left _ _)
  have hδ_lt_quarter : δ < 1 / 4 :=
    (half_lt_self (lt_min (sub_pos.mpr hr) (by norm_num))).trans_le (min_le_right _ _)
  let φ : ℝ → ℝ := fun t ↦ t * Real.exp (2 * t)
  have hφ_cont : Continuous φ :=
    continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hφ_min : ∀ y : ℝ, y ≠ 0 → φ (-1 / 2) < φ (-1 / 2 + y) := fun y hy ↦ by
    have hexp_lt : 1 - 2 * y < Real.exp (-2 * y) := by
      have h1 := Real.add_one_lt_exp (show -2 * y ≠ 0 by exact mul_ne_zero (by norm_num) hy)
      linarith
    have hmul : (1 - 2 * y) * Real.exp (2 * y) < 1 := by
      have h1 := mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos (2 * y))
      rwa [← Real.exp_add, show -2 * y + 2 * y = 0 by ring, Real.exp_zero] at h1
    have h3 := mul_lt_mul_of_pos_left (show (-1 / 2 : ℝ) < (-1 / 2 + y) * Real.exp (2 * y) by
      linarith) (Real.exp_pos (-1))
    have heq_r : Real.exp (-1) * ((-1 / 2 + y) * Real.exp (2 * y)) = φ (-1 / 2 + y) := by
      dsimp only [φ]; rw [show 2 * (-1 / 2 + y) = -1 + 2 * y by ring, Real.exp_add]; ring
    have heq_l : Real.exp (-1) * (-1 / 2 : ℝ) = φ (-1 / 2) := by
      dsimp only [φ]; norm_num; ring
    linarith
  let a : ℝ := -1 / 2 - δ
  let b : ℝ := -1 / 2 + δ
  have ha_ball : (a : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by dsimp [a]; linarith)]
    dsimp [a]; linarith
  have hb_ball : (b : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by dsimp [b]; linarith)]
    dsimp [b]; linarith
  have hmem_ball_of_Icc : ∀ {c : ℝ}, c ∈ Icc a b → (c : ℂ) ∈ ball (0 : ℂ) r := fun {c} hc ↦ by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    dsimp [a, b] at hc; constructor <;> linarith [hc.1, hc.2]
  have hφ_a : φ (-1 / 2) < φ a := by
    simpa [a, sub_eq_add_neg] using hφ_min (-δ) (neg_ne_zero.mpr hδ_pos.ne')
  have hφ_b : φ (-1 / 2) < φ b := hφ_min δ hδ_pos.ne'
  have hφ_cast : ∀ t : ℝ, example22FHat 0 0 (t : ℂ) = ((φ t : ℝ) : ℂ) := fun t ↦ by
    rw [example22FHat_zero_zero_apply]; dsimp only [φ]
    rw [ofReal_mul, ofReal_exp, ofReal_mul, ofReal_ofNat]
  rcases le_total (φ a) (φ b) with hab | hba
  · obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc (show (-1 / 2 : ℝ) ≤ b by
      dsimp [b]; linarith) hφ_cont.continuousOn ⟨hφ_a.le, hab⟩
    have hc_ball : (c : ℂ) ∈ ball (0 : ℂ) r :=
      hmem_ball_of_Icc ⟨by dsimp [a]; linarith [hc_mem.1], hc_mem.2⟩
    have hac_r : a = c := ofReal_inj.mp (hinj ha_ball hc_ball (by rw [hφ_cast, hφ_cast, hc_eq]))
    dsimp [a] at hac_r; linarith [hc_mem.1]
  · obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' (show a ≤ (-1 / 2 : ℝ) by
      dsimp [a]; linarith) hφ_cont.continuousOn ⟨hφ_b.le, hba⟩
    have hc_ball : (c : ℂ) ∈ ball (0 : ℂ) r :=
      hmem_ball_of_Icc ⟨hc_mem.1, by dsimp [b]; linarith [hc_mem.2]⟩
    have hcb_r : c = b := ofReal_inj.mp (hinj hc_ball hb_ball (by rw [hφ_cast, hφ_cast, hc_eq]))
    dsimp [b] at hcb_r; linarith [hc_mem.2]

/-- `example22FHat 0 0` is not injective on `Metric.ball 0 (65 / 100)`. -/
theorem not_injOn_example22FHat_zero_zero_sixtyFive :
    ¬ InjOn (example22FHat 0 0) (ball 0 (65 / 100)) :=
  not_injOn_example22FHat_zero_zero_of_one_half_lt (by norm_num)

/-- Exact radius of injectivity: the supremum of all radii `r > 0` on which
`z ↦ z * Complex.exp (2 * z)` (`example22FHat 0 0`) is injective on `Metric.ball 0 r` equals
`1 / 2`. -/
theorem radiusOfInjectivity_example22FHat_zero_zero :
    IsLUB {r : ℝ | 0 < r ∧ InjOn (example22FHat 0 0) (ball 0 r)} (1 / 2) :=
  IsGreatest.isLUB ⟨⟨by norm_num, injOn_example22FHat_zero_zero_half⟩,
    fun _ hr ↦ not_lt.mp fun hlt ↦ not_injOn_example22FHat_zero_zero_of_one_half_lt hlt hr.2⟩

end Example22

end Papers.arxiv_1711_00896
