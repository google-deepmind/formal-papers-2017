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

import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sense-Preserving Criterion, Real-Part Estimate, and Jacobian Bounds

Formalizes Theorems 2.3, 2.4, and 2.5 and the joint non-vacuity witness from Section 2 (`Main
Results`) of Rahim Kargar and Hesam Mahzoon, *"Notes on the starlike log--harmonic mappings of
order alpha"* (`arXiv:1711.00896v4`):

1. **Theorem 2.3** (`theorem_2_3_isLogHarmonic_and_isSensePreserving`,
   `theorem_2_3_sensePreserving`, `theorem_2_3_sensePreserving_zero`): sufficient coefficient
   criteria Eqs. (2.9)–(2.10) for log-harmonicity and sense-preservation on `Δ \ {0}` (and on
   all of `Δ` when `β = 0`), including the boundary case `‖β‖ = 1 / 2` with vanishing
   logarithmic-derivative coefficients.
2. **Theorem 2.4** (`theorem_2_4_re_div`): lower bound `Re(h(z)/g(z)) > 1 / (3 - 2α)` (Eq. (2.12))
   for `f ∈ S^*_{LH}(α)` with `α ∈ (1 / 2, 1)`, proved via the Miller–Mocanu differential
   subordination Lemma 1.1 (`miller_mocanu_re_pos`).
3. **Theorem 2.5** (`theorem_2_5_dilatation_ball`, `theorem_2_5_jacobian_bounds`): Schwarz-lemma
   dilatation disc estimates (Eq. (2.17)) and piecewise Jacobian lower and upper bounds across
   all `z ∈ Δ` (including `z = 0` for both `β = 0` and `β ≠ 0`).
4. **Joint non-vacuity witness** (`joint_witness_all_main_theorems`): the transcendental mapping
   with `α = 3 / 4`, `β = 1 / 4`, `h(z) = exp (z / 4)`, and `g(z) = exp (z / 8)` simultaneously
   satisfies all hypotheses and conclusions of Theorems 2.1–2.5.

## Source correspondence

Compiled source: `logharmonic_KM_.tex` (`arXiv:1711.00896v4`):
* Lines 285–324 (Theorem 2.3, Eqs. (2.9)–(2.10), `\label{sum hn beta<1}`, `\label{sum hn+gn<}`):
  `theorem_2_3_isLogHarmonic_and_isSensePreserving`, `theorem_2_3_sensePreserving`,
  `theorem_2_3_sensePreserving_zero`, `theorem_2_3_boundary_half_witness`.
* Lines 328–380 (Theorem 2.4, Eqs. (2.12)–(2.15), `\label{Re h/g}`, `\label{p(z)}`, `\label{phi}`,
  `\label{Q(rho)}`): `theorem_2_4_re_div`.
* Lines 383–431 (Theorem 2.5, Eqs. (2.16)–(2.17), `\label{varphi}`, `\label{|w(z)-gamma|}`):
  `theorem_2_5_dilatation_ball`, `theorem_2_5_dilatation_subordination`,
  `not_isSubordinate_spurious_factor`, `theorem_2_5_jacobian_bounds`.
* Combined witness: `joint_witness_all_main_theorems`.

## Formalization notes

Theorem statements 2.3–2.5 hold as stated (`theorem_2_3_isLogHarmonic_and_isSensePreserving`
handles the `h_n = g_n = 0`, `‖β‖ = 1 / 2` boundary case witnessed by
`theorem_2_3_boundary_half_witness`; `theorem_2_5_dilatation_subordination` and
`not_isSubordinate_spurious_factor` repair the spurious factor `z` on line 415). See
`README.md` (`## Formalization Notes`) for full details including Examples 2.1–2.2.
-/

public section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_1711_00896

/-! ### Theorem 2.3: Coefficient criterion for sense-preserving log-harmonic mappings -/

section Theorem23

private lemma norm_one_add_sub_le (β s : ℂ) :
    1 - ‖β‖ - ‖s‖ ≤ ‖1 + β + s‖ := by
  have h1 : (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
  have htri : ‖(1 : ℂ)‖ ≤ ‖1 + β + s‖ + (‖β‖ + ‖s‖) := by
    calc
      ‖(1 : ℂ)‖ = ‖(1 + β + s) + (-(β + s))‖ := by ring_nf
      _ ≤ ‖1 + β + s‖ + ‖-(β + s)‖ := norm_add_le _ _
      _ = ‖1 + β + s‖ + ‖β + s‖ := by rw [norm_neg]
      _ ≤ ‖1 + β + s‖ + (‖β‖ + ‖s‖) := by gcongr; exact norm_add_le _ _
  linarith

private lemma tsum_norm_mul_pow_le {c : ℕ → ℂ} (hc : Summable (fun n : ℕ ↦ ‖c (n + 1)‖))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ ‖c (n + 1)‖ * ‖z‖ ^ (n + 1)) ∧
      ∑' n : ℕ, ‖c (n + 1)‖ * ‖z‖ ^ (n + 1) ≤ ∑' n : ℕ, ‖c (n + 1)‖ := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hpow_le : ∀ n : ℕ, ‖z‖ ^ (n + 1) ≤ 1 := fun n ↦
    pow_le_one₀ (norm_nonneg z) hz_lt.le
  have hle : ∀ n : ℕ, ‖c (n + 1)‖ * ‖z‖ ^ (n + 1) ≤ ‖c (n + 1)‖ := fun n ↦
    mul_le_of_le_one_right (norm_nonneg _) (hpow_le n)
  have hsumm : Summable (fun n : ℕ ↦ ‖c (n + 1)‖ * ‖z‖ ^ (n + 1)) :=
    hc.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)) hle
  exact ⟨hsumm, hsumm.tsum_le_tsum hle hc⟩

private lemma norm_hasSum_le_tsum_norm {c : ℕ → ℂ} {s : ℂ} {z : ℂ}
    (hs : HasSum (fun n : ℕ ↦ c (n + 1) * z ^ (n + 1)) s)
    (hc : Summable (fun n : ℕ ↦ ‖c (n + 1)‖)) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖s‖ ≤ ∑' n : ℕ, ‖c (n + 1)‖ * ‖z‖ ^ (n + 1) := by
  have hsumm := (tsum_norm_mul_pow_le hc hz).1
  refine hs.norm_le_of_bounded hsumm.hasSum fun n ↦ ?_
  rw [norm_mul, norm_pow]

private lemma norm_hasSum_le_tsum_norm_full {c : ℕ → ℂ} {s : ℂ} {z : ℂ}
    (hs : HasSum (fun n : ℕ ↦ c (n + 1) * z ^ (n + 1)) s)
    (hc : Summable (fun n : ℕ ↦ ‖c (n + 1)‖)) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖s‖ ≤ ∑' n : ℕ, ‖c (n + 1)‖ :=
  (norm_hasSum_le_tsum_norm hs hc hz).trans (tsum_norm_mul_pow_le hc hz).2

private lemma hasDerivAt_logHarmonicRep_zero_of_beta_zero {h g : ℂ → ℂ}
    (hh : ContinuousAt h 0) (hg : ContinuousAt g 0) :
    HasDerivAt (logHarmonicRep 0 h g) (h 0 * conj (g 0)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope : slope (logHarmonicRep 0 h g) 0 =ᶠ[𝓝[≠] (0 : ℂ)] fun z ↦ h z * conj (g z) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz
    rw [slope_def_field, sub_zero, logHarmonicRep_zero, sub_zero, logHarmonicRep_apply]
    simp only [mul_zero, cpow_zero, mul_one]
    field_simp [hz0]
  have hlim : Tendsto (fun z : ℂ ↦ h z * conj (g z)) (𝓝[≠] 0) (𝓝 (h 0 * conj (g 0))) :=
    (hh.mul (continuous_conj.continuousAt.comp hg)).tendsto.mono_left nhdsWithin_le_nhds
  exact hlim.congr' hslope.symm

/-- Existence and sense-preservation criterion: under `-1 / 2 < β.re` and the series bounds
`∑ |h_n| < 1 - |β|` and `∑ (|h_n| + |g_n|) ≤ 1 - 2 * |β|` for `z h'/h` and `z g'/g` with
nonvanishing `h, g` on `Metric.ball 0 1`, `logHarmonicRep β h g` is log-harmonic and
sense-preserving on `Metric.ball 0 1 \ {0}`. -/
theorem theorem_2_3_isLogHarmonic_and_isSensePreserving {β : ℂ} (hβ : -1 / 2 < β.re)
    {h g : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hh0 : h 0 = 1) (hg0 : g 0 = 1)
    (hne : ∀ z ∈ ball (0 : ℂ) 1, h z ≠ 0 ∧ g z ≠ 0) (hc gc : ℕ → ℂ)
    (hh_sum : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ hc (n + 1) * z ^ (n + 1)) (z * deriv h z / h z))
    (hg_sum : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ gc (n + 1) * z ^ (n + 1)) (z * deriv g z / g z))
    (h_summ : Summable (fun n : ℕ ↦ ‖hc (n + 1)‖))
    (g_summ : Summable (fun n : ℕ ↦ ‖gc (n + 1)‖))
    (h1 : ∑' n : ℕ, ‖hc (n + 1)‖ < 1 - ‖β‖)
    (h2 : ∑' n : ℕ, (‖hc (n + 1)‖ + ‖gc (n + 1)‖) ≤ 1 - 2 * ‖β‖) :
    IsLogHarmonic (logHarmonicRep β h g) ∧
      IsSensePreservingOn (logHarmonicRep β h g) (ball 0 1 \ {0}) := by
  let w : ℂ → ℂ := fun z ↦ (conj β + z * deriv g z / g z) / (1 + β + z * deriv h z / h z)
  have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 + β + z * deriv h z / h z ≠ 0 := fun z hz ↦ by
    have hnorm := norm_hasSum_le_tsum_norm_full (hh_sum z hz) h_summ hz
    have hpos : 0 < ‖1 + β + z * deriv h z / h z‖ :=
      lt_of_lt_of_le (by linarith) (norm_one_add_sub_le β (z * deriv h z / h z))
    exact norm_pos_iff.mp hpos
  have hw_diff : DifferentiableOn ℂ w (ball 0 1) := by
    have hh' : DifferentiableOn ℂ (deriv h) (ball 0 1) := hh.deriv isOpen_ball
    have hg' : DifferentiableOn ℂ (deriv g) (ball 0 1) := hg.deriv isOpen_ball
    have hnum : DifferentiableOn ℂ (fun z ↦ conj β + z * deriv g z / g z) (ball 0 1) :=
      (differentiableOn_const _).add
        ((differentiableOn_id.mul hg').div hg fun z hz ↦ by
          by_cases hz0 : z = 0
          · subst hz0; simp [hg0]
          · exact (hne z hz).2)
    have hden : DifferentiableOn ℂ (fun z ↦ 1 + β + z * deriv h z / h z) (ball 0 1) :=
      (differentiableOn_const _).add
        ((differentiableOn_id.mul hh').div hh fun z hz ↦ by
          by_cases hz0 : z = 0
          · subst hz0; simp [hh0]
          · exact (hne z hz).1)
    exact hnum.div hden hden_ne
  have hw_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖w z‖ < 1 := fun z hz ↦ by
    have hden_pos : 0 < ‖1 + β + z * deriv h z / h z‖ := norm_pos_iff.mpr (hden_ne z hz)
    by_cases hzero : ∀ n : ℕ, hc (n + 1) = 0 ∧ gc (n + 1) = 0
    · have hh_eq0 : z * deriv h z / h z = 0 := by
        have hz0 : HasSum (fun n : ℕ ↦ hc (n + 1) * z ^ (n + 1)) 0 := by
          convert hasSum_zero with n
          simp [(hzero n).1]
        exact (hh_sum z hz).unique hz0
      have hg_eq0 : z * deriv g z / g z = 0 := by
        have hz0 : HasSum (fun n : ℕ ↦ gc (n + 1) * z ^ (n + 1)) 0 := by
          convert hasSum_zero with n
          simp [(hzero n).2]
        exact (hg_sum z hz).unique hz0
      have hw_eq : w z = conj β / (1 + β) := by
        simp only [w, hh_eq0, hg_eq0, add_zero]
      rw [hw_eq]
      exact (norm_conj_div_one_add_lt_one hβ).2
    · push Not at hzero
      obtain ⟨n₀, hn₀⟩ := hzero
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hpow_lt : ‖z‖ ^ (n₀ + 1) < 1 :=
        pow_lt_one₀ (norm_nonneg z) hz_lt (Nat.succ_ne_zero n₀)
      have hSh := norm_hasSum_le_tsum_norm (hh_sum z hz) h_summ hz
      have hSg := norm_hasSum_le_tsum_norm (hg_sum z hz) g_summ hz
      have hSh_summ := (tsum_norm_mul_pow_le h_summ hz).1
      have hSg_summ := (tsum_norm_mul_pow_le g_summ hz).1
      have hadd_summ : Summable (fun n : ℕ ↦ ‖hc (n + 1)‖ + ‖gc (n + 1)‖) :=
        h_summ.add g_summ
      have hstrict : ∑' n : ℕ, (‖hc (n + 1)‖ + ‖gc (n + 1)‖) * ‖z‖ ^ (n + 1) <
          ∑' n : ℕ, (‖hc (n + 1)‖ + ‖gc (n + 1)‖) := by
        refine Summable.tsum_lt_tsum_of_nonneg (i := n₀)
          (fun n ↦ mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
            (pow_nonneg (norm_nonneg _) _))
          (fun n ↦ mul_le_of_le_one_right (add_nonneg (norm_nonneg _) (norm_nonneg _))
            (pow_le_one₀ (norm_nonneg _) hz_lt.le)) ?_ hadd_summ
        have hpos_coeff : 0 < ‖hc (n₀ + 1)‖ + ‖gc (n₀ + 1)‖ := by
          by_cases hc0 : hc (n₀ + 1) = 0
          · have hg0' : gc (n₀ + 1) ≠ 0 := hn₀ hc0
            linarith [norm_nonneg (hc (n₀ + 1)), norm_pos_iff.mpr hg0']
          · linarith [norm_pos_iff.mpr hc0, norm_nonneg (gc (n₀ + 1))]
        exact mul_lt_of_lt_one_right hpos_coeff hpow_lt
      have hsum_eq : ∑' n : ℕ, ‖hc (n + 1)‖ * ‖z‖ ^ (n + 1) +
          ∑' n : ℕ, ‖gc (n + 1)‖ * ‖z‖ ^ (n + 1) =
          ∑' n : ℕ, (‖hc (n + 1)‖ + ‖gc (n + 1)‖) * ‖z‖ ^ (n + 1) := by
        rw [← hSh_summ.tsum_add hSg_summ]
        congr 1
        ext n
        ring
      have hnum_le : ‖conj β + z * deriv g z / g z‖ ≤
          ‖β‖ + ∑' n : ℕ, ‖gc (n + 1)‖ * ‖z‖ ^ (n + 1) := by
        calc
          ‖conj β + z * deriv g z / g z‖ ≤ ‖conj β‖ + ‖z * deriv g z / g z‖ :=
            norm_add_le _ _
          _ = ‖β‖ + ‖z * deriv g z / g z‖ := by rw [Complex.norm_conj]
          _ ≤ ‖β‖ + ∑' n : ℕ, ‖gc (n + 1)‖ * ‖z‖ ^ (n + 1) := by gcongr
      have hden_ge : 1 - ‖β‖ - ∑' n : ℕ, ‖hc (n + 1)‖ * ‖z‖ ^ (n + 1) ≤
          ‖1 + β + z * deriv h z / h z‖ := by
        have htri := norm_one_add_sub_le β (z * deriv h z / h z)
        linarith
      have hlt_num_den : ‖conj β + z * deriv g z / g z‖ < ‖1 + β + z * deriv h z / h z‖ := by
        linarith [hstrict, h2, hsum_eq]
      rw [show w z = (conj β + z * deriv g z / g z) / (1 + β + z * deriv h z / h z) from rfl,
        norm_div, div_lt_one hden_pos]
      exact hlt_num_den
  have hw_ub : IsUnitBallMap w := isUnitBallMap_iff.mpr ⟨hw_diff, hw_lt⟩
  have hpde : SatisfiesLogHarmonicEqOn (logHarmonicRep β h g) w (ball 0 1 \ {0}) := by
    rw [satisfiesLogHarmonicEqOn_iff]
    intro z hz
    have hz_ball : z ∈ ball (0 : ℂ) 1 := hz.1
    have hz0 : z ≠ 0 := hz.2
    have hh_at : DifferentiableAt ℂ h z := hh.differentiableAt (isOpen_ball.mem_nhds hz_ball)
    have hg_at : DifferentiableAt ℂ g z := hg.differentiableAt (isOpen_ball.mem_nhds hz_ball)
    have hfz : logHarmonicRep β h g z ≠ 0 :=
      (logHarmonicRep_ne_zero_iff β hz0).mpr (hne z hz_ball)
    refine ⟨differentiableAt_real_logHarmonicRep β hz0 hh_at hg_at, hfz, ?_⟩
    have h1_div := planarWirtingerDeriv_logHarmonicRep_div β hz0 hh_at hg_at
      (hne z hz_ball).1 (hne z hz_ball).2
    have h2_div := planarWirtingerDerivBar_logHarmonicRep_div β hz0 hh_at hg_at
      (hne z hz_ball).1 (hne z hz_ball).2
    have hconj := congrArg conj h2_div
    simp only [map_div₀, map_mul, map_add, conj_conj] at hconj
    have hmul_lhs : z * (conj (planarWirtingerDerivBar (logHarmonicRep β h g) z) /
        conj (logHarmonicRep β h g z)) = conj β + z * deriv g z / g z := by
      rw [mul_div_assoc', hconj]
    have hmul_rhs : z * (w z * (planarWirtingerDeriv (logHarmonicRep β h g) z /
        logHarmonicRep β h g z)) = conj β + z * deriv g z / g z := by
      have hmul2 : z * (planarWirtingerDeriv (logHarmonicRep β h g) z /
          logHarmonicRep β h g z) = 1 + β + z * deriv h z / h z := by
        rw [mul_div_assoc', h1_div]
      calc
        z * (w z * (planarWirtingerDeriv (logHarmonicRep β h g) z / logHarmonicRep β h g z))
            = w z * (z * (planarWirtingerDeriv (logHarmonicRep β h g) z /
                logHarmonicRep β h g z)) := by ring
        _ = w z * (1 + β + z * deriv h z / h z) := by rw [hmul2]
        _ = conj β + z * deriv g z / g z := div_mul_cancel₀ _ (hden_ne z hz_ball)
    exact mul_left_cancel₀ hz0 (hmul_lhs.trans hmul_rhs.symm)
  have hlog : IsLogHarmonic (logHarmonicRep β h g) := isLogHarmonic_iff.mpr ⟨w, hw_ub, hpde⟩
  have hsp : IsSensePreservingOn (logHarmonicRep β h g) (ball 0 1 \ {0}) := by
    rw [isSensePreservingOn_iff_complexJacobian_pos]
    intro z hz
    have hz_ball : z ∈ ball (0 : ℂ) 1 := hz.1
    have hz0 : z ≠ 0 := hz.2
    have hh_at : DifferentiableAt ℂ h z := hh.differentiableAt (isOpen_ball.mem_nhds hz_ball)
    have hg_at : DifferentiableAt ℂ g z := hg.differentiableAt (isOpen_ball.mem_nhds hz_ball)
    have hjac := complexJacobian_eq_mul_one_sub_norm_sq hpde hz
    have hf_z_ne : planarWirtingerDeriv (logHarmonicRep β h g) z ≠ 0 := by
      intro h0
      have hdiv := planarWirtingerDeriv_logHarmonicRep_div β hz0 hh_at hg_at
        (hne z hz_ball).1 (hne z hz_ball).2
      rw [h0, mul_zero, zero_div] at hdiv
      exact hden_ne z hz_ball hdiv.symm
    have hsq_pos : 0 < ‖planarWirtingerDeriv (logHarmonicRep β h g) z‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hf_z_ne)
    have hw_sq_pos : 0 < 1 - ‖w z‖ ^ 2 := by
      nlinarith [norm_nonneg (w z), hw_lt z hz_ball]
    rw [hjac]
    exact mul_pos hsq_pos hw_sq_pos
  exact ⟨hlog, hsp⟩

/-- Sense-preservation criterion for starlike log-harmonic mappings: if
`logHarmonicRep β h g ∈ S^*_{LH}(α)` (`-1 / 2 < β.re`) satisfies the logarithmic derivative
coefficient bounds `∑ |h_n| < 1 - |β|` and `∑ (|h_n| + |g_n|) ≤ 1 - 2 * |β|`, then
`logHarmonicRep β h g` is sense-preserving (and has strictly positive Jacobian) on `Δ \ {0}`. -/
theorem theorem_2_3_sensePreserving {α : ℝ} {β : ℂ} (hβ : -1 / 2 < β.re) {h g : ℂ → ℂ}
    (hf : IsStarlikeLogHarmonicOfOrder α (logHarmonicRep β h g))
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hh0 : h 0 = 1) (hg0 : g 0 = 1) (hc gc : ℕ → ℂ)
    (hh_sum : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ hc (n + 1) * z ^ (n + 1)) (z * deriv h z / h z))
    (hg_sum : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ gc (n + 1) * z ^ (n + 1)) (z * deriv g z / g z))
    (h_summ : Summable (fun n : ℕ ↦ ‖hc (n + 1)‖))
    (g_summ : Summable (fun n : ℕ ↦ ‖gc (n + 1)‖))
    (h1 : ∑' n : ℕ, ‖hc (n + 1)‖ < 1 - ‖β‖)
    (h2 : ∑' n : ℕ, (‖hc (n + 1)‖ + ‖gc (n + 1)‖) ≤ 1 - 2 * ‖β‖) :
    IsSensePreservingOn (logHarmonicRep β h g) (ball 0 1 \ {0}) ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ {0}, 0 < complexJacobian (logHarmonicRep β h g) z := by
  have hlog : IsLogHarmonic (logHarmonicRep β h g) :=
    (isStarlikeLogHarmonicOfOrder_iff.mp hf).2.2.1
  have hne : ∀ z ∈ ball (0 : ℂ) 1, h z ≠ 0 ∧ g z ≠ 0 :=
    isLogHarmonic_nonvanishing_factors hlog (by simp [hh0]) (by simp [hg0])
  have hsp := (theorem_2_3_isLogHarmonic_and_isSensePreserving hβ hh hg hh0 hg0 hne hc gc
    hh_sum hg_sum h_summ g_summ h1 h2).2
  exact ⟨hsp, isSensePreservingOn_iff_complexJacobian_pos.mp hsp⟩

/-- Full-disc sense-preservation when `β = 0`: under `∑ |h_n| < 1` and `∑ (|h_n| + |g_n|) ≤ 1`,
`logHarmonicRep 0 h g` is sense-preserving on the entire open unit disc `Metric.ball 0 1`
(including the origin). -/
theorem theorem_2_3_sensePreserving_zero {α : ℝ} {h g : ℂ → ℂ}
    (hf : IsStarlikeLogHarmonicOfOrder α (logHarmonicRep 0 h g))
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hh0 : h 0 = 1) (hg0 : g 0 = 1) (hc gc : ℕ → ℂ)
    (hh_sum : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ hc (n + 1) * z ^ (n + 1)) (z * deriv h z / h z))
    (hg_sum : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ gc (n + 1) * z ^ (n + 1)) (z * deriv g z / g z))
    (h_summ : Summable (fun n : ℕ ↦ ‖hc (n + 1)‖))
    (g_summ : Summable (fun n : ℕ ↦ ‖gc (n + 1)‖))
    (h1 : ∑' n : ℕ, ‖hc (n + 1)‖ < 1)
    (h2 : ∑' n : ℕ, (‖hc (n + 1)‖ + ‖gc (n + 1)‖) ≤ 1) :
    IsSensePreservingOn (logHarmonicRep 0 h g) (ball 0 1) := by
  have hβ0 : (-1 / 2 : ℝ) < (0 : ℂ).re := by norm_num
  have h1' : ∑' n : ℕ, ‖hc (n + 1)‖ < 1 - ‖(0 : ℂ)‖ := by simpa using h1
  have h2' : ∑' n : ℕ, (‖hc (n + 1)‖ + ‖gc (n + 1)‖) ≤ 1 - 2 * ‖(0 : ℂ)‖ := by simpa using h2
  have hsp_punct := (theorem_2_3_sensePreserving hβ0 hf hh hg hh0 hg0 hc gc
    hh_sum hg_sum h_summ g_summ h1' h2').1
  rw [isSensePreservingOn_iff]
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hderiv := hasDerivAt_logHarmonicRep_zero_of_beta_zero
      (hh.differentiableAt (isOpen_ball.mem_nhds h0_mem)).continuousAt
      (hg.differentiableAt (isOpen_ball.mem_nhds h0_mem)).continuousAt
    rw [planarWirtingerDerivBar_of_hasDerivAt hderiv, planarWirtingerDeriv_of_hasDerivAt hderiv,
      hh0, hg0, map_one, mul_one, norm_zero, norm_one]
    exact zero_lt_one
  · exact (isSensePreservingOn_iff.mp hsp_punct) z ⟨hz, hz0⟩

/-- Boundary witness at `β = I / 2`, `h ≡ 1`, `g ≡ 1`: all coefficient hypotheses hold
(giving sense-preservation on `ball 0 1 \ {0}`), while the naive upper ratio
`(‖β‖ + ∑ ‖g_n‖) / (1 - ‖β‖ - ∑ ‖h_n‖)` equals `1` rather than being strictly less than `1`. -/
theorem theorem_2_3_boundary_half_witness :
    let β : ℂ := I / 2
    let hc : ℕ → ℂ := fun _ ↦ 0
    let gc : ℕ → ℂ := fun _ ↦ 0;
    -1 / 2 < β.re ∧ ∑' n : ℕ, ‖hc (n + 1)‖ < 1 - ‖β‖ ∧
      ∑' n : ℕ, (‖hc (n + 1)‖ + ‖gc (n + 1)‖) ≤ 1 - 2 * ‖β‖ ∧
      ¬ ((‖β‖ + (∑' n : ℕ, ‖gc (n + 1)‖)) / (1 - ‖β‖ - (∑' n : ℕ, ‖hc (n + 1)‖)) < 1) ∧
      IsSensePreservingOn (logHarmonicRep β (fun _ ↦ 1) (fun _ ↦ 1)) (ball 0 1 \ {0}) := by
  dsimp only
  let β : ℂ := I / 2
  let hc : ℕ → ℂ := fun _ ↦ 0
  let gc : ℕ → ℂ := fun _ ↦ 0
  have hβ_re : -1 / 2 < β.re := by simp [β]; norm_num
  have h01 : ∑' n : ℕ, ‖hc (n + 1)‖ = 0 := by simp [hc]
  have h03 : ∑' n : ℕ, (‖hc (n + 1)‖ + ‖gc (n + 1)‖) = 0 := by simp [hc, gc]
  have hsp := (theorem_2_3_isLogHarmonic_and_isSensePreserving hβ_re
    (differentiableOn_const 1) (differentiableOn_const 1) rfl rfl
    (fun _ _ ↦ ⟨one_ne_zero, one_ne_zero⟩)
    hc gc (fun z _ ↦ by simp [hc, deriv_const])
    (fun z _ ↦ by simp [gc, deriv_const])
    (by simp [hc]) (by simp [gc])
    (by simp [β]; linarith [h01]) (by simp [β]; linarith [h03])).2
  refine ⟨hβ_re, by simp; norm_num, by simp, by simp; norm_num, hsp⟩

end Theorem23

/-! ### Theorem 2.4: Lower bound on `Re(h(z) / g(z))` for `α ∈ (1 / 2, 1)` -/

section Theorem24

/-- Real-part lower bound on `h / g`: if `1 / 2 < α < 1`, `-1 / 2 < β.re`, and
`f = logHarmonicRep β h g ∈ S^*_{LH}(α)` with `h, g` holomorphic on `Metric.ball 0 1` and
`h 0 = g 0 = 1`, then `1 / (3 - 2 * α) < (h z / g z).re` for all `z ∈ Metric.ball 0 1`. -/
theorem theorem_2_4_re_div {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1) {β : ℂ} (hβ : -1 / 2 < β.re)
    {h g : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hh0 : h 0 = 1) (hg0 : g 0 = 1)
    (hf : IsStarlikeLogHarmonicOfOrder α (logHarmonicRep β h g)) :
    ∀ z ∈ ball (0 : ℂ) 1, 1 / (3 - 2 * α) < (h z / g z).re := by
  have hα0 : 0 ≤ α := by linarith
  have hlog : IsLogHarmonic (logHarmonicRep β h g) :=
    (isStarlikeLogHarmonicOfOrder_iff.mp hf).2.2.1
  have hne : ∀ z ∈ ball (0 : ℂ) 1, h z ≠ 0 ∧ g z ≠ 0 :=
    isLogHarmonic_nonvanishing_factors hlog (by simp [hh0]) (by simp [hg0])
  have hstar : ∀ z ∈ ball (0 : ℂ) 1, α < 1 + (z * deriv h z / h z - z * deriv g z / g z).re :=
    (isStarlikeLogHarmonicOfOrder_logHarmonicRep_iff hα0 hα2 hβ hh hg hh0 hg0 hlog).mp hf
  let μ : ℝ := 1 / (3 - 2 * α)
  have hden_pos : 0 < 3 - 2 * α := by linarith
  have hμ_gt : 1 / 2 < μ := by
    dsimp only [μ]
    rw [div_lt_div_iff₀ (by norm_num) hden_pos]
    linarith
  have hμ_lt : μ < 1 := by
    dsimp only [μ]
    rw [div_lt_one hden_pos]
    linarith
  have hμ_pos : 0 < μ := by linarith
  have h1μ_pos : 0 < 1 - μ := by linarith
  have hα_eq : α = (3 * μ - 1) / (2 * μ) := by
    have hμ_inv : (3 - 2 * α) * μ = 1 := by
      simp only [μ, one_div]
      exact mul_inv_cancel₀ hden_pos.ne'
    have h2μ_ne : 2 * μ ≠ 0 := (mul_pos two_pos hμ_pos).ne'
    rw [eq_div_iff h2μ_ne]
    linarith
  let p : ℂ → ℂ := fun z ↦ ((1 - μ : ℝ) : ℂ)⁻¹ * (h z / g z - (μ : ℂ))
  have hp_diff : DifferentiableOn ℂ p (ball 0 1) := by
    have hdiv : DifferentiableOn ℂ (fun z ↦ h z / g z) (ball 0 1) :=
      hh.div hg fun z hz ↦ (hne z hz).2
    exact (differentiableOn_const _).mul (hdiv.sub (differentiableOn_const _))
  have hp0 : p 0 = 1 := by
    have h1μ_c : ((1 - μ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1μ_pos.ne'
    simp only [p, hh0, hg0, div_one]
    rw [← Complex.ofReal_one, ← ofReal_sub, inv_mul_cancel₀ h1μ_c]
    simp
  let Ξ : Set ℂ := {w : ℂ | α < w.re}
  let ψ : ℂ → ℂ → ℂ → ℂ :=
    fun x y _ ↦ 1 + ((1 - μ : ℝ) : ℂ) * y / ((μ : ℂ) + ((1 - μ : ℝ) : ℂ) * x)
  have hadm : ∀ ρ σ : ℝ, σ ≤ -‖(1 : ℂ) - (ρ : ℂ) * I‖ ^ 2 / (2 * (1 : ℂ).re) →
      ∀ z ∈ ball (0 : ℂ) 1, ψ ((ρ : ℂ) * I) (σ : ℂ) z ∉ Ξ := by
    intro ρ σ hσ z _ hmem
    have hmem' : α < (ψ ((ρ : ℂ) * I) (σ : ℂ) z).re := hmem
    let d : ℂ := (μ : ℂ) + ((1 - μ : ℝ) : ℂ) * ((ρ : ℂ) * I)
    have hd_re : d.re = μ := by simp [d]
    have hd_im : d.im = (1 - μ) * ρ := by simp [d]
    have hd_ns : normSq d = μ ^ 2 + (1 - μ) ^ 2 * ρ ^ 2 := by
      rw [normSq_apply, hd_re, hd_im]
      ring
    have hd_ns_pos : 0 < normSq d := by
      rw [hd_ns]
      positivity
    have hd_ne : d ≠ 0 := fun h0 ↦ by
      have hre := congrArg re h0
      rw [hd_re, zero_re] at hre
      linarith
    have hre_div : (((1 - μ : ℝ) : ℂ) * (σ : ℂ) / d).re =
        (1 - μ) * σ * μ / normSq d := by
      have hconj : (((1 - μ : ℝ) : ℂ) * (σ : ℂ) / d) =
          ((((1 - μ) * σ : ℝ) : ℂ) * conj d) / (normSq d : ℂ) := by
        rw [div_eq_div_iff hd_ne (ofReal_ne_zero.mpr hd_ns_pos.ne'), ← mul_conj d]
        push_cast
        ring
      rw [hconj, div_ofReal_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        conj_re, hd_re]
    have hψ_re : (ψ ((ρ : ℂ) * I) (σ : ℂ) z).re = 1 + (1 - μ) * σ * μ / normSq d := by
      change (1 + ((1 - μ : ℝ) : ℂ) * (σ : ℂ) / d).re = _
      rw [add_re, one_re, hre_div]
    have hns_bound : ‖(1 : ℂ) - (ρ : ℂ) * I‖ ^ 2 = 1 + ρ ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp
      ring
    have hσ' : σ ≤ -(1 + ρ ^ 2) / 2 := by
      simpa [hns_bound] using hσ
    have hle_α : 1 + (1 - μ) * σ * μ / normSq d ≤ α := by
      rw [← sub_nonpos, hα_eq]
      have hnum_le : (1 - μ) * σ * μ ≤ -(1 - μ) * μ * (1 + ρ ^ 2) / 2 := by
        nlinarith [mul_pos h1μ_pos hμ_pos]
      have hdiff_eq : 1 + (1 - μ) * σ * μ / normSq d - (3 * μ - 1) / (2 * μ) =
          ((1 - μ) * σ * μ + (1 - μ) / (2 * μ) * normSq d) / normSq d := by
        field_simp [hd_ns_pos.ne', hμ_pos.ne']
        ring
      rw [hdiff_eq]
      refine div_nonpos_of_nonpos_of_nonneg ?_ hd_ns_pos.le
      have hbound : 2 * μ * ((1 - μ) * σ * μ + (1 - μ) / (2 * μ) * normSq d) ≤
          -(1 - μ) * (2 * μ - 1) * ρ ^ 2 := by
        have h1 : 2 * μ * ((1 - μ) * σ * μ + (1 - μ) / (2 * μ) * normSq d) ≤
            2 * μ * (-(1 - μ) * μ * (1 + ρ ^ 2) / 2 + (1 - μ) / (2 * μ) * normSq d) := by
          gcongr
        have h2 : 2 * μ * (-(1 - μ) * μ * (1 + ρ ^ 2) / 2 + (1 - μ) / (2 * μ) * normSq d) =
            -(1 - μ) * (2 * μ - 1) * ρ ^ 2 := by
          rw [hd_ns]
          field_simp [hμ_pos.ne']
          ring
        linarith
      have hnonpos : -(1 - μ) * (2 * μ - 1) * ρ ^ 2 ≤ 0 := by
        have hsq : 0 ≤ (1 - μ) * (2 * μ - 1) * ρ ^ 2 :=
          mul_nonneg (mul_nonneg h1μ_pos.le (by linarith)) (sq_nonneg ρ)
        linarith
      nlinarith
    linarith
  have hψ_mem : ∀ z ∈ ball (0 : ℂ) 1, ψ (p z) (z * deriv p z) z ∈ Ξ := fun z hz ↦ by
    have hz_nhds : ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds hz
    have hh_at : DifferentiableAt ℂ h z := hh.differentiableAt hz_nhds
    have hg_at : DifferentiableAt ℂ g z := hg.differentiableAt hz_nhds
    have hhz : h z ≠ 0 := (hne z hz).1
    have hgz : g z ≠ 0 := (hne z hz).2
    have h1μ_c : ((1 - μ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1μ_pos.ne'
    have hlin : (μ : ℂ) + ((1 - μ : ℝ) : ℂ) * p z = h z / g z := by
      dsimp only [p]
      rw [← mul_assoc, mul_inv_cancel₀ h1μ_c, one_mul]
      ring
    have hderiv_div : HasDerivAt (fun w ↦ h w / g w)
        ((deriv h z * g z - h z * deriv g z) / g z ^ 2) z :=
      hh_at.hasDerivAt.div hg_at.hasDerivAt hgz
    have hderiv_p : deriv p z =
        ((1 - μ : ℝ) : ℂ)⁻¹ * ((deriv h z * g z - h z * deriv g z) / g z ^ 2) := by
      have hp_at : HasDerivAt p
          (((1 - μ : ℝ) : ℂ)⁻¹ * ((deriv h z * g z - h z * deriv g z) / g z ^ 2)) z :=
        (hderiv_div.sub_const (μ : ℂ)).const_mul _
      exact hp_at.deriv
    have hψ_eq : ψ (p z) (z * deriv p z) z = 1 + z * deriv h z / h z - z * deriv g z / g z := by
      dsimp only [ψ]
      rw [hlin, hderiv_p]
      have hhg_ne : h z / g z ≠ 0 := div_ne_zero hhz hgz
      field_simp [h1μ_c, hhz, hgz, hhg_ne]
      ring
    change α < (ψ (p z) (z * deriv p z) z).re
    rw [hψ_eq, sub_eq_add_neg, add_assoc, add_re, one_re, ← sub_eq_add_neg]
    exact hstar z hz
  have hp_pos : ∀ z ∈ ball (0 : ℂ) 1, 0 < (p z).re :=
    miller_mocanu_re_pos (by norm_num) hadm hp_diff hp0 hψ_mem
  intro z hz
  have h1μ_c : ((1 - μ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1μ_pos.ne'
  have hlin : h z / g z = (μ : ℂ) + ((1 - μ : ℝ) : ℂ) * p z := by
    dsimp only [p]
    rw [← mul_assoc, mul_inv_cancel₀ h1μ_c, one_mul]
    ring
  have hre : (h z / g z).re = μ + (1 - μ) * (p z).re := by
    rw [hlin, add_re, ofReal_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [hre]
  have hmul : 0 < (1 - μ) * (p z).re := mul_pos h1μ_pos (hp_pos z hz)
  dsimp only [μ] at hmul ⊢
  linarith

end Theorem24

/-! ### Theorem 2.5: Dilatation disc bound and Jacobian estimates -/

section Theorem25

private lemma normSq_mobius_diff (a b : ℂ) :
    normSq (1 - conj a * b) - normSq (b - a) = (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
  rw [← normSq_eq_norm_sq a, ← normSq_eq_norm_sq b]
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, one_re, one_im, conj_re, conj_im]
  ring

private lemma normSq_dilatation_disc_identity (γ w : ℂ) (r : ℝ) :
    normSq (((1 - ‖γ‖ ^ 2 * r ^ 2 : ℝ) : ℂ) * w - γ * ((1 - r ^ 2 : ℝ) : ℂ)) -
        r ^ 2 * (1 - ‖γ‖ ^ 2) ^ 2 =
      (1 - ‖γ‖ ^ 2 * r ^ 2) * (normSq (w - γ) - r ^ 2 * normSq (1 - conj γ * w)) := by
  rw [← normSq_eq_norm_sq γ]
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im,
    one_re, one_im]
  ring

private lemma fderiv_logHarmonicRep_zero_of_ne_zero {β : ℂ} (hβ : β ≠ 0) {h g : ℂ → ℂ}
    (hh : ContinuousAt h 0) (hg : ContinuousAt g 0) (hh0 : h 0 ≠ 0) (hg0 : g 0 ≠ 0) :
    fderiv ℝ (logHarmonicRep β h g) 0 = 0 := by
  by_cases hre : 0 < β.re
  · have hlittleO : (logHarmonicRep β h g) =o[𝓝 (0 : ℂ)] id := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hexp_pos : 0 < 2 * β.re := by linarith
      have hrpow : Tendsto (fun z : ℂ ↦ ‖z‖ ^ (2 * β.re) * (‖h z‖ * ‖g z‖)) (𝓝 0) (𝓝 0) := by
        have ht0 : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝 (0 : ℂ)) (𝓝 0) := by
          simpa using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto
        have hpow : ContinuousAt (fun t : ℝ ↦ t ^ (2 * β.re)) 0 :=
          Real.continuousAt_rpow_const 0 (2 * β.re) (Or.inr hexp_pos.le)
        have hcomp : Tendsto (fun z : ℂ ↦ ‖z‖ ^ (2 * β.re)) (𝓝 0) (𝓝 0) := by
          simpa [Function.comp_def, Real.zero_rpow hexp_pos.ne'] using hpow.tendsto.comp ht0
        have hhg : Tendsto (fun z : ℂ ↦ ‖h z‖ * ‖g z‖) (𝓝 0) (𝓝 (‖h 0‖ * ‖g 0‖)) :=
          (hh.norm.mul hg.norm).tendsto
        simpa using hcomp.mul hhg
      filter_upwards [hrpow.eventually (Iic_mem_nhds hc)] with z hz_bd
      by_cases hz0 : z = 0
      · simp [hz0]
      · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hnorm_cpow : ‖((‖z‖ : ℂ) ^ (2 * β))‖ = ‖z‖ ^ (2 * β.re) := by
          rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hz_pos.ne'), Complex.norm_exp]
          have hlog : Complex.log (‖z‖ : ℂ) = ((Real.log ‖z‖ : ℝ) : ℂ) :=
            (Complex.ofReal_log (norm_nonneg z)).symm
          rw [hlog, Real.rpow_def_of_pos hz_pos]
          congr 1
          simp [mul_comm]
        have hnorm_f : ‖logHarmonicRep β h g z‖ =
            (‖z‖ ^ (2 * β.re) * (‖h z‖ * ‖g z‖)) * ‖z‖ := by
          rw [logHarmonicRep_apply, norm_mul, norm_mul, norm_mul, hnorm_cpow, Complex.norm_conj]
          ring
        rw [hnorm_f, id_eq]
        exact mul_le_mul_of_nonneg_right hz_bd (norm_nonneg z)
    have hzero : (fun z : ℂ ↦ logHarmonicRep β h g (0 + z) - logHarmonicRep β h g 0 -
        (0 : ℂ →L[ℝ] ℂ) z) = logHarmonicRep β h g := by
      ext z
      simp
    have hfd : HasFDerivAt (logHarmonicRep β h g) (0 : ℂ →L[ℝ] ℂ) 0 := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, hzero]
      exact hlittleO
    exact hfd.fderiv
  · have hndiff : ¬ DifferentiableAt ℝ (logHarmonicRep β h g) 0 := by
      intro hd
      set L := fderiv ℝ (logHarmonicRep β h g) 0
      let i : ℝ → ℂ := fun t ↦ (t : ℂ)
      have h0 : i 0 = (0 : ℂ) := Complex.ofReal_zero
      have hline : HasDerivAt i (1 : ℂ) 0 := by
        simpa [i] using (hasDerivAt_id (0 : ℝ)).ofReal_comp
      have hcomp : HasDerivAt ((logHarmonicRep β h g) ∘ i) (L 1) 0 :=
        HasFDerivAt.comp_hasDerivAt 0 (h0.symm ▸ hd.hasFDerivAt) hline
      have hslope : Tendsto (fun t : ℝ ↦ (t : ℝ)⁻¹ • logHarmonicRep β h g (t : ℂ))
          (𝓝[>] 0) (𝓝 (L 1)) := by
        have hs := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
          (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi (0 : ℝ)) fun _ ht ↦ ne_of_gt ht)
        exact hs.congr fun t ↦ by simp [slope_def_module, i]
      have hfactor : Tendsto (fun t : ℝ ↦ h (t : ℂ) * conj (g (t : ℂ)))
          (𝓝[>] 0) (𝓝 (h 0 * conj (g 0))) := by
        have hof : ContinuousAt i 0 := Complex.continuous_ofReal.continuousAt
        have hh_r : ContinuousAt (h ∘ i) 0 := ContinuousAt.comp (h0.symm ▸ hh) hof
        have hg_r0 : ContinuousAt (g ∘ i) 0 := ContinuousAt.comp (h0.symm ▸ hg) hof
        have hg_r : ContinuousAt (fun t : ℝ ↦ conj ((g ∘ i) t)) 0 :=
          (continuous_conj.continuousAt (x := (g ∘ i) 0)).comp hg_r0
        exact (hh_r.mul hg_r).tendsto.mono_left nhdsWithin_le_nhds
      have hA_ne : h 0 * conj (g 0) ≠ 0 :=
        mul_ne_zero hh0 ((map_ne_zero (starRingEnd ℂ)).mpr hg0)
      have hcpow_lim : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (2 * β)) (𝓝[>] 0)
          (𝓝 (L 1 / (h 0 * conj (g 0)))) := by
        have hdiv := hslope.div hfactor hA_ne
        refine hdiv.congr' ?_
        filter_upwards [self_mem_nhdsWithin, hfactor.eventually_ne hA_ne] with t ht hfac_ne
        have ht_pos : (0 : ℝ) < t := ht
        have htc_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht_pos.ne'
        dsimp only [Pi.div_apply]
        rw [Complex.real_smul, ofReal_inv, logHarmonicRep_apply, Complex.norm_real,
          Real.norm_of_nonneg ht_pos.le]
        have hcalc : (t : ℂ)⁻¹ * ((t : ℂ) * ((t : ℂ) ^ (2 * β)) * h (t : ℂ) *
            conj (g (t : ℂ))) / (h (t : ℂ) * conj (g (t : ℂ))) = (t : ℂ) ^ (2 * β) := by
          field_simp [htc_ne, hfac_ne]
          rw [div_self hfac_ne]
        exact hcalc
      by_cases hre_lt : β.re < 0
      · have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖(t : ℂ) ^ (2 * β)‖) (𝓝[>] 0)
            (𝓝 ‖L 1 / (h 0 * conj (g 0))‖) :=
          continuous_norm.continuousAt.tendsto.comp hcpow_lim
        have hexp_pos : 0 < -2 * β.re := by linarith
        have hrpow0 : Tendsto (fun t : ℝ ↦ t ^ (-2 * β.re)) (𝓝[>] 0) (𝓝 0) := by
          have hc := (Real.continuousAt_rpow_const 0 (-2 * β.re) (Or.inr hexp_pos.le)).tendsto
          rw [Real.zero_rpow hexp_pos.ne'] at hc
          exact hc.mono_left nhdsWithin_le_nhds
        have hprod0 : Tendsto (fun t : ℝ ↦ ‖(t : ℂ) ^ (2 * β)‖ * t ^ (-2 * β.re))
            (𝓝[>] 0) (𝓝 (‖L 1 / (h 0 * conj (g 0))‖ * 0)) := hnorm_lim.mul hrpow0
        have hprod1 : Tendsto (fun t : ℝ ↦ ‖(t : ℂ) ^ (2 * β)‖ * t ^ (-2 * β.re))
            (𝓝[>] 0) (𝓝 1) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht_pos : (0 : ℝ) < t := ht
          have hnorm_t : ‖(t : ℂ) ^ (2 * β)‖ = t ^ (2 * β.re) := by
            rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht_pos.ne'), Complex.norm_exp]
            have hlog : Complex.log (t : ℂ) = ((Real.log t : ℝ) : ℂ) :=
              (Complex.ofReal_log ht_pos.le).symm
            rw [hlog, Real.rpow_def_of_pos ht_pos]
            congr 1
            simp [mul_comm]
          rw [hnorm_t, ← Real.rpow_add ht_pos, show 2 * β.re + -2 * β.re = 0 by ring,
            Real.rpow_zero]
        have h01 := tendsto_nhds_unique hprod1 hprod0
        norm_num at h01
      · have hre_eq : β.re = 0 := le_antisymm (not_lt.mp hre) (not_lt.mp hre_lt)
        have him_ne : β.im ≠ 0 := fun him ↦ hβ (Complex.ext hre_eq him)
        let b : ℝ := 2 * β.im
        have hb_ne : b ≠ 0 := by simp [b, him_ne]
        have h2β : 2 * β = (b : ℂ) * I := Complex.ext (by simp [hre_eq]) (by simp [b])
        let sgn : ℤ := if 0 < b then 1 else -1
        have hsgn_eq : b / |b| = (sgn : ℝ) := by
          by_cases hb0 : 0 < b
          · simp [sgn, hb0, abs_of_pos hb0, div_self hb0.ne']
          · have hb_neg : b < 0 := lt_of_le_of_ne (not_lt.mp hb0) hb_ne
            simp [sgn, hb0, abs_of_neg hb_neg, div_neg, div_self hb_neg.ne]
        let wseq : ℝ → ℕ → ℝ :=
          fun c k ↦ Real.exp (-(((k : ℝ) * (2 * Real.pi) + c) / |b|))
        have hw_tendsto (c : ℝ) : Tendsto (wseq c) atTop (𝓝[>] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall fun k ↦ Real.exp_pos _⟩
          have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) * (2 * Real.pi / |b|)) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_mul_const
              (div_pos Real.two_pi_pos (abs_pos.mpr hb_ne))
          have h2 :=
            tendsto_neg_atTop_atBot.comp (h1.atTop_add (tendsto_const_nhds (x := c / |b|)))
          refine Real.tendsto_exp_atBot.comp (h2.congr fun k ↦ ?_)
          simp only [Function.comp_apply]
          ring
        have hw_val (c : ℝ) (k : ℕ) :
            (wseq c k : ℂ) ^ (2 * β) = Complex.exp (-(sgn : ℂ) * ((c : ℂ) * I)) := by
          have hw_pos : 0 < wseq c k := Real.exp_pos _
          rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hw_pos.ne')]
          have hlog : Complex.log (wseq c k : ℂ) =
              ((-(((k : ℝ) * (2 * Real.pi) + c) / |b|) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_log hw_pos.le, Real.log_exp]
          have hr : -(((k : ℝ) * (2 * Real.pi) + c) / |b|) * b =
              (-(sgn * (k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) + (-(sgn : ℝ)) * c := by
            rw [show -(((k : ℝ) * (2 * Real.pi) + c) / |b|) * b =
                (-(k : ℝ) * (2 * Real.pi) - c) * (b / |b|) by ring, hsgn_eq]
            push_cast
            ring
          have harg : Complex.log (wseq c k : ℂ) * (2 * β) =
              ((-(sgn * (k : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * I) +
                -(sgn : ℂ) * ((c : ℂ) * I) := by
            rw [hlog, h2β]
            calc
              ((-(((k : ℝ) * (2 * Real.pi) + c) / |b|) : ℝ) : ℂ) * ((b : ℂ) * I)
                  = (((-(((k : ℝ) * (2 * Real.pi) + c) / |b|) * b : ℝ)) : ℂ) * I := by
                      push_cast; ring
              _ = (((-(sgn * (k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) +
                      (-(sgn : ℝ)) * c : ℝ) : ℂ) * I := by rw [hr]
              _ = ((-(sgn * (k : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * I) +
                    -(sgn : ℂ) * ((c : ℂ) * I) := by push_cast; ring
          rw [harg, Complex.exp_add, exp_int_mul_two_pi_mul_I, one_mul]
        have hu_val : ∀ k : ℕ, (wseq 0 k : ℂ) ^ (2 * β) = 1 := fun k ↦ by
          simp [hw_val 0 k]
        have hv_val : ∀ k : ℕ, (wseq Real.pi k : ℂ) ^ (2 * β) = -1 := fun k ↦ by
          rw [hw_val Real.pi k]
          by_cases hb0 : 0 < b
          · simp [sgn, hb0, Complex.exp_neg, exp_pi_mul_I]
          · simp [sgn, hb0, exp_pi_mul_I]
        have hl1 : L 1 / (h 0 * conj (g 0)) = 1 :=
          tendsto_nhds_unique (hcpow_lim.comp (hw_tendsto 0))
            (tendsto_const_nhds.congr fun k ↦ (hu_val k).symm)
        have hl2 : L 1 / (h 0 * conj (g 0)) = -1 :=
          tendsto_nhds_unique (hcpow_lim.comp (hw_tendsto Real.pi))
            (tendsto_const_nhds.congr fun k ↦ (hv_val k).symm)
        have h1neg1 : (1 : ℂ) = -1 := hl1.symm.trans hl2
        norm_num at h1neg1
    exact fderiv_zero_of_not_differentiableAt hndiff

/-- Dilatation Schwarz-Pick disc estimates: for a log-harmonic representation `logHarmonicRep β h g`
(`-1 / 2 < β.re`, `h 0 ≠ 0`, `g 0 ≠ 0`) with dilatation `w ∈ IsUnitBallMap` and
`γ = conj β / (1 + β)`, for all `z ∈ Metric.ball 0 1`: `‖w z - γ‖ ≤ ‖z‖ * ‖1 - conj γ * w z‖`
and
`‖w z - γ * (1 - ‖z‖^2) / (1 - ‖γ‖^2 * ‖z‖^2)‖ ≤ (1 - ‖γ‖^2) * ‖z‖ / (1 - ‖γ‖^2 * ‖z‖^2)`. -/
theorem theorem_2_5_dilatation_ball {β : ℂ} (hβ : -1 / 2 < β.re) {h g w : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hh0 : h 0 ≠ 0) (hg0 : g 0 ≠ 0) (hw : IsUnitBallMap w)
    (hpde : SatisfiesLogHarmonicEqOn (logHarmonicRep β h g) w (ball 0 1 \ {0})) :
    let γ : ℂ := conj β / (1 + β)
    (∀ z ∈ ball (0 : ℂ) 1, ‖w z - γ‖ ≤ ‖z‖ * ‖1 - conj γ * w z‖) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        ‖w z - γ * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / ((1 - ‖γ‖ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ)‖ ≤
          (1 - ‖γ‖ ^ 2) * ‖z‖ / (1 - ‖γ‖ ^ 2 * ‖z‖ ^ 2) := by
  dsimp only
  set γ : ℂ := conj β / (1 + β)
  have hγ_lt : ‖γ‖ < 1 := (norm_conj_div_one_add_lt_one hβ).2
  have hw_cont : ContinuousAt w 0 :=
    hw.differentiableOn.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hw0 : w 0 = γ :=
    dilatation_at_zero_of_isLogHarmonic one_pos hβ hh hg hh0 hg0 hw_cont hpde
  have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 - conj γ * w z ≠ 0 := fun z hz ↦ by
    have hnorm : ‖conj γ * w z‖ < 1 := by
      calc
        ‖conj γ * w z‖ = ‖γ‖ * ‖w z‖ := by rw [norm_mul, Complex.norm_conj]
        _ ≤ ‖γ‖ * 1 := by gcongr; exact (hw.norm_lt_one hz).le
        _ < 1 := by linarith
    exact sub_ne_zero.mpr (fun h1 ↦ by linarith [h1 ▸ hnorm, norm_one (α := ℂ)])
  let φ : ℂ → ℂ := fun z ↦ (w z - γ) / (1 - conj γ * w z)
  have hφ_diff : DifferentiableOn ℂ φ (ball 0 1) :=
    (hw.differentiableOn.sub (differentiableOn_const γ)).div
      ((differentiableOn_const 1).sub ((differentiableOn_const (conj γ)).mul hw.differentiableOn))
      hden_ne
  have hφ_maps : MapsTo φ (ball 0 1) (closedBall 0 1) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    have hdiff := normSq_mobius_diff γ (w z)
    have h1 : 0 < 1 - ‖γ‖ ^ 2 := by nlinarith [norm_nonneg γ]
    have h2 : 0 < 1 - ‖w z‖ ^ 2 := by
      have hwz := hw.norm_lt_one hz
      nlinarith [norm_nonneg (w z)]
    have hpos : 0 < (1 - ‖γ‖ ^ 2) * (1 - ‖w z‖ ^ 2) := mul_pos h1 h2
    have hsq : ‖w z - γ‖ ^ 2 < ‖1 - conj γ * w z‖ ^ 2 := by
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
      linarith
    have hlt : ‖w z - γ‖ < ‖1 - conj γ * w z‖ :=
      (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [show φ z = (w z - γ) / (1 - conj γ * w z) from rfl, norm_div]
    exact (div_le_one (norm_pos_iff.mpr (hden_ne z hz))).mpr hlt.le
  have hφ0 : φ 0 = 0 := by simp [φ, hw0]
  have hschwarz : ∀ z ∈ ball (0 : ℂ) 1, ‖w z - γ‖ ≤ ‖z‖ * ‖1 - conj γ * w z‖ := fun z hz ↦ by
    have hs := norm_le_norm_of_mapsTo_ball hφ_diff hφ_maps hφ0 (mem_ball_zero_iff.mp hz)
    rw [show φ z = (w z - γ) / (1 - conj γ * w z) from rfl, norm_div,
      div_le_iff₀ (norm_pos_iff.mpr (hden_ne z hz))] at hs
    exact hs
  refine ⟨hschwarz, fun z hz ↦ ?_⟩
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hD_pos : 0 < 1 - ‖γ‖ ^ 2 * ‖z‖ ^ 2 := by
    have h1 : ‖γ‖ ^ 2 < 1 := by nlinarith [norm_nonneg γ]
    have h2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    nlinarith [sq_nonneg ‖γ‖, sq_nonneg ‖z‖]
  have hD_c : ((1 - ‖γ‖ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hD_pos.ne'
  have hsq1 : ‖w z - γ‖ ^ 2 ≤ (‖z‖ * ‖1 - conj γ * w z‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (hschwarz z hz)
  have hns1 : normSq (w z - γ) - ‖z‖ ^ 2 * normSq (1 - conj γ * w z) ≤ 0 := by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq]
    nlinarith
  have hid := normSq_dilatation_disc_identity γ (w z) ‖z‖
  have hns2 : normSq (((1 - ‖γ‖ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) * w z - γ * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) ≤
      ‖z‖ ^ 2 * (1 - ‖γ‖ ^ 2) ^ 2 := by
    have hmul : (1 - ‖γ‖ ^ 2 * ‖z‖ ^ 2) *
        (normSq (w z - γ) - ‖z‖ ^ 2 * normSq (1 - conj γ * w z)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hD_pos.le hns1
    linarith
  have hnorm_sq2 :
      ‖((1 - ‖γ‖ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) * w z - γ * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 ≤
        ((1 - ‖γ‖ ^ 2) * ‖z‖) ^ 2 := by
    rw [← normSq_eq_norm_sq]
    linarith
  have hrhs_nn : 0 ≤ (1 - ‖γ‖ ^ 2) * ‖z‖ := by
    have h1γ : 0 ≤ 1 - ‖γ‖ ^ 2 := by nlinarith [norm_nonneg γ]
    exact mul_nonneg h1γ (norm_nonneg z)
  have hnorm2 : ‖((1 - ‖γ‖ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) * w z - γ * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)‖ ≤
      (1 - ‖γ‖ ^ 2) * ‖z‖ :=
    (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp hnorm_sq2
  have hdiv_eq : w z - γ * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / ((1 - ‖γ‖ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) =
      (((1 - ‖γ‖ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) * w z - γ * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) /
        ((1 - ‖γ‖ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [eq_div_iff hD_c, sub_mul, div_mul_cancel₀ _ hD_c]
    ring
  rw [hdiv_eq, norm_div, Complex.norm_of_nonneg hD_pos.le]
  exact div_le_div_of_nonneg_right hnorm2 hD_pos.le

/-- Dilatation subordination repair: under the log-harmonic PDE on `Metric.ball 0 1 \ {0}` with
`-1 / 2 < β.re`, `h 0 ≠ 0`, `g 0 ≠ 0`, and `w ∈ IsUnitBallMap`, `w` is subordinate on
`Metric.ball 0 1` to `z ↦ (z + γ) / (1 + conj γ * z)` (`γ = conj β / (1 + β)`). -/
theorem theorem_2_5_dilatation_subordination {β : ℂ} (hβ : -1 / 2 < β.re) {h g w : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hh0 : h 0 ≠ 0) (hg0 : g 0 ≠ 0) (hw : IsUnitBallMap w)
    (hpde : SatisfiesLogHarmonicEqOn (logHarmonicRep β h g) w (ball 0 1 \ {0})) :
    let γ : ℂ := conj β / (1 + β)
    Complex.IsSubordinate w (fun z ↦ (z + γ) / (1 + conj γ * z)) := by
  dsimp only
  set γ : ℂ := conj β / (1 + β)
  have hγ_lt : ‖γ‖ < 1 := (norm_conj_div_one_add_lt_one hβ).2
  have hw_cont : ContinuousAt w 0 :=
    hw.differentiableOn.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hw0 : w 0 = γ :=
    dilatation_at_zero_of_isLogHarmonic one_pos hβ hh hg hh0 hg0 hw_cont hpde
  have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 - conj γ * w z ≠ 0 := fun z hz ↦ by
    have hnorm : ‖conj γ * w z‖ < 1 := by
      calc ‖conj γ * w z‖ = ‖γ‖ * ‖w z‖ := by rw [norm_mul, Complex.norm_conj]
        _ ≤ ‖γ‖ * 1 := by gcongr; exact (hw.norm_lt_one hz).le
        _ < 1 := by linarith
    exact sub_ne_zero.mpr fun h1 ↦ by linarith [h1 ▸ hnorm, norm_one (α := ℂ)]
  let φ : ℂ → ℂ := fun z ↦ (w z - γ) / (1 - conj γ * w z)
  have hφ_diff : DifferentiableOn ℂ φ (ball 0 1) :=
    (hw.differentiableOn.sub (differentiableOn_const γ)).div
      ((differentiableOn_const 1).sub ((differentiableOn_const (conj γ)).mul hw.differentiableOn))
      hden_ne
  have hφ_maps : MapsTo φ (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    have hdiff := normSq_mobius_diff γ (w z)
    have h1 : 0 < 1 - ‖γ‖ ^ 2 := by nlinarith [norm_nonneg γ]
    have h2 : 0 < 1 - ‖w z‖ ^ 2 := by
      have hwz := hw.norm_lt_one hz
      nlinarith [norm_nonneg (w z)]
    have hpos : 0 < (1 - ‖γ‖ ^ 2) * (1 - ‖w z‖ ^ 2) := mul_pos h1 h2
    have hsq : ‖w z - γ‖ ^ 2 < ‖1 - conj γ * w z‖ ^ 2 := by
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]; linarith
    have hlt : ‖w z - γ‖ < ‖1 - conj γ * w z‖ :=
      (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [show φ z = (w z - γ) / (1 - conj γ * w z) from rfl, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr (hden_ne z hz))).mpr hlt
  have hφ0 : φ 0 = 0 := by simp [φ, hw0]
  have hφ_schwarz : Complex.IsSchwarzMap φ :=
    isSchwarzMap_iff.mpr ⟨hφ_diff, hφ_maps, hφ0⟩
  rw [Complex.isSubordinate_iff]
  refine ⟨φ, hφ_schwarz, fun z hz ↦ ?_⟩
  simp only [Function.comp_apply]
  have hden1 : 1 - conj γ * w z ≠ 0 := hden_ne z hz
  have h1γ2_pos : (0 : ℝ) < 1 - ‖γ‖ ^ 2 := by nlinarith [norm_nonneg γ]
  have h1γ2_eq : (1 : ℂ) - γ * conj γ = ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have h1γ2 : (1 : ℂ) - γ * conj γ ≠ 0 := by
    rw [h1γ2_eq]
    exact ofReal_ne_zero.mpr h1γ2_pos.ne'
  have hden2 : 1 + conj γ * φ z ≠ 0 := by
    have hcalc : 1 + conj γ * φ z = (1 - γ * conj γ) / (1 - conj γ * w z) := by
      dsimp only [φ]
      field_simp [hden1]
      ring
    rw [hcalc]
    exact div_ne_zero h1γ2 hden1
  symm
  rw [div_eq_iff hden2]
  refine mul_right_cancel₀ hden1 ?_
  have hcalc_lhs : (φ z + γ) * (1 - conj γ * w z) = (w z - γ) + γ * (1 - conj γ * w z) := by
    dsimp only [φ]
    rw [add_mul, div_mul_cancel₀ _ hden1]
  have hcalc_rhs : w z * (1 + conj γ * φ z) * (1 - conj γ * w z) =
      w z * ((1 - conj γ * w z) + conj γ * (w z - γ)) := by
    dsimp only [φ]
    calc w z * (1 + conj γ * ((w z - γ) / (1 - conj γ * w z))) * (1 - conj γ * w z)
        = w z * ((1 + conj γ * ((w z - γ) / (1 - conj γ * w z))) * (1 - conj γ * w z)) := by ring
      _ = w z * ((1 - conj γ * w z) + conj γ * (w z - γ)) := by
          congr 1
          rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hden1]
  rw [hcalc_lhs, hcalc_rhs]
  ring

/-- Counterexample showing that for any `β ≠ 0` with `-1 / 2 < β.re`, a dilatation `w` with
`w 0 = conj β / (1 + β)` is not subordinate to `z ↦ z * (z + γ) / (1 + conj γ * z)` (evaluating
at `z = 0` yields `γ = 0`). -/
theorem not_isSubordinate_spurious_factor {β : ℂ} (hβ : -1 / 2 < β.re) (hβ0 : β ≠ 0)
    {w : ℂ → ℂ} (hw0 : w 0 = conj β / (1 + β)) :
    let γ : ℂ := conj β / (1 + β)
    ¬ Complex.IsSubordinate w (fun z ↦ z * (z + γ) / (1 + conj γ * z)) := by
  dsimp only
  intro hsub
  rw [Complex.isSubordinate_iff] at hsub
  obtain ⟨ψ, hψ, heq⟩ := hsub
  have h0 := heq (mem_ball_self one_pos)
  simp only [Function.comp_apply, hψ.map_zero, zero_mul, zero_div] at h0
  rw [hw0] at h0
  have h1β : 1 + β ≠ 0 := (norm_conj_div_one_add_lt_one hβ).1
  have hcb : conj β = 0 := (div_eq_zero_iff.mp h0).resolve_right h1β
  exact hβ0 ((map_eq_zero (starRingEnd ℂ)).mp hcb)

/-- Sharp lower and piecewise upper bounds on `complexJacobian f z` in terms of
`‖planarWirtingerDeriv f z‖ ^ 2` for any log-harmonic mapping `f = logHarmonicRep β h g` on
`Metric.ball 0 1` with `-1 / 2 < β.re`, `h 0 ≠ 0`, `g 0 ≠ 0`, and `γ = conj β / (1 + β)`. -/
theorem theorem_2_5_jacobian_bounds {β : ℂ} (hβ : -1 / 2 < β.re) {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hh0 : h 0 ≠ 0) (hg0 : g 0 ≠ 0) (hf : IsLogHarmonic (logHarmonicRep β h g)) :
    let γ : ℂ := conj β / (1 + β)
    let f : ℂ → ℂ := logHarmonicRep β h g
    ∀ z ∈ ball (0 : ℂ) 1,
      ((1 - ‖γ‖ ^ 2) * (1 - ‖z‖ ^ 2) / (1 + ‖γ‖ * ‖z‖) ^ 2) *
          ‖planarWirtingerDeriv f z‖ ^ 2 ≤ complexJacobian f z ∧
        complexJacobian f z ≤
          if ‖z‖ < ‖γ‖ then
            ((1 - ‖γ‖ ^ 2) * (1 - ‖z‖ ^ 2) / (1 - ‖γ‖ * ‖z‖) ^ 2) *
              ‖planarWirtingerDeriv f z‖ ^ 2
          else ‖planarWirtingerDeriv f z‖ ^ 2 := by
  dsimp only
  set γ : ℂ := conj β / (1 + β)
  set f : ℂ → ℂ := logHarmonicRep β h g
  obtain ⟨w, hw, hpde⟩ := isLogHarmonic_iff.mp hf
  have hdisc := (theorem_2_5_dilatation_ball hβ hh hg hh0 hg0 hw hpde).2
  have hγ_lt : ‖γ‖ < 1 := (norm_conj_div_one_add_lt_one hβ).2
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    by_cases hβ0 : β = 0
    · subst hβ0
      have hγ0 : γ = 0 := by simp [γ]
      have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hderiv := hasDerivAt_logHarmonicRep_zero_of_beta_zero
        (hh.differentiableAt (isOpen_ball.mem_nhds h0_mem)).continuousAt
        (hg.differentiableAt (isOpen_ball.mem_nhds h0_mem)).continuousAt
      have hjac : complexJacobian f 0 = ‖planarWirtingerDeriv f 0‖ ^ 2 := by
        rw [complexJacobian_of_differentiableAt hderiv.differentiableAt,
          ← planarWirtingerDeriv_of_differentiableAt hderiv.differentiableAt]
      rw [hγ0, norm_zero, hjac]
      simp
    · have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hh_c : ContinuousAt h 0 :=
        (hh.differentiableAt (isOpen_ball.mem_nhds h0_mem)).continuousAt
      have hg_c : ContinuousAt g 0 :=
        (hg.differentiableAt (isOpen_ball.mem_nhds h0_mem)).continuousAt
      have hfd0 : fderiv ℝ f 0 = 0 :=
        fderiv_logHarmonicRep_zero_of_ne_zero hβ0 hh_c hg_c hh0 hg0
      have hf_z0 : planarWirtingerDeriv f 0 = 0 := by
        rw [planarWirtingerDeriv_eq_fderiv, hfd0]
        simp
      have hf_zb0 : planarWirtingerDerivBar f 0 = 0 := by
        rw [planarWirtingerDerivBar_eq_fderiv, hfd0]
        simp
      have hjac0 : complexJacobian f 0 = 0 := by
        rw [complexJacobian_apply, hf_z0, hf_zb0, norm_zero]
        norm_num
      rw [hf_z0, hjac0, norm_zero]
      simp
  · have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hD_pos : 0 < 1 - ‖γ‖ ^ 2 * ‖z‖ ^ 2 := by
      have h1 : ‖γ‖ ^ 2 < 1 := by nlinarith [norm_nonneg γ]
      have h2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
      nlinarith [sq_nonneg ‖γ‖, sq_nonneg ‖z‖]
    have h1p_pos : 0 < 1 + ‖γ‖ * ‖z‖ := by positivity
    have h1m_pos : 0 < 1 - ‖γ‖ * ‖z‖ := by
      nlinarith [norm_nonneg γ, norm_nonneg z]
    have hjac := complexJacobian_eq_mul_one_sub_norm_sq hpde ⟨hz, hz0⟩
    set c : ℂ := γ * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / ((1 - ‖γ‖ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ)
    set R : ℝ := (1 - ‖γ‖ ^ 2) * ‖z‖ / (1 - ‖γ‖ ^ 2 * ‖z‖ ^ 2)
    have hball_z : ‖w z - c‖ ≤ R := hdisc z hz
    have hc_norm : ‖c‖ = ‖γ‖ * (1 - ‖z‖ ^ 2) / (1 - ‖γ‖ ^ 2 * ‖z‖ ^ 2) := by
      have h1z_nn : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      rw [show c = γ * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / ((1 - ‖γ‖ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) from rfl,
        norm_div, norm_mul, Complex.norm_of_nonneg h1z_nn, Complex.norm_of_nonneg hD_pos.le]
    have hlow : (1 - ‖γ‖ ^ 2) * (1 - ‖z‖ ^ 2) / (1 + ‖γ‖ * ‖z‖) ^ 2 ≤ 1 - ‖w z‖ ^ 2 := by
      have hwnorm_ub : ‖w z‖ ≤ (‖γ‖ + ‖z‖) / (1 + ‖γ‖ * ‖z‖) := by
        have htri : ‖w z‖ ≤ ‖w z - c‖ + ‖c‖ := by
          simpa [sub_add_cancel] using norm_add_le (w z - c) c
        have hsum_eq : R + ‖c‖ = (‖γ‖ + ‖z‖) / (1 + ‖γ‖ * ‖z‖) := by
          rw [hc_norm]
          dsimp only [R]
          field_simp [hD_pos.ne', h1p_pos.ne']
          ring
        linarith
      have hsq_ub : ‖w z‖ ^ 2 ≤ ((‖γ‖ + ‖z‖) / (1 + ‖γ‖ * ‖z‖)) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hwnorm_ub
      have hid_low : 1 - ((‖γ‖ + ‖z‖) / (1 + ‖γ‖ * ‖z‖)) ^ 2 =
          (1 - ‖γ‖ ^ 2) * (1 - ‖z‖ ^ 2) / (1 + ‖γ‖ * ‖z‖) ^ 2 := by
        field_simp [h1p_pos.ne']
        ring
      linarith
    have hfz_sq_nn : 0 ≤ ‖planarWirtingerDeriv f z‖ ^ 2 := sq_nonneg _
    refine ⟨?_, ?_⟩
    · rw [hjac, mul_comm (‖planarWirtingerDeriv f z‖ ^ 2) (1 - ‖w z‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right hlow hfz_sq_nn
    · split_ifs with hlt
      · have hwnorm_lb : (‖γ‖ - ‖z‖) / (1 - ‖γ‖ * ‖z‖) ≤ ‖w z‖ := by
          have htri : ‖c‖ - ‖w z - c‖ ≤ ‖w z‖ := by
            have h1 := norm_sub_norm_le c (w z)
            rw [norm_sub_rev] at h1
            linarith
          have hdiff_eq : ‖c‖ - R = (‖γ‖ - ‖z‖) / (1 - ‖γ‖ * ‖z‖) := by
            rw [hc_norm]
            dsimp only [R]
            field_simp [hD_pos.ne', h1m_pos.ne']
            ring
          linarith
        have hlb_nn : 0 ≤ (‖γ‖ - ‖z‖) / (1 - ‖γ‖ * ‖z‖) :=
          div_nonneg (sub_nonneg.mpr hlt.le) h1m_pos.le
        have hsq_lb : ((‖γ‖ - ‖z‖) / (1 - ‖γ‖ * ‖z‖)) ^ 2 ≤ ‖w z‖ ^ 2 :=
          (sq_le_sq₀ hlb_nn (norm_nonneg _)).mpr hwnorm_lb
        have hid_up : 1 - ((‖γ‖ - ‖z‖) / (1 - ‖γ‖ * ‖z‖)) ^ 2 =
            (1 - ‖γ‖ ^ 2) * (1 - ‖z‖ ^ 2) / (1 - ‖γ‖ * ‖z‖) ^ 2 := by
          field_simp [h1m_pos.ne']
          ring
        have hup : 1 - ‖w z‖ ^ 2 ≤
            (1 - ‖γ‖ ^ 2) * (1 - ‖z‖ ^ 2) / (1 - ‖γ‖ * ‖z‖) ^ 2 := by
          linarith
        rw [hjac, mul_comm (‖planarWirtingerDeriv f z‖ ^ 2) (1 - ‖w z‖ ^ 2)]
        exact mul_le_mul_of_nonneg_right hup hfz_sq_nn
      · rw [hjac]
        have hle1 : 1 - ‖w z‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖w z‖]
        simpa using mul_le_mul_of_nonneg_left hle1 hfz_sq_nn

end Theorem25

/-! ### Joint non-vacuity witness across Theorems 2.1–2.5 -/

section JointWitness

/-- Joint non-vacuity witness: for `α = 3 / 4`, `β = 1 / 4`, `h z = exp (z / 4)`, and
`g z = exp (z / 8)`, the mapping `f = logHarmonicRep β h g` is log-harmonic, belongs to
$\mathcal{S}^*_{LH}(\alpha)$, satisfies the logarithmic-derivative subordination, the radial
representation relation `h z = g z * exp (z / 8)`, the series criteria `∑ |h_n| < 1 - |β|` and
`∑ (|h_n| + |g_n|) ≤ 1 - 2 * |β|`, sense-preservation on `Metric.ball 0 1 \ {0}`, the real-part
bound `2 / 3 < Re(h z / g z)`, and the sharp Jacobian lower and piecewise upper bounds. -/
theorem joint_witness_all_main_theorems :
    let α : ℝ := 3 / 4
    let β : ℂ := 1 / 4
    let h : ℂ → ℂ := fun z ↦ Complex.exp (z / 4)
    let g : ℂ → ℂ := fun z ↦ Complex.exp (z / 8)
    let f : ℂ → ℂ := logHarmonicRep β h g
    let γ : ℂ := conj β / (1 + β)
    let hc : ℕ → ℂ := fun n ↦ if n = 1 then 1 / 4 else 0
    let gc : ℕ → ℂ := fun n ↦ if n = 1 then 1 / 8 else 0
    1 / 2 < α ∧ α < 1 ∧ -1 / 2 < β.re ∧ h 0 = 1 ∧ g 0 = 1 ∧
      IsLogHarmonic f ∧ IsStarlikeLogHarmonicOfOrder α f ∧
      IsSubordinate (fun z ↦ z * deriv h z / h z - z * deriv g z / g z)
        (fun z ↦ (2 * (1 - α) : ℂ) * z / (1 - z)) ∧
      (∀ z : ℂ, h z = g z * Complex.exp (z / 8)) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ hc (n + 1) * z ^ (n + 1)) (z * deriv h z / h z) ∧
        HasSum (fun n : ℕ ↦ gc (n + 1) * z ^ (n + 1)) (z * deriv g z / g z)) ∧
      Summable (fun n : ℕ ↦ ‖hc (n + 1)‖) ∧ Summable (fun n : ℕ ↦ ‖gc (n + 1)‖) ∧
      ∑' n : ℕ, ‖hc (n + 1)‖ < 1 - ‖β‖ ∧
      ∑' n : ℕ, (‖hc (n + 1)‖ + ‖gc (n + 1)‖) ≤ 1 - 2 * ‖β‖ ∧
      IsSensePreservingOn f (ball 0 1 \ {0}) ∧
      (∀ z ∈ ball (0 : ℂ) 1, 2 / 3 < (h z / g z).re) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        ((1 - ‖γ‖ ^ 2) * (1 - ‖z‖ ^ 2) / (1 + ‖γ‖ * ‖z‖) ^ 2) *
            ‖planarWirtingerDeriv f z‖ ^ 2 ≤ complexJacobian f z ∧
          complexJacobian f z ≤
            if ‖z‖ < ‖γ‖ then
              ((1 - ‖γ‖ ^ 2) * (1 - ‖z‖ ^ 2) / (1 - ‖γ‖ * ‖z‖) ^ 2) *
                ‖planarWirtingerDeriv f z‖ ^ 2
            else ‖planarWirtingerDeriv f z‖ ^ 2 := by
  dsimp only
  let α : ℝ := 3 / 4
  let β : ℂ := 1 / 4
  let h : ℂ → ℂ := fun z ↦ Complex.exp (z / 4)
  let g : ℂ → ℂ := fun z ↦ Complex.exp (z / 8)
  let f : ℂ → ℂ := logHarmonicRep β h g
  let hc : ℕ → ℂ := fun n ↦ if n = 1 then 1 / 4 else 0
  let gc : ℕ → ℂ := fun n ↦ if n = 1 then 1 / 8 else 0
  have hα0 : 0 ≤ α := by norm_num [α]
  have hα1 : 1 / 2 < α := by norm_num [α]
  have hα2 : α < 1 := by norm_num [α]
  have hβ_re : -1 / 2 < β.re := by norm_num [β]
  have hh0 : h 0 = 1 := by simp [h]
  have hg0 : g 0 = 1 := by simp [g]
  have hh_diff : DifferentiableOn ℂ h (ball 0 1) :=
    ((differentiable_id.div_const 4).cexp).differentiableOn
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
    ((differentiable_id.div_const 8).cexp).differentiableOn
  have hne : ∀ z ∈ ball (0 : ℂ) 1, h z ≠ 0 ∧ g z ≠ 0 := fun z _ ↦
    ⟨Complex.exp_ne_zero _, Complex.exp_ne_zero _⟩
  have hh_logderiv : ∀ z : ℂ, z * deriv h z / h z = (1 / 4 : ℂ) * z := fun z ↦ by
    have hd : HasDerivAt h (Complex.exp (z / 4) * (1 / 4)) z := by
      have hlin : HasDerivAt (fun w : ℂ ↦ w / 4) (1 / 4) z := by
        simpa using (hasDerivAt_id z).div_const (4 : ℂ)
      exact hlin.cexp
    rw [hd.deriv]
    have hexp : h z ≠ 0 := Complex.exp_ne_zero _
    dsimp only [h] at hexp ⊢
    field_simp [hexp]
  have hg_logderiv : ∀ z : ℂ, z * deriv g z / g z = (1 / 8 : ℂ) * z := fun z ↦ by
    have hd : HasDerivAt g (Complex.exp (z / 8) * (1 / 8)) z := by
      have hlin : HasDerivAt (fun w : ℂ ↦ w / 8) (1 / 8) z := by
        simpa using (hasDerivAt_id z).div_const (8 : ℂ)
      exact hlin.cexp
    rw [hd.deriv]
    have hexp : g z ≠ 0 := Complex.exp_ne_zero _
    dsimp only [g] at hexp ⊢
    field_simp [hexp]
  have h_sums : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ hc (n + 1) * z ^ (n + 1)) (z * deriv h z / h z) ∧
      HasSum (fun n : ℕ ↦ gc (n + 1) * z ^ (n + 1)) (z * deriv g z / g z) := fun z _ ↦ by
    constructor
    · rw [hh_logderiv]
      have hsingle : HasSum (fun n : ℕ ↦ hc (n + 1) * z ^ (n + 1))
          (hc 1 * z ^ 1) := by
        refine hasSum_single 0 fun n hn ↦ ?_
        simp [hc, hn]
      simpa [hc] using hsingle
    · rw [hg_logderiv]
      have hsingle : HasSum (fun n : ℕ ↦ gc (n + 1) * z ^ (n + 1))
          (gc 1 * z ^ 1) := by
        refine hasSum_single 0 fun n hn ↦ ?_
        simp [gc, hn]
      simpa [gc] using hsingle
  have hh_summ : Summable (fun n : ℕ ↦ ‖hc (n + 1)‖) := by
    refine ⟨‖hc 1‖, hasSum_single 0 fun n hn ↦ ?_⟩
    simp [hc, hn]
  have hg_summ : Summable (fun n : ℕ ↦ ‖gc (n + 1)‖) := by
    refine ⟨‖gc 1‖, hasSum_single 0 fun n hn ↦ ?_⟩
    simp [gc, hn]
  have htsum_h : ∑' n : ℕ, ‖hc (n + 1)‖ = 1 / 4 := by
    have hs : ∑' n : ℕ, ‖hc (n + 1)‖ = ‖hc 1‖ := by
      refine tsum_eq_single 0 fun n hn ↦ ?_
      simp [hc, hn]
    rw [hs]
    norm_num [hc]
  have htsum_hg : ∑' n : ℕ, (‖hc (n + 1)‖ + ‖gc (n + 1)‖) = 3 / 8 := by
    have hs : ∑' n : ℕ, (‖hc (n + 1)‖ + ‖gc (n + 1)‖) = ‖hc 1‖ + ‖gc 1‖ := by
      refine tsum_eq_single 0 fun n hn ↦ ?_
      simp [hc, gc, hn]
    rw [hs]
    norm_num [hc, gc]
  have hβ_norm : ‖β‖ = 1 / 4 := by norm_num [β]
  have h1 : ∑' n : ℕ, ‖hc (n + 1)‖ < 1 - ‖β‖ := by linarith [htsum_h, hβ_norm]
  have h2 : ∑' n : ℕ, (‖hc (n + 1)‖ + ‖gc (n + 1)‖) ≤ 1 - 2 * ‖β‖ := by
    linarith [htsum_hg, hβ_norm]
  obtain ⟨hlog, hsp⟩ := theorem_2_3_isLogHarmonic_and_isSensePreserving hβ_re hh_diff hg_diff
    hh0 hg0 hne hc gc (fun z hz ↦ (h_sums z hz).1) (fun z hz ↦ (h_sums z hz).2)
    hh_summ hg_summ h1 h2
  have hdiff_logderiv : ∀ z : ℂ, z * deriv h z / h z - z * deriv g z / g z = (1 / 8 : ℂ) * z :=
    fun z ↦ by rw [hh_logderiv, hg_logderiv]; ring
  have hre_bound : ∀ z ∈ ball (0 : ℂ) 1, -(1 / 8 : ℝ) < ((1 / 8 : ℂ) * z).re := fun z hz ↦ by
    have hnorm : |(1 / 8 * z).re| ≤ ‖(1 / 8 : ℂ) * z‖ := abs_re_le_norm _
    have hz_lt : ‖(1 / 8 : ℂ) * z‖ < 1 / 8 := by
      rw [norm_mul, show ‖(1 / 8 : ℂ)‖ = 1 / 8 by norm_num]
      linarith [mem_ball_zero_iff.mp hz]
    exact (abs_lt.mp (hnorm.trans_lt hz_lt)).1
  have hstar : IsStarlikeLogHarmonicOfOrder α f := by
    rw [isStarlikeLogHarmonicOfOrder_logHarmonicRep_iff hα0 hα2 hβ_re hh_diff hg_diff
      hh0 hg0 hlog]
    intro z hz
    rw [hdiff_logderiv]
    have hlt := hre_bound z hz
    norm_num [α] at hlt ⊢
    linarith
  have hsub : IsSubordinate (fun z ↦ z * deriv h z / h z - z * deriv g z / g z)
      (fun z ↦ (2 * (1 - α) : ℂ) * z / (1 - z)) := by
    have hfun : (fun z : ℂ ↦ z * deriv h z / h z - z * deriv g z / g z) =
        fun z ↦ (1 / 8 : ℂ) * z :=
      funext hdiff_logderiv
    have hsub_rhs : (fun z : ℂ ↦ (2 * (1 - α) : ℂ) * z / (1 - z)) =
        fun z : ℂ ↦ ((2 * (1 - α) : ℝ) : ℂ) * z / (1 - z) := by
      push_cast
      rfl
    have hdiff_lin : DifferentiableOn ℂ (fun z : ℂ ↦ (1 / 8 : ℂ) * z) (ball 0 1) :=
      ((differentiable_const (1 / 8 : ℂ)).mul differentiable_id).differentiableOn
    rw [hfun, hsub_rhs,
      isSubordinate_mul_div_one_sub_iff (f := fun z : ℂ ↦ (1 / 8 : ℂ) * z) (a := 2 * (1 - α))
        (by linarith) hdiff_lin (by simp)]
    intro z hz
    have hlt := hre_bound z hz
    norm_num [α] at hlt ⊢
    linarith
  have hrep_hg : ∀ z : ℂ, h z = g z * Complex.exp (z / 8) := fun z ↦ by
    dsimp only [h, g]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hre_div : ∀ z ∈ ball (0 : ℂ) 1, 2 / 3 < (h z / g z).re := by
    have h24 := theorem_2_4_re_div hα1 hα2 hβ_re hh_diff hg_diff hh0 hg0 hstar
    have hμ_eq : 1 / (3 - 2 * α) = 2 / 3 := by norm_num [α]
    simpa [hμ_eq] using h24
  have hjac := theorem_2_5_jacobian_bounds hβ_re hh_diff hg_diff
    (by simp [hh0]) (by simp [hg0]) hlog
  exact ⟨hα1, hα2, hβ_re, hh0, hg0, hlog, hstar, hsub, hrep_hg, h_sums, hh_summ, hg_summ,
    h1, h2, hsp, hre_div, hjac⟩

end JointWitness

end Papers.arxiv_1711_00896
