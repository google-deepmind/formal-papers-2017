module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu You, "Approximation and bounds for the
   Wallis ratio", arXiv:1712.02107v1, https://arxiv.org/abs/1712.02107. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.EReal.Lemmas

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Mortici's Convergence Acceleration Lemma

Formalization of Mortici's convergence-acceleration lemma from Section 1 of Xu You's
"Approximation and bounds for the Wallis ratio" (`arXiv:1712.02107v1`), proved in Lean with
standard axioms.

Given a null real sequence `x : ℕ → ℝ` and an exponent `s > 1`, convergence of the weighted forward
differences `n ^ s * (x n - x (n + 1))` to `l ∈ [-∞, +∞]` implies convergence of
`n ^ (s - 1) * x n` to `l / (s - 1)` in `EReal` (with real-valued specialization for finite `l`),
and a big-O bound `x n - x (n + 1) = O(n ^ (-s))` implies `x n = O(n ^ (-(s - 1)))`.

## Main declarations

* `Papers.arxiv_1712_02107.mortici_tendsto_ereal`: extended-real convergence-acceleration lemma
  for `l ∈ [-∞, +∞]`.
* `Papers.arxiv_1712_02107.mortici_tendsto`: real-valued specialization for finite limits.
* `Papers.arxiv_1712_02107.mortici_isBigO_of_diff`: asymptotic big-O variant for
  `x n - x (n + 1) = O(n ^ (-s))`.

## Source correspondence

* `main.tex` (`arXiv:1712.02107v1`):
  - Lemma 1: `Papers.arxiv_1712_02107.mortici_tendsto_ereal` (extended-real statement),
    `Papers.arxiv_1712_02107.mortici_tendsto` (finite real limit), and
    `Papers.arxiv_1712_02107.mortici_isBigO_of_diff` (big-O tail estimate used in Section 2).
-/

public section

namespace Papers.arxiv_1712_02107

open Filter Topology

private noncomputable def morticiScale (s : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (-(s - 1))

private lemma morticiScale_strictAnti {s : ℝ} (hs : 1 < s) : StrictAnti (morticiScale s) := by
  intro m n hmn
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlt : (m : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hmn
  have hexp : -(s - 1) < 0 := neg_lt_zero.mpr (sub_pos.mpr hs)
  exact Real.rpow_lt_rpow_of_neg hm_pos hlt hexp

private lemma tendsto_morticiScale_zero {s : ℝ} (hs : 1 < s) :
    Tendsto (morticiScale s) atTop (𝓝 0) := by
  have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact (_root_.tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp hadd

private lemma tendsto_natCast_div_succ_rpow (r : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) ^ r) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)⁻¹)⁻¹) atTop (𝓝 ((1 + 0)⁻¹)) :=
      (tendsto_const_nhds.add hinv).inv₀ (by norm_num)
    rw [add_zero, inv_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    field_simp [hn_pos.ne']
  simpa [Real.one_rpow] using hratio.rpow_const (Or.inl one_ne_zero)

private lemma tendsto_rpow_mul_morticiScale_diff (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s * (morticiScale s n - morticiScale s (n + 1)))
      atTop (𝓝 (s - 1)) := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (-(s - 1))) (-(s - 1)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (-(s - 1)))
        (-(s - 1) * (1 + (0 : ℝ)) ^ (-(s - 1) - 1)) (1 + (0 : ℝ)) :=
      Real.hasDerivAt_rpow_const (Or.inl (by norm_num))
    have hcomp : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (-(s - 1)))
        (-(s - 1) * (1 + (0 : ℝ)) ^ (-(s - 1) - 1) * 1) 0 :=
      hrpow.comp (0 : ℝ) hlin
    simpa only [add_zero, Real.one_rpow, mul_one] using hcomp
  have hslope : Tendsto
      (fun t : ℝ ↦ t⁻¹ * ((1 + t) ^ (-(s - 1)) - 1)) (𝓝[≠] 0) (𝓝 (-(s - 1))) := by
    simpa [smul_eq_mul, zero_add, Real.one_rpow] using hderiv.tendsto_slope_zero
  have ht_within : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · exact Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)
  have hneg : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + 1) * (1 - (1 + ((n : ℝ) + 1)⁻¹) ^ (-(s - 1))))
      atTop (𝓝 (s - 1)) := by
    have hcomp := (hslope.comp ht_within).neg
    rw [neg_neg] at hcomp
    refine hcomp.congr fun n ↦ ?_
    simp only [Function.comp_apply, inv_inv]
    ring
  have hsucc : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + 1) ^ s * (morticiScale s n - morticiScale s (n + 1)))
      atTop (𝓝 (s - 1)) := by
    refine hneg.congr fun n ↦ ?_
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hfac : ((n : ℝ) + 1) + 1 = ((n : ℝ) + 1) * (1 + ((n : ℝ) + 1)⁻¹) := by
      field_simp [hn1_pos.ne']
    have hscale_succ : morticiScale s (n + 1) =
        ((n : ℝ) + 1) ^ (-(s - 1)) * (1 + ((n : ℝ) + 1)⁻¹) ^ (-(s - 1)) := by
      simp only [morticiScale, Nat.cast_add, Nat.cast_one]
      rw [hfac, Real.mul_rpow hn1_pos.le (by positivity)]
    have hpow_cancel : ((n : ℝ) + 1) ^ s * ((n : ℝ) + 1) ^ (-(s - 1)) = (n : ℝ) + 1 := by
      rw [← Real.rpow_add hn1_pos, show s + -(s - 1) = (1 : ℝ) by ring, Real.rpow_one]
    symm
    calc ((n : ℝ) + 1) ^ s * (morticiScale s n - morticiScale s (n + 1))
        = ((n : ℝ) + 1) ^ s *
            (((n : ℝ) + 1) ^ (-(s - 1)) * (1 - (1 + ((n : ℝ) + 1)⁻¹) ^ (-(s - 1)))) := by
          rw [morticiScale, hscale_succ]; ring
      _ = (((n : ℝ) + 1) ^ s * ((n : ℝ) + 1) ^ (-(s - 1))) *
            (1 - (1 + ((n : ℝ) + 1)⁻¹) ^ (-(s - 1))) := by ring
      _ = ((n : ℝ) + 1) * (1 - (1 + ((n : ℝ) + 1)⁻¹) ^ (-(s - 1))) := by rw [hpow_cancel]
  have hprod := (tendsto_natCast_div_succ_rpow s).mul hsucc
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Real.div_rpow hn_pos.le hn1_pos.le, ← mul_assoc,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn1_pos s).ne']

private lemma tail_le_of_diff_le {y b : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) {N : ℕ} {M : ℝ}
    (hstep : ∀ k ≥ N, y k - y (k + 1) ≤ M * (b k - b (k + 1))) :
    ∀ n ≥ N, y n ≤ M * b n := by
  intro n hn
  have htel : ∀ d : ℕ, y n - y (n + d) ≤ M * (b n - b (n + d)) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]
      linarith [ih, hstep (n + d) (hn.trans (Nat.le_add_right n d))]
  have hy_shift : Tendsto (fun d : ℕ ↦ y (n + d)) atTop (𝓝 0) :=
    ((tendsto_add_atTop_iff_nat n).mpr hy).congr fun d ↦ by rw [Nat.add_comm]
  have hb_shift : Tendsto (fun d : ℕ ↦ b (n + d)) atTop (𝓝 0) :=
    ((tendsto_add_atTop_iff_nat n).mpr hb).congr fun d ↦ by rw [Nat.add_comm]
  have hlhs : Tendsto (fun d : ℕ ↦ y n - y (n + d)) atTop (𝓝 (y n)) := by
    simpa using tendsto_const_nhds.sub hy_shift
  have hrhs : Tendsto (fun d : ℕ ↦ M * (b n - b (n + d))) atTop (𝓝 (M * b n)) := by
    simpa using (tendsto_const_nhds.sub hb_shift).const_mul M
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall htel)

private lemma mortici_tendsto_top {x : ℕ → ℝ} {s : ℝ} (hs : 1 < s)
    (hx : Tendsto x atTop (𝓝 0))
    (hdiff : ∀ M : ℝ, ∀ᶠ n : ℕ in atTop, M < (n : ℝ) ^ s * (x n - x (n + 1))) :
    ∀ R : ℝ, ∀ᶠ n : ℕ in atTop, R < (n : ℝ) ^ (s - 1) * x n := by
  intro R
  set R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hR_le : R ≤ R' := le_max_left R 1
  set A : ℝ := 4 * R' * (s - 1)
  have hs_pos : 0 < s - 1 := sub_pos.mpr hs
  have hscale_diff := tendsto_rpow_mul_morticiScale_diff s
  have hscale_upper : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ s * (morticiScale s n - morticiScale s (n + 1)) ≤ 2 * (s - 1) :=
    (hscale_diff.eventually (gt_mem_nhds (by linarith : s - 1 < 2 * (s - 1)))).mono
      fun _ h ↦ h.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and ((hdiff A).and hscale_upper))
  have hstep : ∀ k ≥ N,
      (-x k) - (-x (k + 1)) ≤ (-(2 * R')) * (morticiScale s k - morticiScale s (k + 1)) := by
    intro k hk
    obtain ⟨hk1, hxk, hbk⟩ := hN k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hks_pos : 0 < (k : ℝ) ^ s := Real.rpow_pos_of_pos hk_pos s
    have h1 : A * ((k : ℝ) ^ s)⁻¹ ≤ x k - x (k + 1) := by
      rw [mul_inv_le_iff₀ hks_pos]
      linarith
    have h2 : morticiScale s k - morticiScale s (k + 1) ≤ (2 * (s - 1)) * ((k : ℝ) ^ s)⁻¹ := by
      rw [le_mul_inv_iff₀ hks_pos]
      linarith
    have h3 : (2 * R') * (morticiScale s k - morticiScale s (k + 1)) ≤
        (2 * R') * ((2 * (s - 1)) * ((k : ℝ) ^ s)⁻¹) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (2 * R') * ((2 * (s - 1)) * ((k : ℝ) ^ s)⁻¹) = A * ((k : ℝ) ^ s)⁻¹ := by
      dsimp only [A]; ring
    linarith
  have hx_neg : Tendsto (fun n : ℕ ↦ -x n) atTop (𝓝 0) := by simpa using hx.neg
  have htail := tail_le_of_diff_le hx_neg (tendsto_morticiScale_zero hs) hstep
  have hratio_half : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) < ((n : ℝ) / ((n : ℝ) + 1)) ^ (s - 1) :=
    (tendsto_natCast_div_succ_rpow (s - 1)).eventually (lt_mem_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1, hratio_half] with n hnN hn1 hr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hxn : 2 * R' * morticiScale s n ≤ x n := by
    have ht := htail n hnN
    linarith
  have hpow_eq : (n : ℝ) ^ (s - 1) * morticiScale s n = ((n : ℝ) / ((n : ℝ) + 1)) ^ (s - 1) := by
    rw [morticiScale, Real.rpow_neg hn1_pos.le, Real.div_rpow hn_pos.le hn1_pos.le, div_eq_mul_inv]
  have hmul : (n : ℝ) ^ (s - 1) * (2 * R' * morticiScale s n) ≤ (n : ℝ) ^ (s - 1) * x n :=
    mul_le_mul_of_nonneg_left hxn (Real.rpow_nonneg hn_pos.le (s - 1))
  have hlow : R' < 2 * R' * ((n : ℝ) / ((n : ℝ) + 1)) ^ (s - 1) := by
    have := mul_lt_mul_of_pos_left hr (by positivity : 0 < 2 * R')
    linarith
  calc R ≤ R' := hR_le
    _ < 2 * R' * ((n : ℝ) / ((n : ℝ) + 1)) ^ (s - 1) := hlow
    _ = (n : ℝ) ^ (s - 1) * (2 * R' * morticiScale s n) := by rw [← hpow_eq]; ring
    _ ≤ (n : ℝ) ^ (s - 1) * x n := hmul

/-- Real-valued convergence-acceleration lemma: if `x n → 0`, `s > 1`, and
`n ^ s * (x n - x (n + 1)) → l`, then `n ^ (s - 1) * x n → l / (s - 1)`. -/
theorem mortici_tendsto {x : ℕ → ℝ} {s l : ℝ} (hs : 1 < s)
    (hx : Filter.Tendsto x Filter.atTop (nhds 0))
    (hdiff : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s * (x n - x (n + 1)))
      Filter.atTop (nhds l)) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (s - 1) * x n) Filter.atTop (nhds (l / (s - 1))) := by
  have hs_pos : 0 < s - 1 := sub_pos.mpr hs
  have hquot : Tendsto
      (fun n : ℕ ↦ (morticiScale s n - morticiScale s (n + 1))⁻¹ • (x n - x (n + 1)))
      atTop (𝓝 (l / (s - 1))) := by
    have hdiv := hdiff.div (tendsto_rpow_mul_morticiScale_diff s) hs_pos.ne'
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hns_pos : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos hn_pos s
    dsimp only [Pi.div_apply]
    simp only [smul_eq_mul]
    rw [mul_div_mul_left _ _ hns_pos.ne', div_eq_mul_inv, mul_comm]
  have hsc := (tendsto_stolz_cesaro_zero (morticiScale_strictAnti hs)
    (tendsto_morticiScale_zero hs) hx hquot).2
  have hprod := (tendsto_natCast_div_succ_rpow (s - 1)).mul hsc
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hinv_scale : (morticiScale s n)⁻¹ = ((n : ℝ) + 1) ^ (s - 1) := by
    rw [morticiScale, Real.rpow_neg hn1_pos.le, inv_inv]
  simp only [smul_eq_mul]
  rw [hinv_scale, Real.div_rpow hn_pos.le hn1_pos.le, ← mul_assoc,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn1_pos (s - 1)).ne']

/-- Extended-real convergence-acceleration lemma: if `x n → 0`, `s > 1`, and
`((n : ℝ) ^ s * (x n - x (n + 1)) : ℝ)` tends in `EReal` to `l : EReal`, then
`((n : ℝ) ^ (s - 1) * x n : ℝ)` tends in `EReal` to `l / ((s - 1 : ℝ) : EReal)`. -/
theorem mortici_tendsto_ereal {x : ℕ → ℝ} {s : ℝ} (hs : 1 < s)
    (hx : Filter.Tendsto x Filter.atTop (nhds 0)) {l : EReal}
    (hdiff : Filter.Tendsto
      (fun n : ℕ ↦ (((n : ℝ) ^ s * (x n - x (n + 1)) : ℝ) : EReal)) Filter.atTop (nhds l)) :
    Filter.Tendsto (fun n : ℕ ↦ (((n : ℝ) ^ (s - 1) * x n : ℝ) : EReal)) Filter.atTop
      (nhds (l / ((s - 1 : ℝ) : EReal))) := by
  have hs_pos : (0 : EReal) < ((s - 1 : ℝ) : EReal) := EReal.coe_pos.mpr (sub_pos.mpr hs)
  cases l with
  | bot =>
    rw [EReal.bot_div_of_pos_ne_top hs_pos (EReal.coe_ne_top _), EReal.tendsto_nhds_bot_iff_real]
    have hbot := EReal.tendsto_nhds_bot_iff_real.mp hdiff
    have hy_diff : ∀ M : ℝ, ∀ᶠ n : ℕ in atTop,
        M < (n : ℝ) ^ s * ((-x n) - (-x (n + 1))) := by
      intro M
      refine (hbot (-M)).mono fun n hn ↦ ?_
      rw [EReal.coe_lt_coe_iff] at hn
      linarith [show (n : ℝ) ^ s * (-x n - -x (n + 1)) =
        -((n : ℝ) ^ s * (x n - x (n + 1))) by ring]
    have htop := mortici_tendsto_top hs (by simpa using hx.neg) hy_diff
    intro R
    refine (htop (-R)).mono fun n hn ↦ ?_
    rw [EReal.coe_lt_coe_iff]
    linarith
  | coe r =>
    rw [← EReal.coe_div, EReal.tendsto_coe]
    exact mortici_tendsto hs hx (EReal.tendsto_coe.mp hdiff)
  | top =>
    rw [EReal.top_div_of_pos_ne_top hs_pos (EReal.coe_ne_top _), EReal.tendsto_nhds_top_iff_real]
    have htop_in : ∀ M : ℝ, ∀ᶠ n : ℕ in atTop, M < (n : ℝ) ^ s * (x n - x (n + 1)) := by
      intro M
      exact ((EReal.tendsto_nhds_top_iff_real.mp hdiff) M).mono fun _ hn ↦
        EReal.coe_lt_coe_iff.mp hn
    have htop := mortici_tendsto_top hs hx htop_in
    intro R
    exact (htop R).mono fun _ hn ↦ EReal.coe_lt_coe_iff.mpr hn

/-- Asymptotic big-O form of Mortici's lemma: if `x n → 0`, `s > 1`, and
`x n - x (n + 1) = O(n ^ (-s))`, then `x n = O(n ^ (-(s - 1)))`. -/
theorem mortici_isBigO_of_diff {x : ℕ → ℝ} {s : ℝ} (hs : 1 < s)
    (hx : Filter.Tendsto x Filter.atTop (nhds 0))
    (hdiff : (fun n : ℕ ↦ x n - x (n + 1)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-s))) :
    x =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(s - 1))) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hdiff
  set C₀ : ℝ := max C 0
  have hC₀_nonneg : 0 ≤ C₀ := le_max_right C 0
  have hs_pos : 0 < s - 1 := sub_pos.mpr hs
  have hscale_lower : ∀ᶠ n : ℕ in atTop,
      (s - 1) / 2 ≤ (n : ℝ) ^ s * (morticiScale s n - morticiScale s (n + 1)) :=
    ((tendsto_rpow_mul_morticiScale_diff s).eventually
      (lt_mem_nhds (by linarith : (s - 1) / 2 < s - 1))).mono fun _ h ↦ h.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and (hC.and hscale_lower))
  set M : ℝ := C₀ * (2 / (s - 1))
  have hbound : ∀ k ≥ N, |x k - x (k + 1)| ≤ M * (morticiScale s k - morticiScale s (k + 1)) := by
    intro k hk
    obtain ⟨hk1, hxk, hbk⟩ := hN k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hks_pos : 0 < (k : ℝ) ^ s := Real.rpow_pos_of_pos hk_pos s
    have hnorm_k : ‖(k : ℝ) ^ (-s)‖ = (k : ℝ) ^ (-s) :=
      Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le (-s))
    rw [Real.norm_eq_abs, hnorm_k] at hxk
    have hx_le : |x k - x (k + 1)| ≤ C₀ * (k : ℝ) ^ (-s) :=
      hxk.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hk_pos.le (-s)))
    have hinv_s : (k : ℝ) ^ (-s) ≤ (2 / (s - 1)) * (morticiScale s k - morticiScale s (k + 1)) := by
      have h1 : (s - 1) / 2 * (k : ℝ) ^ (-s) ≤ morticiScale s k - morticiScale s (k + 1) := by
        rw [Real.rpow_neg hk_pos.le, mul_inv_le_iff₀ hks_pos]
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / (s - 1))
      have h3 : 2 / (s - 1) * ((s - 1) / 2 * (k : ℝ) ^ (-s)) = (k : ℝ) ^ (-s) := by
        field_simp [hs_pos.ne']
      linarith
    calc |x k - x (k + 1)|
        ≤ C₀ * (k : ℝ) ^ (-s) := hx_le
      _ ≤ C₀ * ((2 / (s - 1)) * (morticiScale s k - morticiScale s (k + 1))) :=
          mul_le_mul_of_nonneg_left hinv_s hC₀_nonneg
      _ = M * (morticiScale s k - morticiScale s (k + 1)) := by dsimp only [M]; ring
  have hpos_tail := tail_le_of_diff_le hx (tendsto_morticiScale_zero hs)
    fun k hk ↦ (le_abs_self _).trans (hbound k hk)
  have hneg_tail := tail_le_of_diff_le (M := M) (by simpa using hx.neg)
    (tendsto_morticiScale_zero hs) fun k hk ↦ by
      have hk' := hbound k hk
      linarith [neg_le_abs (x k - x (k + 1))]
  refine Asymptotics.isBigO_iff.mpr ⟨M, eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
  have hn1 : 1 ≤ n := (hN n hn).1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hM_nonneg : 0 ≤ M := by dsimp only [M]; positivity
  have hscale_le : morticiScale s n ≤ (n : ℝ) ^ (-(s - 1)) := by
    rw [morticiScale]
    exact Real.rpow_le_rpow_of_nonpos hn_pos (by linarith) (neg_nonpos.mpr hs_pos.le)
  have hxn_pos : x n ≤ M * morticiScale s n := hpos_tail n hn
  have hxn_neg : -x n ≤ M * morticiScale s n := hneg_tail n hn
  have habs : |x n| ≤ M * morticiScale s n := abs_le.mpr ⟨by linarith, hxn_pos⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le (-(s - 1)))]
  exact habs.trans (mul_le_mul_of_nonneg_left hscale_le hM_nonneg)

end Papers.arxiv_1712_02107
