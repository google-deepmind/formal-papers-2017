module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. K. Panchal, Pravinkumar V. Dole, "Linear
   Canonical Transform On Boehmian Space", arXiv:1710.04864, https://arxiv.org/abs/1710.04864.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_04864.ErrataBasic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Errata Counterexamples for Delta-Sequence Bounds and Range Operations

Counterexamples for the missing uniform $L^1$ bound in $\bigtriangledown$ and the missing
normalization/chirp factor $\chi_A$ in the literal range-space lemmas and Theorem 3.4 of S. K.
Panchal and Pravinkumar V. Dole, *"Linear Canonical Transform On Boehmian Space"*
(`arXiv:1710.04864v1`).

## Main declarations

- `Papers.arxiv_1710_04864.deltaSeq_without_l1_bound_fails_lemma37_and_lemma24`:
  counterexample showing the missing uniform $L^1$ bound breaks both Lemma 3.4
  and Lemma 2.4 (lines 91–95).
- `Papers.arxiv_1710_04864.literal_lemma37_fails`: counterexample to literal Lemma 3.4
  (lines 132–134).
- `Papers.arxiv_1710_04864.literal_lemma36_fails`: counterexample to literal Lemma 3.6
  (lines 137–140).
- `Papers.arxiv_1710_04864.literal_lemma35_fails`: counterexample to literal Lemma 3.5
  (lines 135–136).
- `Papers.arxiv_1710_04864.literal_thm4_fails`: counterexample to literal Theorem 3.4 (line 176).

## Source correspondence

- `main.tex`: Section 2 lines 91–95; Section 3 lines 127–140,
  176. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_1710_04864

open MeasureTheory Complex Filter Set Topology
open scoped Real ENNReal FourierTransform Matrix.SpecialLinearGroup

/-! ### 1. Missing uniform $L^1$ bound in $\bigtriangledown$ (lines 91–95) -/

private lemma bump3_scaled_eq_zero {m c t : ℝ} (hm : 0 < m)
    (hc : 1 / 4 ≤ c) (hc' : c ≤ 7 / 4) (ht : t ∉ Icc (0 : ℝ) (2 / m)) :
    smoothDeltaBump 3 (t * m - c) = 0 := by
  refine smoothDeltaBump_eq_zero_of_lt 3 ?_
  have h4 : 1 / (((3 : ℕ) : ℝ) + 1) = 1 / 4 := by norm_num
  rw [h4]; rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with ht0 | ht2
  · have : t * m < 0 := mul_neg_of_neg_of_pos ht0 hm; rw [abs_of_neg (by linarith)]; linarith
  · have : 2 < t * m := (div_lt_iff₀ hm).mp ht2; rw [abs_of_nonneg (by linarith)]; linarith

private lemma bump3_scaled_supp {m c : ℝ} (hm : m ≠ 0) :
    HasCompactSupport (fun t : ℝ ↦ smoothDeltaBump 3 (t * m - c)) :=
  (smoothDeltaBump_hasCompactSupport 3).comp_homeomorph
    ((Homeomorph.mulRight₀ m hm).trans (Homeomorph.addRight (-c)))

private lemma continuous_bump3_scaled (m c : ℝ) :
    Continuous (fun t : ℝ ↦ smoothDeltaBump 3 (t * m - c)) :=
  (smoothDeltaBump_contDiff 3).continuous.comp
    ((continuous_id.mul continuous_const).sub continuous_const)

private def dipoleProfile (n : ℕ) (t : ℝ) : ℝ :=
  ((n : ℝ) + 1) ^ 3 *
    (smoothDeltaBump 3 (t * ((n : ℝ) + 1) - 1 / 2) -
      smoothDeltaBump 3 (t * ((n : ℝ) + 1) - 3 / 2))

private def dipoleMap (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (n : ℕ) :
    CompactlySupportedContinuousMap ℝ ℂ where
  toFun t := lctChirp (-(paramA A / paramB A)) t * (dipoleProfile n t : ℂ)
  continuous_toFun := (continuous_lctChirp _).mul (Complex.continuous_ofReal.comp
    (continuous_const.mul ((continuous_bump3_scaled _ _).sub (continuous_bump3_scaled _ _))))
  hasCompactSupport' := by
    have hm : ((n : ℝ) + 1) ≠ 0 := by positivity
    exact (((bump3_scaled_supp hm (c := 1 / 2)).sub (bump3_scaled_supp hm (c := 3 / 2))).mul_left
      (f := fun _ ↦ ((n : ℝ) + 1) ^ 3) |>.comp_left Complex.ofReal_zero).mul_left

private lemma lctChi_mul_lctFun_dipoleMap_lower {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) (n : ℕ) {u : ℝ}
    (hu : u ∈ Icc (min (paramB A / 2) (paramB A)) (max (paramB A / 2) (paramB A))) :
    ((n : ℝ) + 1) / (2 * Real.pi) ≤
      ‖lctChi A u * lctFun A (L12.ofCompactContinuous (dipoleMap A n)) u‖ := by
  let m : ℝ := (n : ℝ) + 1; have hm : 1 ≤ m := by dsimp only [m]; linarith
  have hm_pos : 0 < m := by positivity
  let g₁ : ℝ → ℂ := fun t ↦
    Complex.exp (-((u / paramB A * t : ℝ) : ℂ) * I) * (smoothDeltaBump 3 (t * m - 1 / 2) : ℂ)
  let g₂ : ℝ → ℂ := fun t ↦
    Complex.exp (-((u / paramB A * t : ℝ) : ℂ) * I) * (smoothDeltaBump 3 (t * m - 3 / 2) : ℂ)
  have hg_int : ∀ c : ℝ, Integrable (fun t : ℝ ↦
      Complex.exp (-((u / paramB A * t : ℝ) : ℂ) * I) *
        (smoothDeltaBump 3 (t * m - c) : ℂ)) volume := fun c ↦
    ((Complex.continuous_exp.comp (by fun_prop)).mul (Complex.continuous_ofReal.comp
      (continuous_bump3_scaled m c))).integrable_of_hasCompactSupport
      ((bump3_scaled_supp hm_pos.ne').comp_left Complex.ofReal_zero).mul_left
  have hshift : ∫ t : ℝ, g₂ t =
      Complex.exp (-((u / (paramB A * m) : ℝ) : ℂ) * I) * ∫ t : ℝ, g₁ t := by
    rw [← integral_add_right_eq_self g₂ (1 / m), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only [g₂, g₁]
    rw [show (t + 1 / m) * m - 3 / 2 = t * m - 1 / 2 by field_simp [hm_pos.ne']; ring,
      ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; field_simp [hb, hm_pos.ne']; ring
  have heval : lctChi A u * lctFun A (L12.ofCompactContinuous (dipoleMap A n)) u =
      ((m ^ 3 : ℝ) : ℂ) * (1 - Complex.exp (-((u / (paramB A * m) : ℝ) : ℂ) * I)) *
        ∫ t : ℝ, g₁ t := by
    rw [lctChi_mul_lctFun_deltaSeq_eq_fourier hb, Real.fourier_real_eq]
    have hae : (fun t : ℝ ↦ Real.fourierChar (-(t * (u / (2 * Real.pi * paramB A)))) •
        (lctChirp (paramA A / paramB A) t *
          (L12.ofCompactContinuous (dipoleMap A n) : ℝ → ℂ) t)) =ᵐ[volume]
        fun t : ℝ ↦ ((m ^ 3 : ℝ) : ℂ) * (g₁ t - g₂ t) := by
      filter_upwards [L12.coeFn_ofCompactContinuous (dipoleMap A n)] with t ht
      rw [ht]; change Real.fourierChar _ • (lctChirp _ t * (lctChirp _ t * _)) = _
      rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, ← mul_assoc (lctChirp _ t),
        lctChirp_mul_neg, one_mul]
      have hexp : Complex.exp (↑(2 * Real.pi * -(t * (u / (2 * Real.pi * paramB A)))) * I) =
          Complex.exp (-((u / paramB A * t : ℝ) : ℂ) * I) := by
        congr 2; have hpi := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hb' := Complex.ofReal_ne_zero.mpr hb; push_cast; field_simp [hpi, hb']
      rw [hexp]; dsimp only [dipoleProfile, g₁, g₂, m]; push_cast; ring
    rw [integral_congr_ae hae, integral_const_mul, integral_sub (hg_int _) (hg_int _), hshift]
    ring
  have hu_ratio : 1 / 2 ≤ u / paramB A ∧ u / paramB A ≤ 1 := by
    rcases lt_or_gt_of_ne hb with hneg | hpos
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hu
      exact ⟨(le_div_iff_of_neg hneg).mpr (by linarith [hu.2]),
        (div_le_iff_of_neg hneg).mpr (by linarith [hu.1])⟩
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hu
      exact ⟨(le_div_iff₀ hpos).mpr (by linarith [hu.1]),
        (div_le_iff₀ hpos).mpr (by linarith [hu.2])⟩
  have hθ_ge : 1 / (2 * m) ≤ u / (paramB A * m) := by
    rw [← div_div, ← div_div]; exact div_le_div_of_nonneg_right hu_ratio.1 hm_pos.le
  have hθ_le : u / (paramB A * m) ≤ 1 / m := by
    rw [← div_div]; exact div_le_div_of_nonneg_right hu_ratio.2 hm_pos.le
  have hθ_nn : 0 ≤ u / (paramB A * m) := (by positivity : (0 : ℝ) ≤ 1 / (2 * m)).trans hθ_ge
  have hθ_pi : u / (paramB A * m) ≤ Real.pi / 2 :=
    hθ_le.trans ((div_le_self zero_le_one hm).trans (by linarith [Real.two_le_pi]))
  have hfac1 : 1 / (Real.pi * m) ≤
      ‖1 - Complex.exp (-((u / (paramB A * m) : ℝ) : ℂ) * I)‖ := by
    have him : |(1 - Complex.exp (-((u / (paramB A * m) : ℝ) : ℂ) * I)).im| =
        Real.sin (u / (paramB A * m)) := by
      rw [← Complex.ofReal_neg, Complex.sub_im, Complex.one_im, zero_sub,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn (by linarith [Real.pi_pos]))]
    calc 1 / (Real.pi * m) = (2 / Real.pi) * (1 / (2 * m)) := by
          field_simp [Real.pi_ne_zero, hm_pos.ne']
      _ ≤ (2 / Real.pi) * (u / (paramB A * m)) := mul_le_mul_of_nonneg_left hθ_ge (by positivity)
      _ ≤ Real.sin (u / (paramB A * m)) := Real.mul_le_sin hθ_nn hθ_pi
      _ = _ := him.symm
      _ ≤ _ := Complex.abs_im_le_norm _
  have hfac2 : 1 / (2 * m) ≤ ‖∫ t : ℝ, g₁ t‖ := by
    have hre : (∫ t : ℝ, g₁ t).re =
        ∫ t : ℝ, Real.cos (u / paramB A * t) * smoothDeltaBump 3 (t * m - 1 / 2) := by
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (hg_int _)]
      refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only [g₁, Complex.reCLM_apply]
      rw [← Complex.ofReal_neg, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Real.cos_neg]
    have hint_b : ∫ t : ℝ, smoothDeltaBump 3 (t * m - 1 / 2) = 1 / m := by
      rw [Measure.integral_comp_mul_right (fun x ↦ smoothDeltaBump 3 (x - 1 / 2)) m,
        integral_sub_right_eq_self (smoothDeltaBump 3) (1 / 2), abs_of_pos (inv_pos.mpr hm_pos),
        smul_eq_mul, smoothDeltaBump_integral 3, mul_one, one_div]
    have hmono : ∫ t : ℝ, (1 / 2 : ℝ) * smoothDeltaBump 3 (t * m - 1 / 2) ≤
        ∫ t : ℝ, Real.cos (u / paramB A * t) * smoothDeltaBump 3 (t * m - 1 / 2) := by
      refine integral_mono
        ((continuous_const.mul (continuous_bump3_scaled m (1 / 2))).integrable_of_hasCompactSupport
          ((bump3_scaled_supp hm_pos.ne').mul_left (f := fun _ ↦ (1 / 2 : ℝ))))
        (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          (continuous_bump3_scaled m (1 / 2))).integrable_of_hasCompactSupport
          (bump3_scaled_supp hm_pos.ne').mul_left) fun t ↦ ?_
      by_cases hb0 : smoothDeltaBump 3 (t * m - 1 / 2) = 0
      · rw [hb0, mul_zero, mul_zero]
      · have hsupp : |t * m - 1 / 2| ≤ 1 / 4 := by
          by_contra hgt
          have h4 : 1 / (((3 : ℕ) : ℝ) + 1) = 1 / 4 := by norm_num
          exact hb0 (smoothDeltaBump_eq_zero_of_lt 3 (by linarith [lt_of_not_ge hgt]))
        rw [abs_le] at hsupp
        have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_left (by linarith) hm_pos
        have ht1 : t ≤ 1 / m := (le_div_iff₀ hm_pos).mpr (by linarith)
        have harg1 : (u / paramB A * t) ^ 2 ≤ 1 := by
          have h0 : 0 ≤ u / paramB A * t := mul_nonneg (by linarith [hu_ratio.1]) ht0
          have hle : u / paramB A * t ≤ 1 := (mul_le_mul hu_ratio.2 ht1 ht0 zero_le_one).trans
            (by simpa [one_mul] using div_le_self zero_le_one hm)
          nlinarith
        exact mul_le_mul_of_nonneg_right
          (by linarith [Real.one_sub_sq_div_two_le_cos (x := u / paramB A * t)])
          (smoothDeltaBump_nonneg 3 _)
    have hlow_re : 1 / (2 * m) ≤ (∫ t : ℝ, g₁ t).re := by
      rw [hre, show (1 / (2 * m) : ℝ) = (1 / 2) * (1 / m) by field_simp [hm_pos.ne'],
        ← hint_b, ← integral_const_mul]
      exact hmono
    exact hlow_re.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [heval, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc m / (2 * Real.pi) = m ^ 3 * (1 / (Real.pi * m)) * (1 / (2 * m)) := by
        field_simp [Real.pi_ne_zero, hm_pos.ne']
    _ ≤ _ := by gcongr

/-- Counterexample to lines 91–95: without a uniform $L^1$ bound, a sequence satisfying all
other conditions of $\bigtriangledown$ fails both Lemma 3.4 (`\label{lemma3.7}`) & Lemma 2.4. -/
theorem deltaSeq_without_l1_bound_fails_lemma37_and_lemma24
    {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0) :
    ∃ δ : ℕ → L12, (∀ n : ℕ, HasCompactContinuousRep (δ n)) ∧
      (∀ n : ℕ, ∫ t : ℝ, lctChirp (paramA A / paramB A) t * δ n t = 1) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ ↦ ∫ t in {t : ℝ | ε < |t|}, ‖δ n t‖) atTop (𝓝 0)) ∧
      (¬ ∃ M : ℝ, ∀ n : ℕ, ∫ t : ℝ, ‖δ n t‖ ≤ M) ∧
      (¬ Tendsto (fun n ↦ lctChi A (paramB A) * lctFun A (δ n) (paramB A)) atTop (𝓝 1)) ∧
      (¬ Tendsto (fun n ↦ L12.lctConv A (l12Gauss A) (δ n)) atTop (𝓝 (l12Gauss A))) := by
  let δMap : ℕ → CompactlySupportedContinuousMap ℝ ℂ := fun n ↦
    ⟨⟨fun t ↦ smoothDeltaMap A n t + dipoleMap A n t,
      (smoothDeltaMap A n).continuous.add (dipoleMap A n).continuous⟩,
      (smoothDeltaMap A n).hasCompactSupport.add (dipoleMap A n).hasCompactSupport⟩
  let δ : ℕ → L12 := fun n ↦ L12.ofCompactContinuous (δMap n)
  have hδ_add : ∀ n, δ n = smoothDeltaSeq A n + L12.ofCompactContinuous (dipoleMap A n) := fun n ↦
    L12.ext_ae ((L12.coeFn_ofCompactContinuous (δMap n)).trans (by
      filter_upwards
        [L12.coeFn_add (smoothDeltaSeq A n) (L12.ofCompactContinuous (dipoleMap A n)),
          coeFn_smoothDeltaSeq A n, L12.coeFn_ofCompactContinuous (dipoleMap A n)] with t h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3]; rfl))
  let K : Set ℝ := Icc (min (paramB A / 2) (paramB A)) (max (paramB A / 2) (paramB A))
  have hlower_K : ∀ n : ℕ, ∀ u ∈ K, ((n : ℝ) + 1) / (2 * Real.pi) - 1 ≤
      ‖lctChi A u * lctFun A (δ n) u‖ := fun n u hu ↦ by
    have hsplit : lctChi A u * lctFun A (δ n) u = lctChi A u * lctFun A (smoothDeltaSeq A n) u +
        lctChi A u * lctFun A (L12.ofCompactContinuous (dipoleMap A n)) u := by
      rw [hδ_add n, lctFun_congr_ae hb (L12.coeFn_add _ _) u,
        lctFun_add (smoothDeltaSeq A n).integrable (L12.ofCompactContinuous _).integrable,
        Pi.add_apply, mul_add]
    have hsm : ‖lctChi A u * lctFun A (smoothDeltaSeq A n) u‖ ≤ 1 := by
      refine (norm_lctChi_mul_lctFun_le hb _ _).trans ?_
      have hae : (fun t : ℝ ↦ ‖smoothDeltaSeq A n t‖) =ᵐ[volume] smoothDeltaBump n := by
        filter_upwards [coeFn_smoothDeltaSeq A n] with t ht
        rw [ht, smoothDeltaMap_apply, norm_mul, norm_lctChirp, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (smoothDeltaBump_nonneg n t)]
      rw [integral_congr_ae hae, smoothDeltaBump_integral]
    have hdip := lctChi_mul_lctFun_dipoleMap_lower hb n hu
    have htri := norm_sub_le (lctChi A u * lctFun A (δ n) u)
      (lctChi A u * lctFun A (smoothDeltaSeq A n) u)
    rw [show lctChi A u * lctFun A (δ n) u - lctChi A u * lctFun A (smoothDeltaSeq A n) u =
      lctChi A u * lctFun A (L12.ofCompactContinuous (dipoleMap A n)) u by
      linear_combination hsplit] at htri
    linarith
  have hb_in : paramB A ∈ K := ⟨min_le_right _ _, le_max_right _ _⟩
  refine ⟨δ, fun n ↦ hasCompactContinuousRep_ofCompactContinuous (δMap n), ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have hadd : (fun t : ℝ ↦ lctChirp (paramA A / paramB A) t * δ n t) =ᵐ[volume]
        fun t : ℝ ↦ lctChirp (paramA A / paramB A) t * smoothDeltaSeq A n t +
          (dipoleProfile n t : ℂ) := by
      filter_upwards [L12.coeFn_ofCompactContinuous (δMap n), coeFn_smoothDeltaSeq A n]
        with t h1 h2
      rw [h1, h2]; dsimp only [δMap, dipoleMap]
      change lctChirp _ t * (_ + lctChirp _ t * _) = lctChirp _ t * _ + _
      rw [mul_add, ← mul_assoc (lctChirp _ t), lctChirp_mul_neg, one_mul]
    have hm_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hdip_int' : Integrable (fun t : ℝ ↦ (dipoleProfile n t : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp ((continuous_const.mul ((continuous_bump3_scaled _ _).sub
        (continuous_bump3_scaled _ _))).integrable_of_hasCompactSupport
        (((bump3_scaled_supp hm_pos.ne').sub (bump3_scaled_supp hm_pos.ne')).mul_left
          (f := fun _ ↦ ((n : ℝ) + 1) ^ 3)))
    have hdip_int : ∫ t : ℝ, (dipoleProfile n t : ℂ) = 0 := by
      rw [integral_complex_ofReal]; dsimp only [dipoleProfile]
      rw [integral_const_mul, integral_sub
        ((continuous_bump3_scaled ((n : ℝ) + 1) (1 / 2)).integrable_of_hasCompactSupport
          (bump3_scaled_supp hm_pos.ne'))
        ((continuous_bump3_scaled ((n : ℝ) + 1) (3 / 2)).integrable_of_hasCompactSupport
          (bump3_scaled_supp hm_pos.ne')),
        Measure.integral_comp_mul_right (fun x ↦ smoothDeltaBump 3 (x - 1 / 2)) ((n : ℝ) + 1),
        Measure.integral_comp_mul_right (fun x ↦ smoothDeltaBump 3 (x - 3 / 2)) ((n : ℝ) + 1),
        integral_sub_right_eq_self (smoothDeltaBump 3) (1 / 2),
        integral_sub_right_eq_self (smoothDeltaBump 3) (3 / 2), sub_self, mul_zero,
        Complex.ofReal_zero]
    rw [integral_congr_ae hadd,
      integral_add (integrable_chirp_mul _ (smoothDeltaSeq A n).integrable) hdip_int',
      (mem_deltaSeqSet_iff.mp (smoothDeltaSeq_mem_deltaSeqSet A)).integral_chirp_eq_one n,
      hdip_int, add_zero]
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    have hev : ∀ᶠ n : ℕ in atTop, ∫ t in {t : ℝ | ε < |t|}, ‖δ n t‖ = 0 := by
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ integral_eq_zero_of_ae ?_⟩
      have h1le : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      have h2le : 2 / ((n : ℝ) + 1) < ε := by
        rw [show 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) by ring]; linarith
      filter_upwards
        [ae_restrict_mem (measurableSet_lt measurable_const continuous_abs.measurable),
          ae_restrict_of_ae (L12.coeFn_ofCompactContinuous (δMap n))] with t hgt ht
      have hs : smoothDeltaMap A n t = 0 := by
        have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
        rw [smoothDeltaMap_apply, smoothDeltaBump_eq_zero_of_lt n (by linarith),
          Complex.ofReal_zero, mul_zero]
      have hnot : t ∉ Icc (0 : ℝ) (2 / ((n : ℝ) + 1)) := fun hm ↦ by
        rw [← abs_of_nonneg hm.1] at hm; linarith [hm.2]
      have hd : dipoleMap A n t = 0 := by
        change lctChirp _ t * (((n : ℝ) + 1) ^ 3 * (_ - _) : ℝ) = 0
        rw [bump3_scaled_eq_zero (by positivity) (by norm_num) (by norm_num) hnot,
          bump3_scaled_eq_zero (by positivity) (by norm_num) (by norm_num) hnot,
          sub_self, mul_zero, Complex.ofReal_zero, mul_zero]
      rw [ht]; change ‖smoothDeltaMap A n t + dipoleMap A n t‖ = 0; rw [hs, hd, add_zero, norm_zero]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · rintro ⟨M, hM⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi * (max M 0 + 2))
    have hlow := (hlower_K N (paramB A) hb_in).trans (norm_lctChi_mul_lctFun_le hb _ _)
    have hgt : max M 0 + 2 < ((N : ℝ) + 1) / (2 * Real.pi) := by
      rw [lt_div_iff₀ Real.two_pi_pos]; linarith
    linarith [hM N, le_max_left M 0]
  · intro htend
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * Real.pi * 4)
    let N := max N₀ N₁
    have hlt := hN₀ N (le_max_left _ _); rw [dist_eq_norm] at hlt
    have hup := (norm_sub_norm_le (lctChi A (paramB A) * lctFun A (δ N) (paramB A)) 1).trans_lt hlt
    rw [norm_one] at hup
    have hgt : (4 : ℝ) ≤ ((N : ℝ) + 1) / (2 * Real.pi) := by
      rw [le_div_iff₀ Real.two_pi_pos]
      have : (N₁ : ℝ) ≤ N := by exact_mod_cast le_max_right N₀ N₁
      linarith
    linarith [hlower_K N (paramB A) hb_in]
  · intro htend
    rw [L12.tendsto_iff_tendsto_toLpTwo] at htend
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
    let cg : ℝ := ‖MeasureTheory.lctNormConst (paramB A)‖ * Real.sqrt Real.pi *
      Real.exp (-(Real.pi ^ 2))
    have hcg : 0 < cg := mul_pos (mul_pos (norm_pos_iff.mpr (lctNormConst_ne_zero hb))
      (Real.sqrt_pos.mpr Real.pi_pos)) (Real.exp_pos _)
    have hK_vol : volume K = ENNReal.ofReal (|paramB A| / 2) := by
      rw [Real.volume_Icc, max_sub_min_eq_abs, show paramB A - paramB A / 2 = paramB A / 2 by ring,
        abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have hK_pos : 0 < (volume K).toReal ^ (1 / 2 : ℝ) := by
      rw [hK_vol, ENNReal.toReal_ofReal (by positivity)]
      exact Real.rpow_pos_of_pos (div_pos (abs_pos.mpr hb) two_pos) _
    have hg_low : ∀ u ∈ K, cg ≤ ‖lctFun A (l12Gauss A) u‖ := fun u hu ↦ by
      dsimp only [K] at hu
      have hu_abs : |u| ≤ |paramB A| := by
        rcases lt_or_gt_of_ne hb with hneg | hpos
        · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hu
          rw [abs_of_neg hneg, abs_of_nonpos (by linarith [hu.2])]; linarith [hu.1]
        · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hu
          rw [abs_of_pos hpos, abs_of_nonneg (by linarith [hu.1])]; exact hu.2
      rw [lctFun_congr_ae hb (coeFn_l12Gauss A) u, lctFun_gaussChirpFun hb u, norm_mul,
        norm_mul, norm_lctChirp, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), ← Complex.ofReal_pow, ← Complex.ofReal_pow,
        ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have h1 : |u / (2 * Real.pi * paramB A)| ≤ 1 := by
        rw [abs_div, abs_mul, abs_of_pos Real.two_pi_pos, div_le_one (by positivity)]
        exact hu_abs.trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi]))
      have h1_sq : (u / (2 * Real.pi * paramB A)) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (u / (2 * Real.pi * paramB A))]
      have hexp : Real.exp (-(Real.pi ^ 2)) ≤
          Real.exp (-(Real.pi ^ 2) * (u / (2 * Real.pi * paramB A)) ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg Real.pi])
      dsimp only [cg]
      rw [mul_assoc ‖MeasureTheory.lctNormConst (paramB A)‖]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg Real.pi))
        (norm_nonneg (MeasureTheory.lctNormConst (paramB A)))
    let M0 : ℝ := ‖(l12Gauss A).toLpTwo‖ + 1
    obtain ⟨N₁, hN₁⟩ :=
      exists_nat_gt (2 * Real.pi * (M0 / (cg * (volume K).toReal ^ (1 / 2 : ℝ)) + 2))
    let N := max N₀ N₁; let C : ℝ := cg * (((N : ℝ) + 1) / (2 * Real.pi) - 1)
    have hdiv :
        M0 / (cg * (volume K).toReal ^ (1 / 2 : ℝ)) + 2 ≤ ((N : ℝ) + 1) / (2 * Real.pi) := by
      rw [le_div_iff₀ Real.two_pi_pos]
      have : (N₁ : ℝ) ≤ N := by exact_mod_cast le_max_right N₀ N₁
      linarith
    have hM0_nn : 0 ≤ M0 / (cg * (volume K).toReal ^ (1 / 2 : ℝ)) := by positivity
    have hCpos : 0 < C := mul_pos hcg (by linarith)
    have hbig : M0 < C * (volume K).toReal ^ (1 / 2 : ℝ) := by
      have : M0 = cg * (M0 / (cg * (volume K).toReal ^ (1 / 2 : ℝ))) *
          (volume K).toReal ^ (1 / 2 : ℝ) := by field_simp [hcg.ne', hK_pos.ne']
      rw [this]; dsimp only [C]; gcongr; linarith
    have hconv_low : ∀ u ∈ K, C ≤ ‖lctFun A (L12.lctConv A (l12Gauss A) (δ N)) u‖ := fun u hu ↦ by
      rw [lctFun_congr_ae hb (L12.coeFn_lctConv A (l12Gauss A) (δ N)) u,
        lctFun_lctConvFun hb (l12Gauss A).integrable (δ N).integrable u,
        show lctChi A u * lctFun A (l12Gauss A) u * lctFun A (δ N) u =
          lctFun A (l12Gauss A) u * (lctChi A u * lctFun A (δ N) u) by ring, norm_mul]
      exact mul_le_mul (hg_low u hu) (hlower_K N u hu) (by linarith) (norm_nonneg _)
    have heq_eLp : eLpNorm (fun u ↦ ‖lctFun A (L12.lctConv A (l12Gauss A) (δ N)) u‖) 2 volume =
        eLpNorm (MeasureTheory.lct1DLIE A (L12.lctConv A (l12Gauss A) (δ N)).toLpTwo :
          ℝ → ℂ) 2 volume := by
      rw [eLpNorm_norm]
      · exact eLpNorm_congr_ae (coeFn_lct1DLIE_of_l12 A _).symm
      · exact (continuous_lctFun hb
          (L12.lctConv A (l12Gauss A) (δ N)).integrable).aestronglyMeasurable
    have hle_eLp : ENNReal.ofReal C * (volume K) ^ (1 / 2 : ℝ) ≤
        eLpNorm (MeasureTheory.lct1DLIE A (L12.lctConv A (l12Gauss A) (δ N)).toLpTwo :
          ℝ → ℂ) 2 volume := by
      rw [show ENNReal.ofReal C * (volume K) ^ (1 / 2 : ℝ) =
        eLpNorm (K.indicator fun _ : ℝ ↦ C) 2 volume by
        rw [eLpNorm_indicator_const measurableSet_Icc.nullMeasurableSet (by norm_num)
          ENNReal.ofNat_ne_top, Real.eNorm_eq_ofReal_abs, abs_of_pos hCpos, ENNReal.toReal_ofNat],
        ← heq_eLp]
      refine eLpNorm_mono_real (continuous_const.aestronglyMeasurable.indicator measurableSet_Icc)
        fun u ↦ ?_
      by_cases hu : u ∈ K
      · rw [Set.indicator_of_mem hu, Real.norm_eq_abs, abs_of_pos hCpos]; exact hconv_low u hu
      · rw [Set.indicator_of_notMem hu, norm_zero]; exact norm_nonneg _
    have htoReal := ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hle_eLp
    rw [← Lp.norm_def, (MeasureTheory.lct1DLIE A).norm_map, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hCpos.le, ← ENNReal.toReal_rpow] at htoReal
    have hlt := hN₀ N (le_max_left _ _); rw [dist_eq_norm] at hlt
    have hup := (norm_sub_norm_le
      (L12.lctConv A (l12Gauss A) (δ N)).toLpTwo (l12Gauss A).toLpTwo).trans_lt hlt
    linarith

/-! ### 2. Missing $\chi_A$ factor in literal Lemmas 3.4–3.6 & Theorem 3.4 (lines 127–140, 176)
-/

/-- Counterexample to literal Lemma 3.4 (`\label{lemma3.7}`, lines 132–134). -/
theorem literal_lemma37_fails {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0) :
    ¬ Tendsto (fun n ↦ lctFun A (smoothDeltaSeq A n) 0) atTop (𝓝 (1 : ℂ)) ∧
    ¬ TendstoUniformlyOn (fun n u ↦ lctFun A (smoothDeltaSeq A n) u) (fun _ ↦ (1 : ℂ))
      atTop (Icc (-1 : ℝ) 1) := by
  have h0 := lctFun_deltaSeq_zero hb (mem_deltaSeqSet_iff.mp (smoothDeltaSeq_mem_deltaSeqSet A))
  have hnot : ¬ Tendsto (fun n ↦ lctFun A (smoothDeltaSeq A n) 0) atTop (𝓝 (1 : ℂ)) := fun ht ↦
    lctNormConst_ne_one hb (tendsto_nhds_unique (by simp only [h0]; exact tendsto_const_nhds) ht)
  exact ⟨hnot, fun hunif ↦ hnot (hunif.tendsto_at (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1))⟩

/-- Counterexample to literal Lemma 3.6 (lines 137–140). -/
theorem literal_lemma36_fails {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0) :
    ¬ ∃ ψ ∈ deltaRangeSeqSet A hb, ∀ (n : ℕ) (u : ℝ),
      (ψ n : ℝ → ℂ) u =
        lctC0L2 A hb (smoothDeltaSeq A n) u * lctC0L2 A hb (smoothDeltaSeq A n) u := by
  rintro ⟨ψ, hψ, heq⟩; rw [mem_deltaRangeSeqSet_iff] at hψ; rcases hψ with ⟨δ, hδ, rfl⟩
  have hval := heq 0 0; change lctC0L2 A hb (δ 0) 0 = _ at hval
  simp only [lctC0L2_apply, lctFun_deltaSeq_zero hb (mem_deltaSeqSet_iff.mp hδ) 0,
    lctFun_deltaSeq_zero hb (mem_deltaSeqSet_iff.mp (smoothDeltaSeq_mem_deltaSeqSet A)) 0] at hval
  have hfac : MeasureTheory.lctNormConst (paramB A) *
      (1 - MeasureTheory.lctNormConst (paramB A)) = 0 := by linear_combination hval
  rcases mul_eq_zero.mp hfac with hz | h1
  · exact lctNormConst_ne_zero hb hz
  · exact lctNormConst_ne_one hb (sub_eq_zero.mp h1).symm

/-- Counterexample to literal Lemma 3.5 (lines 135–136). -/
theorem literal_lemma35_fails {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0) :
    ¬ Tendsto (fun n ↦ c0MulLpTwo (lctC0L2 A hb (smoothDeltaSeq A n)).toZeroAtInfty
        (MeasureTheory.lct1DLIE A (smoothDeltaSeq A 0).toLpTwo))
      atTop (𝓝 (MeasureTheory.lct1DLIE A (smoothDeltaSeq A 0).toLpTwo)) := by
  intro htend
  let g := MeasureTheory.lct1DLIE A (smoothDeltaSeq A 0).toLpTwo
  let C : ℝ := (2 * Real.pi * |paramB A|) ^ (1 / 2 : ℝ); have hC : 0 ≤ C := by positivity
  have hmem_chi : MemLp (fun u ↦ lctChi A u * g u) 2 volume :=
    MemLp.mono' ((Lp.memLp g).norm.const_mul C)
      ((continuous_lctChi A).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
      (.of_forall fun u ↦ by change ‖lctChi A u * g u‖ ≤ C * ‖g u‖; rw [norm_mul, norm_lctChi hb u])
  let gChi : Lp ℂ 2 (volume : Measure ℝ) := hmem_chi.toLp (fun u ↦ lctChi A u * g u)
  let fN : ℕ → C0L2With A hb := fun n ↦ ⟨lctC0L2 A hb (smoothDeltaSeq A n)⟩
  have hdist_le : ∀ n : ℕ, ‖fN n • g - gChi‖ ≤
      C * ‖c0MulLpTwo (lctC0L2 A hb (smoothDeltaSeq A n)).toZeroAtInfty g - g‖ := fun n ↦ by
    let x := c0MulLpTwo (lctC0L2 A hb (smoothDeltaSeq A n)).toZeroAtInfty g
    let y := fN n • g - gChi; let d := x - g
    have hle : eLpNorm (y : ℝ → ℂ) 2 volume ≤ ENNReal.ofReal C * eLpNorm (d : ℝ → ℂ) 2 volume := by
      calc eLpNorm (y : ℝ → ℂ) 2 volume
        _ = eLpNorm (fun u ↦ lctChi A u * (d : ℝ → ℂ) u) 2 volume := by
            refine eLpNorm_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (fN n • g) gChi,
              coeFn_chirpMulLpTwo A (lctC0L2 A hb (smoothDeltaSeq A n)).toZeroAtInfty g,
              hmem_chi.coeFn_toLp, coeFn_c0MulLpTwo _ g, Lp.coeFn_sub x g]
              with u h1 h2 h3 h4 h5
            dsimp only [y, d]; rw [h1, Pi.sub_apply, h3, h5, Pi.sub_apply]
            have h2' : ((fN n • g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) u =
                lctChi A u * ((lctC0L2 A hb (smoothDeltaSeq A n)).toZeroAtInfty u * g u) := by
              change (chirpMulLpTwo A _ g : ℝ → ℂ) u = _; rw [h2]; ring
            rw [h2', ← h4]; ring
        _ ≤ eLpNorm (C • fun u ↦ ‖(d : ℝ → ℂ) u‖) 2 volume := by
            refine eLpNorm_mono_real ((continuous_lctChi A).aestronglyMeasurable.mul
              (Lp.aestronglyMeasurable d)) fun u ↦ ?_
            rw [norm_mul, norm_lctChi hb u, Pi.smul_apply, smul_eq_mul]
        _ = ENNReal.ofReal C * eLpNorm (d : ℝ → ℂ) 2 volume := by
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hC, eLpNorm_norm]
            exact Lp.aestronglyMeasurable d
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) hle
    rwa [← Lp.norm_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ← Lp.norm_def] at htr
  have ht1 : Tendsto (fun n ↦ fN n • g) atTop (𝓝 gChi) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hdist_le (by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp htend))
  have ht2 := tendsto_chirpMulLpTwo_deltaRange hb
    (mem_deltaRangeSeqSet_iff.mpr ⟨smoothDeltaSeq A, smoothDeltaSeq_mem_deltaSeqSet A, rfl⟩)
    (tendsto_const_nhds (x := g))
  have hae : (fun u : ℝ ↦ (lctChi A u - 1) * lctFun A (smoothDeltaSeq A 0) u) =ᵐ[volume] 0 := by
    filter_upwards [hmem_chi.coeFn_toLp, Lp.ext_iff.mp (tendsto_nhds_unique ht1 ht2),
      coeFn_lct1DLIE_of_l12 A _] with u h1 h2 h3
    change (gChi : ℝ → ℂ) u = lctChi A u * g u at h1
    rw [h2, h3] at h1; simp only [Pi.zero_apply]; linear_combination -h1
  have hzero_all := congrFun ((((continuous_lctChi A).sub continuous_const).mul
    (continuous_lctFun hb (smoothDeltaSeq A 0).integrable)).ae_eq_iff_eq volume
    continuous_zero |>.mp hae) 0
  have hchi0 : lctChi A 0 - 1 ≠ 0 := by
    rw [lctChi_apply, lctChirp_zero_right, mul_one, sub_ne_zero]
    intro h1; have hmul := lctNormConst_mul_lctConvConst hb; rw [h1, mul_one] at hmul
    exact lctNormConst_ne_one hb hmul
  have hlct0 : lctFun A (smoothDeltaSeq A 0) 0 ≠ 0 := by
    rw [lctFun_deltaSeq_zero hb (mem_deltaSeqSet_iff.mp (smoothDeltaSeq_mem_deltaSeqSet A)) 0]
    exact lctNormConst_ne_zero hb
  exact mul_ne_zero hchi0 hlct0 hzero_all

/-- Counterexample to literal Theorem 3.4 (line 176). -/
theorem literal_thm4_fails {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0) :
    lctBoehmianCont A hb
        (embedL12 A hb (smoothDeltaSeq A 0) * embedL12 A hb (smoothDeltaSeq A 0)) 0 ≠
      (lctBoehmianCont A hb (embedL12 A hb (smoothDeltaSeq A 0)) 0) ^ 2 := by
  intro h
  have hF_mul : embedL12 A hb (smoothDeltaSeq A 0) * embedL12 A hb (smoothDeltaSeq A 0) =
      embedL12 A hb (L12.lctConv A (smoothDeltaSeq A 0) (smoothDeltaSeq A 0)) := by
    rw [embedL12_apply, embedL12_apply, ← HarmonicAnalysis.Boehmian.embed_mul
      (Δ := deltaSeqSetWith A hb)]; congr 1
  rw [hF_mul, lctBoehmianCont_embed, lctBoehmianCont_embed,
    lctFun_congr_ae hb (L12.coeFn_lctConv A _ _) 0,
    lctFun_lctConvFun hb (smoothDeltaSeq A 0).integrable (smoothDeltaSeq A 0).integrable 0,
    lctChi_apply, lctChirp_zero_right, mul_one,
    lctFun_deltaSeq_zero hb (mem_deltaSeqSet_iff.mp (smoothDeltaSeq_mem_deltaSeqSet A)) 0] at h
  have hfac : MeasureTheory.lctNormConst (paramB A) *
      (1 - MeasureTheory.lctNormConst (paramB A)) = 0 := by
    linear_combination h -
      MeasureTheory.lctNormConst (paramB A) * lctNormConst_mul_lctConvConst hb
  rcases mul_eq_zero.mp hfac with hz | h1
  · exact lctNormConst_ne_zero hb hz
  · exact lctNormConst_ne_one hb (sub_eq_zero.mp h1).symm

end Papers.arxiv_1710_04864

end
