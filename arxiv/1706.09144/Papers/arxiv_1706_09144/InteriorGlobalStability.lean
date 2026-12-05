module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Harekrishna Das, and
   Nijamuddin Ali, "Study of LG-Holling type III predator-prey model with disease in predator",
   arXiv:1706.09144 (v1, 2017-06-28), https://arxiv.org/abs/1706.09144. Original paper copyright
   (c) 2017 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_1706_09144.VolterraLyapunov

import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Interior Coexistence Equilibrium `E_*`: Global Asymptotic Stability Repairs and Witnesses

Repaired global asymptotic stability theorems for the coexistence equilibrium `E_*` in
`posOrthant`, resolving the Section 5.2 singularity of the unweighted Volterra–Goh quadratic form
matrix (`B - 2 F + C = 0`) via two independent mechanisms: (1) weighted Volterra–Goh Lyapunov
functions (`w₁ ≠ w₂`) with uniform leading principal minor lower bounds on `[0, X_max]`, and (2)
LaSalle's invariance principle when `c₂ = c₃` and `p = 1`, together with exact rational parameter
witnesses for both repairs (Shaikh, Das, and Ali, `arXiv:1706.09144v1`, Section 5.2).

## Main declarations

* `LeslieGowerParams.isGloballyAsymptoticallyStableIn_of_weightedLyapunov`: weighted Volterra–Goh
  global asymptotic stability in `posOrthant` from uniform positive minor lower bounds on
  `[0, X_max]`.
* `LeslieGowerParams.isGloballyAsymptoticallyStableIn_of_equalCompetition_lasalle`: LaSalle global
  asymptotic stability in `posOrthant` for equal predator competition (`c₂ = c₃`, `p = 1`,
  `w₁ = w₂`).
* `isGloballyAsymptoticallyStableIn_paramGlobalWeighted`: concrete global asymptotic stability
  witness on `paramGlobalWeighted` (`w = ![1, 1, 2]`).
* `isGloballyAsymptoticallyStableIn_paramGlobalLaSalle`: concrete LaSalle global asymptotic
  stability witness on `paramGlobalLaSalle` (`w = ![1, 1, 1]`).

## Source correspondence

Anchored to `AASK_HKD_NA.tex`:
- Section 5.2 (Global Stability, L357–412):
  `isGloballyAsymptoticallyStableIn_of_weightedLyapunov`,
  `isGloballyAsymptoticallyStableIn_of_equalCompetition_lasalle`,
  `isGloballyAsymptoticallyStableIn_paramGlobalWeighted`, and
  `isGloballyAsymptoticallyStableIn_paramGlobalLaSalle`.

## Formalization notes

- Section 5.2 (L358–410): as proved in `VolterraLyapunov.lean` (`not_paperGlobalStabilityMinors`),
  the unweighted `P₁, P₂, P₃ > 0` condition of the source theorem is unsatisfiable
  (`B - 2 F + C = 0`). This module provides both sound repairs
  (`isGloballyAsymptoticallyStableIn_of_weightedLyapunov` and
  `isGloballyAsymptoticallyStableIn_of_equalCompetition_lasalle`) together with concrete rational
  witnesses.
-/

@[expose] public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_1706_09144

private lemma vec_three_zero (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private lemma vec_three_one (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
private lemma vec_three_two (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

private lemma sq_le_two_sq_add_two_sq (a b : ℝ) :
    a ^ 2 ≤ 2 * (a + b) ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a + 2 * b)]

private lemma sq_le_two_sq_add_four_sq (a b c : ℝ) :
    a ^ 2 ≤ 2 * (a + b + c) ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 := by
  nlinarith [sq_nonneg (a + 2 * b + 2 * c), sq_nonneg (b - c)]

namespace LeslieGowerParams

private lemma volterraTerm_lower_bounds {e B : ℝ} (he : 0 < e) (hB : 0 < B) :
    ∃ c b : ℝ, 0 < c ∧ c < e ∧ e < b ∧
      (∀ u : ℝ, 0 < u → u ≤ c → B < volterraTerm e u) ∧
      (∀ u : ℝ, b ≤ u → B < volterraTerm e u) := by
  let c : ℝ := e * Real.exp (-((B + e) / e))
  let b : ℝ := 2 * (B + e + 1)
  have hc_pos : 0 < c := mul_pos he (Real.exp_pos _)
  have hc_lt : c < e := by
    have hexp : Real.exp (-((B + e) / e)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos (by linarith) he))
    simpa only [c, mul_one] using mul_lt_mul_of_pos_left hexp he
  have hb_gt : e < b := by dsimp [b]; linarith
  have hgc : B < volterraTerm e c := by
    rw [volterraTerm_def, show c / e = Real.exp (-((B + e) / e)) by
      dsimp [c]; field_simp [he.ne'], Real.log_exp]
    have hmul : e * -((B + e) / e) = -(B + e) := by field_simp [he.ne']
    rw [hmul]; linarith
  have hgb : B < volterraTerm e b := by
    have h2e : 0 < 2 * e := by linarith
    have hb_pos : 0 < b := he.trans hb_gt
    have hdiv : b / e = 2 * (b / (2 * e)) := by field_simp [he.ne']
    have hlog1 : Real.log (b / (2 * e)) ≤ b / (2 * e) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hb_pos h2e)
    have hlog2 : Real.log 2 ≤ 1 := by
      have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hlog_b : e * Real.log (b / e) ≤ b / 2 := by
      rw [hdiv, Real.log_mul (by norm_num) (div_pos hb_pos h2e).ne']
      have hsum : Real.log 2 + Real.log (b / (2 * e)) ≤ b / (2 * e) := by linarith
      calc e * (Real.log 2 + Real.log (b / (2 * e)))
          ≤ e * (b / (2 * e)) := mul_le_mul_of_nonneg_left hsum he.le
        _ = b / 2 := by field_simp [he.ne']
    rw [volterraTerm_def]; dsimp [b] at hlog_b ⊢; linarith
  refine ⟨c, b, hc_pos, hc_lt, hb_gt, fun u hu huc ↦ ?_, fun u hbu ↦ ?_⟩
  · exact hgc.trans_le ((volterraTerm_antitoneOn he) ⟨hu, huc.trans hc_lt.le⟩ ⟨hc_pos, hc_lt.le⟩
      huc)
  · exact hgb.trans_le ((volterraTerm_monotoneOn he) hb_gt.le (hb_gt.le.trans hbu) hbu)

private lemma continuous_volterraTerm_ext {e c : ℝ} (he : 0 < e) (hc : 0 < c) :
    Continuous (fun u : ℝ ↦ if c ≤ u then volterraTerm e u else volterraTerm e c + (c - u)) := by
  have heq : (fun u : ℝ ↦ if c ≤ u then volterraTerm e u else volterraTerm e c + (c - u)) =
      fun u : ℝ ↦ (max c u - e - e * Real.log (max c u / e)) + (c - min c u) := by
    ext u; split_ifs with h
    · simp only [max_eq_right h, min_eq_left h, sub_self, add_zero, volterraTerm_def]
    · have hlt := le_of_not_ge h
      simp only [max_eq_left hlt, min_eq_right hlt, volterraTerm_def]
  rw [heq]
  have hmax : Continuous (fun u : ℝ ↦ max c u) := continuous_const.max continuous_id
  have hlog : Continuous (fun u : ℝ ↦ Real.log (max c u / e)) :=
    continuous_iff_continuousAt.mpr fun u ↦
      (hmax.div_const e).continuousAt.log (div_pos (hc.trans_le (le_max_left c u)) he).ne'
  exact ((hmax.sub continuous_const).sub (continuous_const.mul hlog)).add
    (continuous_const.sub (continuous_const.min continuous_id))

private lemma continuous_vectorField_ext (P : LeslieGowerParams) (hk₁ : 0 < P.k₁) (hk₂ : 0 < P.k₂) :
    Continuous (fun s : Fin 3 → ℝ ↦
      P.vectorField (fun i : Fin 3 ↦ if i = 0 then max 0 (s 0) else s i)) := by
  have hmap : Continuous (fun s : Fin 3 → ℝ ↦
      (fun i : Fin 3 ↦ if i = 0 then max 0 (s 0) else s i)) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_const.max (continuous_apply 0)
    · exact continuous_apply 1
    · exact continuous_apply 2
  exact (P.continuousOn_vectorField hk₁).comp_continuous hmap fun s ↦ by
    rw [mem_domainStrip_iff]
    simp only [Fin.isValue, ↓reduceIte]
    linarith [hk₂, le_max_left (0 : ℝ) (s 0)]

private lemma isLyapunovStable_of_volterraBound (P : LeslieGowerParams) (hP : P.IsPositive)
    (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) {x_ y_ z_ X_max : ℝ}
    (hx_ : 0 < x_) (hy_ : 0 < y_) (hz_ : 0 < z_)
    (hvf : P.vectorField ![x_, y_, z_] = 0) (hX : P.a₁ / P.b₁ < X_max)
    (hQ_nonneg : ∀ x ∈ Icc 0 X_max, ∀ v : Fin 3 → ℝ,
      0 ≤ v ⬝ᵥ (P.weightedLyapunovMatrix w x_ y_ z_ x *ᵥ v)) :
    ODE.IsLyapunovStable P.vectorField ![x_, y_, z_] := by
  let Estar : Fin 3 → ℝ := ![x_, y_, z_]
  have hE_pos : Estar ∈ posOrthant := fun i ↦ by fin_cases i <;> simpa [Estar]
  have hx_le : x_ ≤ P.a₁ / P.b₁ := by
    have h0 := congrFun hvf 0
    simp only [vectorField_apply_zero, vec_three_zero, vec_three_one, vec_three_two,
      Pi.zero_apply] at h0
    have hden := (P.k₁_add_sq_pos hP.k₁_pos x_).le
    have hc1 : 0 ≤ P.c₁ * x_ ^ 2 * y_ / (P.k₁ + x_ ^ 2) := by positivity [hP.c₁_nonneg]
    have hc2 : 0 ≤ P.p * P.c₁ * x_ ^ 2 * z_ / (P.k₁ + x_ ^ 2) := by
      positivity [hP.p_nonneg, hP.c₁_nonneg]
    have hbx : P.b₁ * x_ ^ 2 ≤ P.a₁ * x_ := by linarith
    rw [le_div_iff₀ hP.b₁_pos]; nlinarith [hx_]
  have hX_gt : x_ < X_max := hx_le.trans_lt hX
  refine ⟨hvf, fun ε hε ↦ ?_⟩
  let r : ℝ := min ε (min (min (x_ / 2) (y_ / 2)) (min (z_ / 2) ((X_max - x_) / 2)))
  have hr : 0 < r := lt_min hε (lt_min (lt_min (half_pos hx_) (half_pos hy_))
    (lt_min (half_pos hz_) (half_pos (sub_pos.mpr hX_gt))))
  have hr_le : ∀ i : Fin 3, r ≤ Estar i / 2 := fun i ↦ by
    fin_cases i
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_X : x_ + r < X_max := by
    have h1 : r ≤ (X_max - x_) / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hball_mem : ∀ s : Fin 3 → ℝ, ‖s - Estar‖ ≤ r → s ∈ posOrthant ∧ s 0 ≤ X_max := by
    intro s hs
    have hcoord (i : Fin 3) : |s i - Estar i| ≤ r := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using (norm_le_pi_norm (s - Estar) i).trans hs
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := (abs_le.mp (hcoord i)).1; linarith [hr_le i, hE_pos i]
    · have h0 := (abs_le.mp (hcoord 0)).2
      have hE0 : Estar 0 = x_ := rfl
      change s 0 ≤ X_max; linarith [hr_X, hE0]
  let m (i : Fin 3) : ℝ :=
    min (volterraTerm (Estar i) (Estar i - r)) (volterraTerm (Estar i) (Estar i + r))
  have hm_pos (i : Fin 3) : 0 < m i := lt_min
    (volterraTerm_pos_of_ne (hE_pos i) (by linarith [hr_le i, hE_pos i]) (by linarith))
    (volterraTerm_pos_of_ne (hE_pos i) (by linarith [hE_pos i]) (by linarith))
  let Bbar : ℝ := min (w 0 * m 0) (min (w 1 * m 1) (w 2 * m 2))
  have hBbar_pos : 0 < Bbar :=
    lt_min (mul_pos (hw 0) (hm_pos 0)) (lt_min (mul_pos (hw 1) (hm_pos 1))
      (mul_pos (hw 2) (hm_pos 2)))
  have hV_cont : ContinuousOn (volterraLyapunov w Estar) (closedBall Estar r) := by
    have heq : volterraLyapunov w Estar = fun s ↦
        w 0 * volterraTerm (Estar 0) (s 0) +
          (w 1 * volterraTerm (Estar 1) (s 1) + w 2 * volterraTerm (Estar 2) (s 2)) :=
      funext fun s ↦ by rw [volterraLyapunov_def, Fin.sum_univ_three]; ring
    rw [heq]
    have hc (i : Fin 3) : ContinuousOn (fun s : Fin 3 → ℝ ↦ w i * volterraTerm (Estar i) (s i))
        (closedBall Estar r) := fun s hs ↦ by
      have hs_pos : 0 < s i := (hball_mem s (mem_closedBall_iff_norm.mp hs)).1 i
      have hsi : ContinuousAt (fun p : Fin 3 → ℝ ↦ p i) s := (continuous_apply i).continuousAt
      have hsub : ContinuousAt (fun p : Fin 3 → ℝ ↦
          w i * (p i - Estar i - Estar i * Real.log (p i / Estar i))) s :=
        continuousAt_const.mul ((hsi.sub continuousAt_const).sub (continuousAt_const.mul
          ((hsi.div continuousAt_const (hE_pos i).ne').log (div_pos hs_pos (hE_pos i)).ne')))
      simpa only [volterraTerm_def] using hsub.continuousWithinAt
    exact (hc 0).add ((hc 1).add (hc 2))
  have hV_nhds : ContinuousAt (volterraLyapunov w Estar) Estar :=
    hV_cont.continuousAt (closedBall_mem_nhds Estar hr)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hV_nhds Bbar hBbar_pos
  refine ⟨min δ₀ r, lt_min hδ₀_pos hr, fun T hT y hy hy0 t ht ↦ ?_⟩
  have hV0 : volterraLyapunov w Estar (y 0) < Bbar := by
    have hlt := hδ₀ (hy0.trans_le (min_le_left _ _))
    rw [volterraLyapunov_self w hE_pos, Real.dist_eq, sub_zero] at hlt
    exact (le_abs_self _).trans_lt hlt
  have hstay_r : ∀ u ∈ Icc 0 T, ‖y u - Estar‖ < r := by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := {u ∈ Icc 0 T | r ≤ ‖y u - Estar‖}
    have hS_closed : IsClosed S :=
      (hy.continuousOn.sub continuousOn_const).norm.preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Ici
    have hu_mem : sInf S ∈ S := hS_closed.csInf_mem hnot ⟨0, fun _ h ↦ h.1.1⟩
    have hu_pos : 0 < sInf S := lt_of_le_of_ne hu_mem.1.1 fun h0 ↦ by
      linarith [hy0.trans_le (min_le_right δ₀ r), h0 ▸ hu_mem.2]
    have hsub_r : ∀ u ∈ Icc 0 (sInf S), ‖y u - Estar‖ ≤ r := fun u hu ↦ by
      rcases hu.2.eq_or_lt with rfl | hult
      · by_contra hgt; push Not at hgt
        obtain ⟨u', hu', hu'eq⟩ := intermediate_value_Icc hu_pos.le
          ((hy.continuousOn.mono (Icc_subset_Icc_right hu_mem.1.2)).sub continuousOn_const).norm
          ⟨(hy0.trans_le (min_le_right δ₀ r)).le, hgt.le⟩
        change ‖y u' - Estar‖ = r at hu'eq
        exact not_le_of_gt (lt_of_le_of_ne hu'.2 fun h ↦ by subst h; linarith)
          (csInf_le ⟨0, fun _ hr' ↦ hr'.1.1⟩ ⟨⟨hu'.1, hu'.2.trans hu_mem.1.2⟩, hu'eq.ge⟩)
      · by_contra hgt; push Not at hgt
        exact not_le_of_gt hult (csInf_le ⟨0, fun _ hr' ↦ hr'.1.1⟩
          ⟨⟨hu.1, hult.le.trans hu_mem.1.2⟩, hgt.le⟩)
    have hV_anti : AntitoneOn (fun u ↦ volterraLyapunov w Estar (y u)) (Icc 0 (sInf S)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun u ↦ -((y u - Estar) ⬝ᵥ
          (P.weightedLyapunovMatrix w x_ y_ z_ (y u 0) *ᵥ (y u - Estar))))
        (convex_Icc 0 (sInf S)) ?_ ?_ ?_
      · exact hV_cont.comp (hy.continuousOn.mono (Icc_subset_Icc_right hu_mem.1.2))
          fun u hu ↦ mem_closedBall_iff_norm.mpr (hsub_r u hu)
      · intro u hu; have hu' : u ∈ Ioo 0 (sInf S) := by rwa [interior_Icc] at hu
        exact P.hasDerivWithinAt_volterraLyapunov_along hP w hx_ hy_ hz_ hvf
          (hball_mem (y u) (hsub_r u (Ioo_subset_Icc_self hu'))).1
          ((hy.hasDerivWithinAt ⟨hu'.1.le, hu'.2.le.trans hu_mem.1.2⟩).mono
            (interior_subset.trans (Icc_subset_Icc_right hu_mem.1.2)))
      · intro u hu; rw [interior_Icc] at hu
        have hmem := hball_mem (y u) (hsub_r u (Ioo_subset_Icc_self hu))
        have hnn := hQ_nonneg (y u 0) ⟨(hmem.1 0).le, hmem.2⟩ (y u - Estar)
        linarith
    have hV_sInf : volterraLyapunov w Estar (y (sInf S)) < Bbar :=
      (hV_anti ⟨le_rfl, hu_pos.le⟩ ⟨hu_pos.le, le_rfl⟩ hu_pos.le).trans_lt hV0
    have hmem_sInf := hball_mem (y (sInf S)) (hsub_r (sInf S) ⟨hu_pos.le, le_rfl⟩)
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, r ≤ |y (sInf S) i - Estar i| := by
      by_contra hno; push Not at hno
      let M := max |y (sInf S) 0 - Estar 0|
        (max |y (sInf S) 1 - Estar 1| |y (sInf S) 2 - Estar 2|)
      have hM_lt : M < r := max_lt (hno 0) (max_lt (hno 1) (hno 2))
      have hnorm : ‖y (sInf S) - Estar‖ ≤ M :=
        (pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))).mpr fun j ↦ by
          fin_cases j <;> simp only [Pi.sub_apply, Real.norm_eq_abs]
          · exact le_max_left _ _
          · exact (le_max_left _ _).trans (le_max_right _ _)
          · exact (le_max_right _ _).trans (le_max_right _ _)
      linarith [hu_mem.2]
    have hterm_ge : m i ≤ volterraTerm (Estar i) (y (sInf S) i) := by
      rcases abs_cases (y (sInf S) i - Estar i) with ⟨habs, _⟩ | ⟨habs, _⟩
      · have hge : Estar i + r ≤ y (sInf S) i := by linarith
        exact (min_le_right _ _).trans ((volterraTerm_monotoneOn (hE_pos i))
          (le_add_of_nonneg_right hr.le) (le_trans (le_add_of_nonneg_right hr.le) hge) hge)
      · have hle : y (sInf S) i ≤ Estar i - r := by linarith
        exact (min_le_left _ _).trans ((volterraTerm_antitoneOn (hE_pos i))
          ⟨hmem_sInf.1 i, by linarith [hr_le i]⟩ ⟨by linarith [hr_le i, hE_pos i], by linarith⟩
          hle)
    have hsum_ge : w i * m i ≤ volterraLyapunov w Estar (y (sInf S)) := by
      rw [volterraLyapunov_def]
      refine (mul_le_mul_of_nonneg_left hterm_ge (hw i).le).trans
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw j).le
          (volterraTerm_nonneg (hE_pos j) (hmem_sInf.1 j))) (Finset.mem_univ i))
    have hB_le : Bbar ≤ w i * m i := by
      fin_cases i
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  exact (hstay_r t ht).trans_le (min_le_left _ _)

private theorem isGloballyAsymptoticallyStableIn_of_quadLowerBound (P : LeslieGowerParams)
    (hP : P.IsPositive) (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) {x_ y_ z_ X_max : ℝ}
    (hx_ : 0 < x_) (hy_ : 0 < y_) (hz_ : 0 < z_)
    (hvf : P.vectorField ![x_, y_, z_] = 0) (hX : P.a₁ / P.b₁ < X_max)
    {W : (Fin 3 → ℝ) → ℝ} (hW_cont : Continuous W) (hW_nonneg : ∀ v, 0 ≤ W v)
    (hQ_bound : ∀ x ∈ Icc 0 X_max, ∀ v : Fin 3 → ℝ,
      W v ≤ v ⬝ᵥ (P.weightedLyapunovMatrix w x_ y_ z_ x *ᵥ v))
    (hinv : ∀ {c : ℝ}, 0 < c → ∀ z : ℝ → Fin 3 → ℝ,
      (∀ t ≥ 0, HasDerivAt z (P.vectorField (z t)) t) →
      (∀ t ≥ 0, (∀ i, c ≤ z t i) ∧ W (z t - ![x_, y_, z_]) = 0) →
      ∀ t ≥ 0, z t = ![x_, y_, z_]) :
    ODE.IsGloballyAsymptoticallyStableIn P.vectorField posOrthant ![x_, y_, z_] := by
  let Estar : Fin 3 → ℝ := ![x_, y_, z_]
  have hE_pos : Estar ∈ posOrthant := fun i ↦ by fin_cases i <;> simpa [Estar]
  have hQ_nn : ∀ x ∈ Icc 0 X_max, ∀ v : Fin 3 → ℝ,
      0 ≤ v ⬝ᵥ (P.weightedLyapunovMatrix w x_ y_ z_ x *ᵥ v) :=
    fun x hx v ↦ (hW_nonneg v).trans (hQ_bound x hx v)
  refine ⟨hE_pos, P.isLyapunovStable_of_volterraBound hP w hw hx_ hy_ hz_ hvf hX hQ_nn, ?_⟩
  intro x hx hx0
  obtain ⟨_, _, hx_pos, hx_eq⟩ := P.eqOn_globalSol_of_univ_of_mem_nonnegOrthant hP
    (posOrthant_subset_nonnegOrthant hx0) hx
  have hpos_all : ∀ t ≥ 0, x t ∈ posOrthant := hx_pos hx0
  obtain ⟨T₀, hT₀_nn, hT₀⟩ := P.eventually_prey_le hP (half_pos (sub_pos.mpr hX))
  let T₁ : ℝ := max T₀ 1
  have hT₁_pos : 0 < T₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hx_X : ∀ t ≥ T₁, x t 0 ≤ X_max := fun t ht ↦ by
    have h1 := hT₀ (x 0) (posOrthant_subset_nonnegOrthant hx0) t ((le_max_left T₀ 1).trans ht)
    rw [← hx_eq (hT₁_pos.le.trans ht)] at h1; linarith
  let y : ℝ → Fin 3 → ℝ := fun t ↦ x (T₁ + t)
  have hy_pos : ∀ t ≥ 0, y t ∈ posOrthant := fun t ht ↦ hpos_all (T₁ + t) (by linarith)
  have hy_X : ∀ t ≥ 0, y t 0 ≤ X_max := fun t ht ↦ hx_X (T₁ + t) (by linarith)
  have hy_deriv : ∀ t ≥ 0, HasDerivAt y (P.vectorField (y t)) t := fun t ht ↦ by
    have ht1 : 0 < T₁ + t := by linarith
    have hx_d : HasDerivAt x (P.vectorField (x (T₁ + t))) (T₁ + t) :=
      (hx.hasDerivWithinAt ht1.le).hasDerivAt (Ici_mem_nhds ht1)
    exact (hx_d.scomp t ((hasDerivAt_id' t).const_add T₁)).congr_deriv (by dsimp [y]; simp)
  let M₀ : ℝ := volterraLyapunov w Estar (y 0) + 1
  have hM₀_pos : 0 < M₀ := by
    linarith [volterraLyapunov_nonneg (fun i ↦ (hw i).le) hE_pos (hy_pos 0 le_rfl)]
  have hbd (i : Fin 3) := volterraTerm_lower_bounds (hE_pos i) (div_pos hM₀_pos (hw i))
  let c (i : Fin 3) : ℝ := Classical.choose (hbd i)
  have hc_spec (i : Fin 3) := Classical.choose_spec (hbd i)
  let b (i : Fin 3) : ℝ := Classical.choose (hc_spec i)
  have hb_spec (i : Fin 3) := Classical.choose_spec (hc_spec i)
  have hc_pos (i : Fin 3) : 0 < c i := (hb_spec i).1
  let g_ext (i : Fin 3) (u : ℝ) : ℝ :=
    if c i ≤ u then volterraTerm (Estar i) u else volterraTerm (Estar i) (c i) + (c i - u)
  let V_ext (s : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, w i * g_ext i (s i)
  let f_ext (s : Fin 3 → ℝ) : Fin 3 → ℝ :=
    P.vectorField (fun i : Fin 3 ↦ if i = 0 then max 0 (s 0) else s i)
  have hg_ext_nonneg (i : Fin 3) (u : ℝ) : 0 ≤ g_ext i u := by
    dsimp [g_ext]; split_ifs with h
    · exact volterraTerm_nonneg (hE_pos i) ((hc_pos i).trans_le h)
    · linarith [volterraTerm_nonneg (hE_pos i) (hc_pos i)]
  have hg_ext_gt (i : Fin 3) {u : ℝ} (hu : u ∉ Icc (c i) (b i)) :
      M₀ / w i < g_ext i u := by
    dsimp [g_ext]; rw [mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with hlt | hgt
    · split_ifs with hle
      · linarith
      · linarith [(hb_spec i).2.2.2.1 (c i) (hc_pos i) le_rfl]
    · split_ifs with hle
      · exact (hb_spec i).2.2.2.2 u hgt.le
      · linarith [(hb_spec i).2.1, (hb_spec i).2.2.1]
  have hV_ext_eq (s : Fin 3 → ℝ) (hs : ∀ i, c i ≤ s i) : V_ext s = volterraLyapunov w Estar s := by
    rw [volterraLyapunov_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [g_ext]; split_ifs with h; · rfl
    exact absurd (hs i) h
  have hV_anti : AntitoneOn (fun t ↦ volterraLyapunov w Estar (y t)) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ -((y t - Estar) ⬝ᵥ
        (P.weightedLyapunovMatrix w x_ y_ z_ (y t 0) *ᵥ (y t - Estar)))) (convex_Ici 0) ?_ ?_ ?_
    · have heq : (fun t ↦ volterraLyapunov w Estar (y t)) = fun t ↦
          w 0 * volterraTerm (Estar 0) (y t 0) +
            (w 1 * volterraTerm (Estar 1) (y t 1) + w 2 * volterraTerm (Estar 2) (y t 2)) :=
        funext fun t ↦ by rw [volterraLyapunov_def, Fin.sum_univ_three]; ring
      rw [heq]
      have htc (i : Fin 3) :
          ContinuousOn (fun t ↦ w i * volterraTerm (Estar i) (y t i)) (Ici 0) := fun t ht ↦ by
        have hti : 0 < y t i := hy_pos t ht i
        have hyi : ContinuousAt (fun τ ↦ y τ i) t :=
          (continuous_apply i).continuousAt.comp (hy_deriv t ht).continuousAt
        have hsub : ContinuousAt (fun τ : ℝ ↦
            w i * (y τ i - Estar i - Estar i * Real.log (y τ i / Estar i))) t :=
          continuousAt_const.mul ((hyi.sub continuousAt_const).sub (continuousAt_const.mul
            ((hyi.div continuousAt_const (hE_pos i).ne').log (div_pos hti (hE_pos i)).ne')))
        simpa only [volterraTerm_def] using hsub.continuousWithinAt
      exact (htc 0).add ((htc 1).add (htc 2))
    · intro t ht; rw [interior_Ici] at ht
      exact (P.hasDerivWithinAt_volterraLyapunov_along hP w hx_ hy_ hz_ hvf
        (hy_pos t ht.le) (hy_deriv t ht.le).hasDerivWithinAt).mono interior_subset
    · intro t ht; rw [interior_Ici] at ht
      linarith [hQ_nn (y t 0) ⟨(hy_pos t ht.le 0).le, hy_X t ht.le⟩ (y t - Estar)]
  have hy_box : ∀ t ≥ 0, ∀ i, c i < y t i ∧ y t i < b i := fun t ht i ↦ by
    have hV_le : volterraLyapunov w Estar (y t) ≤ volterraLyapunov w Estar (y 0) :=
      hV_anti le_rfl ht ht
    have hterm_le : w i * volterraTerm (Estar i) (y t i) < M₀ := by
      have hsingle := Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw j).le
        (volterraTerm_nonneg (hE_pos j) (hy_pos t ht j))) (Finset.mem_univ i)
      rw [← volterraLyapunov_def] at hsingle; dsimp [M₀]; linarith
    have hlt_div : volterraTerm (Estar i) (y t i) < M₀ / w i :=
      (lt_div_iff₀ (hw i)).mpr (by linarith)
    refine ⟨?_, ?_⟩
    · by_contra hno; push Not at hno
      exact not_lt_of_ge hlt_div.le ((hb_spec i).2.2.2.1 (y t i) (hy_pos t ht i) hno)
    · by_contra hno; push Not at hno
      exact not_lt_of_ge hlt_div.le ((hb_spec i).2.2.2.2 (y t i) hno)
  have hV_ext_y0 : V_ext (y 0) = volterraLyapunov w Estar (y 0) :=
    hV_ext_eq (y 0) fun i ↦ (hy_box 0 le_rfl i).1.le
  have hsub_bdd : Bornology.IsBounded {s : Fin 3 → ℝ | V_ext s ≤ V_ext (y 0)} := by
    have hsub :
        {s : Fin 3 → ℝ | V_ext s ≤ V_ext (y 0)} ⊆ Set.pi univ (fun i ↦ Icc (c i) (b i)) := by
      intro s hs i _
      by_contra hnot
      have h1 : M₀ < g_ext i (s i) * w i := (div_lt_iff₀ (hw i)).mp (hg_ext_gt i hnot)
      have h2 := Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw j).le (hg_ext_nonneg j (s j)))
        (Finset.mem_univ i)
      change w i * g_ext i (s i) ≤ V_ext s at h2
      change V_ext s ≤ V_ext (y 0) at hs; rw [hV_ext_y0] at hs
      dsimp [M₀] at h1; linarith
    exact ((isCompact_univ_pi fun i ↦ isCompact_Icc).isBounded).subset hsub
  have hf_ext_cont : Continuous f_ext := P.continuous_vectorField_ext hP.k₁_pos hP.k₂_pos
  have hV_ext_cont : Continuous V_ext := by
    have heq : V_ext = fun s ↦ w 0 * g_ext 0 (s 0) +
        (w 1 * g_ext 1 (s 1) + w 2 * g_ext 2 (s 2)) :=
      funext fun s ↦ by dsimp [V_ext]; rw [Fin.sum_univ_three]; ring
    rw [heq]
    have hc (i : Fin 3) : Continuous (fun s : Fin 3 → ℝ ↦ w i * g_ext i (s i)) :=
      continuous_const.mul ((continuous_volterraTerm_ext (hE_pos i) (hc_pos i)).comp
        (continuous_apply i))
    exact (hc 0).add ((hc 1).add (hc 2))
  have hf_eq_y : ∀ t ≥ 0, f_ext (y t) = P.vectorField (y t) := fun t ht ↦ by
    dsimp only [f_ext]; congr 1; ext i; fin_cases i <;> simp [(hy_pos t ht 0).le]
  have hVd : ∀ t ≥ 0, HasDerivWithinAt (V_ext ∘ y)
      (-((y t - Estar) ⬝ᵥ (P.weightedLyapunovMatrix w x_ y_ z_ (y t 0) *ᵥ (y t - Estar))))
      (Ici t) t := fun t ht ↦ by
    have hnhds : ∀ᶠ τ in 𝓝 t, ∀ i, c i < y τ i := by
      rw [eventually_all]; intro i
      exact (continuous_apply i |>.continuousAt.comp (hy_deriv t ht).continuousAt).eventually
        (Ioi_mem_nhds (hy_box t ht i).1)
    have hev : (V_ext ∘ y) =ᶠ[𝓝 t] fun τ ↦ volterraLyapunov w Estar (y τ) :=
      hnhds.mono fun τ hτ ↦ hV_ext_eq (y τ) fun i ↦ (hτ i).le
    have hderiv := P.hasDerivWithinAt_volterraLyapunov_along hP w hx_ hy_ hz_ hvf
      (hy_pos t ht) (hy_deriv t ht).hasDerivWithinAt (S := Ici t)
    exact hderiv.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds)
      (hV_ext_eq (y t) fun i ↦ (hy_box t ht i).1.le)
  have hc_min_pos : 0 < min (c 0) (min (c 1) (c 2)) :=
    lt_min (hc_pos 0) (lt_min (hc_pos 1) (hc_pos 2))
  let c_min : ℝ := min (c 0) (min (c 1) (c 2))
  have hc_min_le (i : Fin 3) : c_min ≤ c i := by
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hy_lasalle : Tendsto y atTop (𝓝 Estar) := by
    refine ODE.tendsto_of_lasalle_of_isBounded hf_ext_cont
      (fun t ht ↦ (hy_deriv t ht).congr_deriv (hf_eq_y t ht).symm)
      hV_ext_cont hsub_bdd (hW_cont.comp (continuous_id.sub continuous_const))
      (fun s ↦ hW_nonneg (s - Estar)) hVd
      (fun t ht ↦ neg_le_neg (hQ_bound (y t 0) ⟨(hy_pos t ht 0).le, hy_X t ht⟩ (y t - Estar)))
      (fun z hz_d hz_in t ht ↦ ?_)
    have hz_mem_box : ∀ s ≥ 0, ∀ i, c i ≤ z s i ∧ z s i ≤ b i := fun s hs i ↦ by
      by_contra hnot
      have h1 : M₀ < g_ext i (z s i) * w i := (div_lt_iff₀ (hw i)).mp (hg_ext_gt i hnot)
      have h2 := Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw j).le (hg_ext_nonneg j (z s j)))
        (Finset.mem_univ i)
      change w i * g_ext i (z s i) ≤ V_ext (z s) at h2
      have hle := (hz_in s hs).1; rw [hV_ext_y0] at hle; dsimp [M₀] at h1; linarith
    have hz_c : ∀ s ≥ 0, ∀ i, c_min ≤ z s i :=
      fun s hs i ↦ (hc_min_le i).trans (hz_mem_box s hs i).1
    have hz_pos : ∀ s ≥ 0, z s ∈ posOrthant := fun s hs i ↦ hc_min_pos.trans_le (hz_c s hs i)
    have hz_deriv : ∀ s ≥ 0, HasDerivAt z (P.vectorField (z s)) s := fun s hs ↦ by
      have hf_eq : f_ext (z s) = P.vectorField (z s) := by
        dsimp only [f_ext]; congr 1; ext i; fin_cases i <;> simp [(hz_pos s hs 0).le]
      exact (hz_d s hs).congr_deriv hf_eq
    exact hinv hc_min_pos z hz_deriv (fun s hs ↦ ⟨hz_c s hs, (hz_in s hs).2⟩) t ht
  exact (hy_lasalle.comp (tendsto_atTop_add_const_right atTop (-T₁) tendsto_id)).congr'
    (Eventually.mono (eventually_ge_atTop T₁) fun t ht ↦ by simp [y])

private noncomputable def sylvesterAlpha (m₁ m₂ m₃ M : ℝ) : ℝ :=
  let K₂ : ℝ := M ^ 3 / (m₁ * m₃)
  let K₁ : ℝ := (2 * M ^ 3 + 8 * M ^ 4 * K₂) / m₂ ^ 2
  let K₀ : ℝ := (2 * M ^ 3 / m₂ + 4 * M ^ 2 * K₁ + 4 * M ^ 2 * K₂) / m₁ ^ 2
  1 / (K₀ + K₁ + K₂)

private lemma sylvesterAlpha_pos {m₁ m₂ m₃ M : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (hM : 0 < M) : 0 < sylvesterAlpha m₁ m₂ m₃ M := by
  dsimp [sylvesterAlpha]; positivity

private lemma sylvesterAlpha_mul_le (Q : Matrix (Fin 3) (Fin 3) ℝ) (hsym : Qᵀ = Q)
    {m₁ m₂ m₃ M : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (hM : 0 < M)
    (hQ_bd : ∀ i j, |Q i j| ≤ M)
    (hP₁ : m₁ ≤ Q 0 0) (hP₂ : m₂ ≤ Q 0 0 * Q 1 1 - Q 0 1 ^ 2) (hP₃ : m₃ ≤ Q.det)
    (v : Fin 3 → ℝ) :
    sylvesterAlpha m₁ m₂ m₃ M * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≤ v ⬝ᵥ (Q *ᵥ v) := by
  have h10 : Q 1 0 = Q 0 1 := congrFun (congrFun hsym 0) 1
  have h20 : Q 2 0 = Q 0 2 := congrFun (congrFun hsym 0) 2
  have h21 : Q 2 1 = Q 1 2 := congrFun (congrFun hsym 1) 2
  set A := Q 0 0; set B := Q 1 1; set C := Q 2 2
  set F := Q 1 2; set G := Q 0 2; set H := Q 0 1
  set P₂ := A * B - H ^ 2
  have hA_pos : 0 < A := hm₁.trans_le hP₁
  have hP₂_pos : 0 < P₂ := hm₂.trans_le hP₂
  have hAB_pos : 0 < A * B := lt_of_lt_of_le hP₂_pos (by dsimp [P₂]; linarith [sq_nonneg H])
  have hB_pos : 0 < B := pos_of_mul_pos_right hAB_pos hA_pos.le
  have hdet_pos : 0 < Q.det := hm₃.trans_le hP₃
  have hA_le : A ≤ M := (le_abs_self A).trans (hQ_bd 0 0)
  have hB_le : B ≤ M := (le_abs_self B).trans (hQ_bd 1 1)
  have hF_le : |F| ≤ M := hQ_bd 1 2
  have hG_le : |G| ≤ M := hQ_bd 0 2
  have hH_le : |H| ≤ M := hQ_bd 0 1
  have hP₂_le : P₂ ≤ M ^ 2 := by
    have hAB : A * B ≤ M ^ 2 := by rw [sq]; exact mul_le_mul hA_le hB_le hB_pos.le hM.le
    dsimp [P₂]; linarith [sq_nonneg H]
  have hAP₂_le : A * P₂ ≤ M ^ 3 := by
    rw [pow_succ']; exact mul_le_mul hA_le hP₂_le hP₂_pos.le hM.le
  have hdet_eq : Q.det = A * B * C + 2 * F * G * H - A * F ^ 2 - B * G ^ 2 - C * H ^ 2 := by
    rw [Matrix.det_fin_three, h10, h20, h21]; ring
  set K₂ : ℝ := M ^ 3 / (m₁ * m₃)
  set K₁ : ℝ := (2 * M ^ 3 + 8 * M ^ 4 * K₂) / m₂ ^ 2
  set K₀ : ℝ := (2 * M ^ 3 / m₂ + 4 * M ^ 2 * K₁ + 4 * M ^ 2 * K₂) / m₁ ^ 2
  have hK₂ : 0 < K₂ := by positivity
  have hK₁ : 0 < K₁ := by positivity
  have hK₀ : 0 < K₀ := by positivity
  have hquad_eq : v ⬝ᵥ (Q *ᵥ v) = A * v 0 ^ 2 + B * v 1 ^ 2 + C * v 2 ^ 2 +
      2 * H * v 0 * v 1 + 2 * G * v 0 * v 2 + 2 * F * v 1 * v 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, h10, h20, h21]
    dsimp [A, B, C, F, G, H]; ring
  have hid := sylvester_fin_three_identity (A := A) (B := B) (C := C) (F := F) (G := G) (H := H)
    (v₀ := v 0) (v₁ := v 1) (v₂ := v 2)
  rw [← hquad_eq, ← hdet_eq] at hid
  set q := v ⬝ᵥ (Q *ᵥ v)
  have hs1 : 0 ≤ P₂ * (A * v 0 + H * v 1 + G * v 2) ^ 2 := mul_nonneg hP₂_pos.le (sq_nonneg _)
  have hs2 : 0 ≤ (P₂ * v 1 + (A * F - G * H) * v 2) ^ 2 := sq_nonneg _
  have hs3 : 0 ≤ A * Q.det * v 2 ^ 2 :=
    mul_nonneg (mul_nonneg hA_pos.le hdet_pos.le) (sq_nonneg _)
  have hq_nn : 0 ≤ q := by have hAP₂_pos : 0 < A * P₂ := mul_pos hA_pos hP₂_pos; nlinarith
  have hq_top : A * P₂ * q ≤ M ^ 3 * q := mul_le_mul_of_nonneg_right hAP₂_le hq_nn
  have hv₂_sq : v 2 ^ 2 ≤ K₂ * q := by
    have h1 : m₁ * m₃ * v 2 ^ 2 ≤ A * Q.det * v 2 ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hP₁ hP₃ hm₃.le hA_pos.le) (sq_nonneg _)
    have h2 : A * Q.det * v 2 ^ 2 ≤ M ^ 3 * q := by linarith
    rw [show K₂ * q = (M ^ 3 * q) / (m₁ * m₃) by dsimp [K₂]; ring, le_div_iff₀ (mul_pos hm₁ hm₃)]
    linarith
  have hv₁_sq : v 1 ^ 2 ≤ K₁ * q := by
    have hsq_lin : (P₂ * v 1 + (A * F - G * H) * v 2) ^ 2 ≤ M ^ 3 * q := by linarith
    have hcross : (A * F - G * H) ^ 2 ≤ 4 * M ^ 4 := by
      have hAF : |A * F| ≤ M ^ 2 := by
        rw [abs_mul, sq, abs_of_pos hA_pos]; exact mul_le_mul hA_le hF_le (abs_nonneg _) hM.le
      have hGH : |G * H| ≤ M ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul hG_le hH_le (abs_nonneg _) hM.le
      have hdiff : |A * F - G * H| ≤ 2 * M ^ 2 := (abs_sub _ _).trans (by linarith)
      calc (A * F - G * H) ^ 2 = |A * F - G * H| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * M ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        _ = 4 * M ^ 4 := by ring
    have htwo : P₂ ^ 2 * v 1 ^ 2 ≤
        2 * (P₂ * v 1 + (A * F - G * H) * v 2) ^ 2 + 2 * (A * F - G * H) ^ 2 * v 2 ^ 2 := by
      rw [← mul_pow]; exact (sq_le_two_sq_add_two_sq (P₂ * v 1) ((A * F - G * H) * v 2)).trans_eq
        (by ring)
    have hP₂_sq : m₂ ^ 2 * v 1 ^ 2 ≤ P₂ ^ 2 * v 1 ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm₂.le hP₂ 2) (sq_nonneg _)
    have hterm2 : 2 * (A * F - G * H) ^ 2 * v 2 ^ 2 ≤ 8 * M ^ 4 * (K₂ * q) :=
      mul_le_mul (by linarith) hv₂_sq (sq_nonneg _) (by positivity)
    rw [show K₁ * q = (2 * M ^ 3 * q + 8 * M ^ 4 * (K₂ * q)) / m₂ ^ 2 by dsimp [K₁]; ring,
      le_div_iff₀ (sq_pos_of_pos hm₂)]
    linarith
  have hv₀_sq : v 0 ^ 2 ≤ K₀ * q := by
    have hsq_lin : P₂ * (A * v 0 + H * v 1 + G * v 2) ^ 2 ≤ M ^ 3 * q := by linarith
    have hlin0 : (A * v 0 + H * v 1 + G * v 2) ^ 2 ≤ M ^ 3 / m₂ * q := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm₂, mul_comm _ m₂]
      exact (mul_le_mul_of_nonneg_right hP₂ (sq_nonneg _)).trans hsq_lin
    have htwo : A ^ 2 * v 0 ^ 2 ≤
        2 * (A * v 0 + H * v 1 + G * v 2) ^ 2 + 4 * H ^ 2 * v 1 ^ 2 + 4 * G ^ 2 * v 2 ^ 2 := by
      rw [← mul_pow]
      exact (sq_le_two_sq_add_four_sq (A * v 0) (H * v 1) (G * v 2)).trans_eq (by ring)
    have hA_sq : m₁ ^ 2 * v 0 ^ 2 ≤ A ^ 2 * v 0 ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm₁.le hP₁ 2) (sq_nonneg _)
    have hH_sq : H ^ 2 ≤ M ^ 2 := by rw [← sq_abs H]; exact pow_le_pow_left₀ (abs_nonneg _) hH_le 2
    have hG_sq : G ^ 2 ≤ M ^ 2 := by rw [← sq_abs G]; exact pow_le_pow_left₀ (abs_nonneg _) hG_le 2
    have ht1 : 4 * H ^ 2 * v 1 ^ 2 ≤ 4 * M ^ 2 * (K₁ * q) :=
      mul_le_mul (by linarith) hv₁_sq (sq_nonneg _) (by positivity)
    have ht2 : 4 * G ^ 2 * v 2 ^ 2 ≤ 4 * M ^ 2 * (K₂ * q) :=
      mul_le_mul (by linarith) hv₂_sq (sq_nonneg _) (by positivity)
    rw [show K₀ * q = (2 * (M ^ 3 / m₂ * q) + 4 * M ^ 2 * (K₁ * q) + 4 * M ^ 2 * (K₂ * q)) /
        m₁ ^ 2 by dsimp [K₀]; ring, le_div_iff₀ (sq_pos_of_pos hm₁)]
    linarith
  change (1 / (K₀ + K₁ + K₂)) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≤ q
  rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith

private lemma continuousOn_weightedLyapunovMatrix (P : LeslieGowerParams) (hP : P.IsPositive)
    (w : Fin 3 → ℝ) {x_ : ℝ} (hx_ : 0 < x_) (y_ z_ X_max : ℝ) (i j : Fin 3) :
    ContinuousOn (fun x ↦ P.weightedLyapunovMatrix w x_ y_ z_ x i j) (Icc 0 X_max) := by
  have hk₁ : ∀ x ∈ Icc 0 X_max, x ^ 2 + P.k₁ ≠ 0 := fun x _ ↦
    (by positivity [hP.k₁_pos] : 0 < x ^ 2 + P.k₁).ne'
  have hk₂ : ∀ x ∈ Icc 0 X_max, x + P.k₂ ≠ 0 := fun x hx ↦
    (by linarith [hP.k₂_pos, hx.1] : 0 < x + P.k₂).ne'
  have hmul₁ : ∀ x ∈ Icc 0 X_max, (x_ ^ 2 + P.k₁) * (x ^ 2 + P.k₁) ≠ 0 := fun x hx ↦
    mul_ne_zero (by positivity [hP.k₁_pos]) (hk₁ x hx)
  have hmul₂ : ∀ x ∈ Icc 0 X_max, (x_ + P.k₂) * (x + P.k₂) ≠ 0 := fun x hx ↦
    mul_ne_zero (by linarith [hP.k₂_pos, hx_]) (hk₂ x hx)
  fin_cases i <;> fin_cases j <;> simp only [weightedLyapunovMatrix_def, Matrix.of_apply]
  · exact continuousOn_const.mul (continuousOn_const.sub
      ((continuousOn_const.mul ((continuousOn_id.mul continuousOn_const).sub
        continuousOn_const)).div (continuousOn_const.mul ((continuousOn_pow 2).add
          continuousOn_const)) hmul₁))
  · exact (((continuousOn_const.mul continuousOn_id).div ((continuousOn_pow 2).add
      continuousOn_const) hk₁).sub (continuousOn_const.div
        (continuousOn_const.mul (continuousOn_id.add continuousOn_const)) hmul₂)).div_const 2
  · exact (((continuousOn_const.mul continuousOn_id).div ((continuousOn_pow 2).add
      continuousOn_const) hk₁).sub (continuousOn_const.div
        (continuousOn_const.mul (continuousOn_id.add continuousOn_const)) hmul₂)).div_const 2
  · exact (((continuousOn_const.mul continuousOn_id).div ((continuousOn_pow 2).add
      continuousOn_const) hk₁).sub (continuousOn_const.div
        (continuousOn_const.mul (continuousOn_id.add continuousOn_const)) hmul₂)).div_const 2
  · exact continuousOn_const.div (continuousOn_id.add continuousOn_const) hk₂
  · exact ((continuousOn_const.div (continuousOn_id.add continuousOn_const) hk₂).add
      continuousOn_const).div_const 2
  · exact (((continuousOn_const.mul continuousOn_id).div ((continuousOn_pow 2).add
      continuousOn_const) hk₁).sub (continuousOn_const.div
        (continuousOn_const.mul (continuousOn_id.add continuousOn_const)) hmul₂)).div_const 2
  · exact ((continuousOn_const.div (continuousOn_id.add continuousOn_const) hk₂).add
      continuousOn_const).div_const 2
  · exact continuousOn_const.div (continuousOn_id.add continuousOn_const) hk₂

private lemma exists_uniform_bound_weightedLyapunovMatrix (P : LeslieGowerParams)
    (hP : P.IsPositive) (w : Fin 3 → ℝ) {x_ : ℝ} (hx_ : 0 < x_) (y_ z_ X_max : ℝ)
    (hX : 0 ≤ X_max) :
    ∃ M > (0 : ℝ), ∀ x ∈ Icc 0 X_max, ∀ i j,
      |P.weightedLyapunovMatrix w x_ y_ z_ x i j| ≤ M := by
  have hM_pair (i j : Fin 3) : ∃ M : ℝ, ∀ x ∈ Icc 0 X_max,
      |P.weightedLyapunovMatrix w x_ y_ z_ x i j| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
      ((P.continuousOn_weightedLyapunovMatrix hP w hx_ y_ z_ X_max i j).abs)).bddAbove
    exact ⟨M, fun x hx ↦ hM ⟨x, hx, rfl⟩⟩
  refine ⟨1 + ∑ i : Fin 3, ∑ j : Fin 3, Classical.choose (hM_pair i j), ?_, fun x hx i j ↦ ?_⟩
  · have hsum : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, Classical.choose (hM_pair i j) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        (abs_nonneg _).trans (Classical.choose_spec (hM_pair i j) 0 ⟨le_rfl, hX⟩)
    linarith
  · have h1 := Classical.choose_spec (hM_pair i j) x hx
    have hsingle : Classical.choose (hM_pair i j) ≤
        ∑ a : Fin 3, ∑ b : Fin 3, Classical.choose (hM_pair a b) := by
      refine (Finset.single_le_sum (fun b _ ↦
        (abs_nonneg _).trans (Classical.choose_spec (hM_pair i b) 0 ⟨le_rfl, hX⟩))
          (Finset.mem_univ j)).trans (Finset.single_le_sum (fun a _ ↦
            Finset.sum_nonneg fun b _ ↦
              (abs_nonneg _).trans (Classical.choose_spec (hM_pair a b) 0 ⟨le_rfl, hX⟩))
                (Finset.mem_univ i))
    linarith

/-- **Repair 1 (Weighted Volterra–Goh global asymptotic stability)**: if `P.IsPositive`,
`E_* = ![x_*, y_*, z_*] ∈ posOrthant` is an equilibrium of `P.vectorField`, `P.a₁ / P.b₁ < X_max`,
and for positive weights `w 0, w 1, w 2 > 0` the three leading principal minors of
`P.weightedLyapunovMatrix w x_* y_* z_* x` have strictly positive uniform lower bounds
`m₁, m₂, m₃ > 0` across `x ∈ [0, X_max]`, then `E_*` is globally asymptotically stable in
`posOrthant`. -/
theorem isGloballyAsymptoticallyStableIn_of_weightedLyapunov (P : LeslieGowerParams)
    (hP : P.IsPositive) (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) {x_ y_ z_ X_max m₁ m₂ m₃ : ℝ}
    (hx_ : 0 < x_) (hy_ : 0 < y_) (hz_ : 0 < z_)
    (hvf : P.vectorField ![x_, y_, z_] = 0) (hX : P.a₁ / P.b₁ < X_max)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (hP₁ : ∀ x ∈ Icc 0 X_max, m₁ ≤ P.weightedLyapunovMatrix w x_ y_ z_ x 0 0)
    (hP₂ : ∀ x ∈ Icc 0 X_max, m₂ ≤
      P.weightedLyapunovMatrix w x_ y_ z_ x 0 0 * P.weightedLyapunovMatrix w x_ y_ z_ x 1 1 -
        P.weightedLyapunovMatrix w x_ y_ z_ x 0 1 ^ 2)
    (hP₃ : ∀ x ∈ Icc 0 X_max, m₃ ≤ (P.weightedLyapunovMatrix w x_ y_ z_ x).det) :
    ODE.IsGloballyAsymptoticallyStableIn P.vectorField posOrthant ![x_, y_, z_] := by
  have hX_nn : 0 ≤ X_max := (div_nonneg hP.a₁_pos.le hP.b₁_pos.le).trans hX.le
  obtain ⟨M, hM_pos, hQ_bd⟩ := P.exists_uniform_bound_weightedLyapunovMatrix hP w hx_ y_ z_ X_max
    hX_nn
  have hsym : ∀ x, (P.weightedLyapunovMatrix w x_ y_ z_ x)ᵀ =
      P.weightedLyapunovMatrix w x_ y_ z_ x := fun x ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [weightedLyapunovMatrix_def]
  let α : ℝ := sylvesterAlpha m₁ m₂ m₃ M
  have hα_pos : 0 < α := sylvesterAlpha_pos hm₁ hm₂ hm₃ hM_pos
  let W : (Fin 3 → ℝ) → ℝ := fun v ↦ α * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)
  have hW_cont : Continuous W := continuous_const.mul
    ((((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add
      ((continuous_apply 2).pow 2))
  have hW_nonneg : ∀ v, 0 ≤ W v := fun v ↦ by positivity
  have hQ_bound : ∀ x ∈ Icc 0 X_max, ∀ v : Fin 3 → ℝ,
      W v ≤ v ⬝ᵥ (P.weightedLyapunovMatrix w x_ y_ z_ x *ᵥ v) := fun x hx v ↦
    sylvesterAlpha_mul_le (P.weightedLyapunovMatrix w x_ y_ z_ x) (hsym x) hm₁ hm₂ hm₃ hM_pos
      (hQ_bd x hx) (hP₁ x hx) (hP₂ x hx) (hP₃ x hx) v
  refine P.isGloballyAsymptoticallyStableIn_of_quadLowerBound hP w hw hx_ hy_ hz_ hvf hX
    hW_cont hW_nonneg hQ_bound fun {c} _ z _ hzc t ht ↦ ?_
  have hW0 : W (z t - ![x_, y_, z_]) = 0 := (hzc t ht).2
  have hsum0 : (z t 0 - x_) ^ 2 + (z t 1 - y_) ^ 2 + (z t 2 - z_) ^ 2 = 0 :=
    (mul_eq_zero.mp hW0).resolve_left hα_pos.ne'
  have h0 : z t 0 = x_ := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    nlinarith [sq_nonneg (z t 0 - x_), sq_nonneg (z t 1 - y_), sq_nonneg (z t 2 - z_)]))
  have h1 : z t 1 = y_ := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    nlinarith [sq_nonneg (z t 0 - x_), sq_nonneg (z t 1 - y_), sq_nonneg (z t 2 - z_)]))
  have h2 : z t 2 = z_ := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    nlinarith [sq_nonneg (z t 0 - x_), sq_nonneg (z t 1 - y_), sq_nonneg (z t 2 - z_)]))
  ext i; fin_cases i <;> simpa [vec_three_zero, vec_three_one, vec_three_two]

private lemma twoByTwo_quad_pos_of_minors {A B H m₁ m₂ M : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hM : 0 < M)
    (hA_le : |A| ≤ M) (hH_le : |H| ≤ M)
    (hP₁ : m₁ ≤ A) (hP₂ : m₂ ≤ A * B - H ^ 2) (v₀ u : ℝ) :
    (1 / (M / m₂ + (2 * M + 2 * M ^ 3 / m₂) / m₁ ^ 2)) * (v₀ ^ 2 + u ^ 2) ≤
      A * v₀ ^ 2 + 2 * H * v₀ * u + B * u ^ 2 := by
  have hA_pos : 0 < A := hm₁.trans_le hP₁
  have hA_top : A ≤ M := (le_abs_self A).trans hA_le
  have hH_sq : H ^ 2 ≤ M ^ 2 := by rw [← sq_abs H]; exact pow_le_pow_left₀ (abs_nonneg _) hH_le 2
  set q := A * v₀ ^ 2 + 2 * H * v₀ * u + B * u ^ 2
  have hid : A * q = (A * v₀ + H * u) ^ 2 + (A * B - H ^ 2) * u ^ 2 := by dsimp [q]; ring
  have hq_nn : 0 ≤ q := by
    have h1 : 0 ≤ (A * v₀ + H * u) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (A * B - H ^ 2) * u ^ 2 := mul_nonneg (hm₂.le.trans hP₂) (sq_nonneg _)
    nlinarith
  have hAq : A * q ≤ M * q := mul_le_mul_of_nonneg_right hA_top hq_nn
  have hu_sq : u ^ 2 ≤ (M / m₂) * q := by
    have h1 : m₂ * u ^ 2 ≤ (A * B - H ^ 2) * u ^ 2 :=
      mul_le_mul_of_nonneg_right hP₂ (sq_nonneg _)
    have h2 : m₂ * u ^ 2 ≤ M * q := by linarith [sq_nonneg (A * v₀ + H * u)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hm₂]; linarith
  have hv₀_sq : v₀ ^ 2 ≤ ((2 * M + 2 * M ^ 3 / m₂) / m₁ ^ 2) * q := by
    have h1 : (A * v₀ + H * u) ^ 2 ≤ M * q := by
      linarith [mul_nonneg (hm₂.le.trans hP₂) (sq_nonneg u)]
    have htwo : A ^ 2 * v₀ ^ 2 ≤ 2 * (A * v₀ + H * u) ^ 2 + 2 * H ^ 2 * u ^ 2 := by
      rw [← mul_pow]; exact (sq_le_two_sq_add_two_sq (A * v₀) (H * u)).trans_eq (by ring)
    have hA_sq : m₁ ^ 2 * v₀ ^ 2 ≤ A ^ 2 * v₀ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm₁.le hP₁ 2) (sq_nonneg _)
    have ht2 : 2 * H ^ 2 * u ^ 2 ≤ 2 * M ^ 2 * (M / m₂ * q) :=
      mul_le_mul (by linarith) hu_sq (sq_nonneg _) (by positivity)
    rw [show ((2 * M + 2 * M ^ 3 / m₂) / m₁ ^ 2) * q =
        (2 * (M * q) + 2 * M ^ 2 * (M / m₂ * q)) / m₁ ^ 2 by ring, le_div_iff₀ (sq_pos_of_pos hm₁)]
    linarith
  rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith

/-- **Repair 2 (LaSalle global asymptotic stability for equal predator competition and `p = 1`)**:
if `P.IsPositive`, `P.c₂ = P.c₃`, `P.p = 1`, `w 0 > 0`, `w 1 = w 2 > 0`,
`E_* = ![x_*, y_*, z_*] ∈ posOrthant` is an equilibrium of `P.vectorField`, `P.a₁ / P.b₁ < X_max`,
and the first two leading principal minors of `P.weightedLyapunovMatrix w x_* y_* z_* x` have
strictly positive uniform lower bounds `m₁, m₂ > 0` across `x ∈ [0, X_max]`, then `E_*` is
globally asymptotically stable in `posOrthant`. -/
theorem isGloballyAsymptoticallyStableIn_of_equalCompetition_lasalle (P : LeslieGowerParams)
    (hP : P.IsPositive) (hc₂₃ : P.c₂ = P.c₃) (hp : P.p = 1)
    (w : Fin 3 → ℝ) (hw₀ : 0 < w 0) (hw₁ : 0 < w 1) (hw₁₂ : w 1 = w 2)
    {x_ y_ z_ X_max m₁ m₂ : ℝ} (hx_ : 0 < x_) (hy_ : 0 < y_) (hz_ : 0 < z_)
    (hvf : P.vectorField ![x_, y_, z_] = 0) (hX : P.a₁ / P.b₁ < X_max)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hP₁ : ∀ x ∈ Icc 0 X_max, m₁ ≤ P.weightedLyapunovMatrix w x_ y_ z_ x 0 0)
    (hP₂ : ∀ x ∈ Icc 0 X_max, m₂ ≤
      P.weightedLyapunovMatrix w x_ y_ z_ x 0 0 * P.weightedLyapunovMatrix w x_ y_ z_ x 1 1 -
        P.weightedLyapunovMatrix w x_ y_ z_ x 0 1 ^ 2) :
    ODE.IsGloballyAsymptoticallyStableIn P.vectorField posOrthant ![x_, y_, z_] := by
  have hw : ∀ i : Fin 3, 0 < w i := fun i ↦ by
    fin_cases i
    · exact hw₀
    · exact hw₁
    · exact hw₁₂ ▸ hw₁
  have hX_nn : 0 ≤ X_max := (div_nonneg hP.a₁_pos.le hP.b₁_pos.le).trans hX.le
  obtain ⟨M, hM_pos, hQ_bd⟩ := P.exists_uniform_bound_weightedLyapunovMatrix hP w hx_ y_ z_ X_max
    hX_nn
  let α : ℝ := 1 / (M / m₂ + (2 * M + 2 * M ^ 3 / m₂) / m₁ ^ 2)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let W : (Fin 3 → ℝ) → ℝ := fun v ↦ α * (v 0 ^ 2 + (v 1 + v 2) ^ 2)
  have hW_cont : Continuous W := continuous_const.mul
    (((continuous_apply 0).pow 2).add (((continuous_apply 1).add (continuous_apply 2)).pow 2))
  have hW_nonneg : ∀ v, 0 ≤ W v := fun v ↦ by positivity
  have hQ_bound : ∀ x ∈ Icc 0 X_max, ∀ v : Fin 3 → ℝ,
      W v ≤ v ⬝ᵥ (P.weightedLyapunovMatrix w x_ y_ z_ x *ᵥ v) := fun x hx v ↦ by
    let Q := P.weightedLyapunovMatrix w x_ y_ z_ x
    have hq_eq : v ⬝ᵥ (Q *ᵥ v) = Q 0 0 * v 0 ^ 2 + 2 * Q 0 1 * v 0 * (v 1 + v 2) +
        Q 1 1 * (v 1 + v 2) ^ 2 := by
      simp only [Q, dotProduct, Matrix.mulVec, Fin.sum_univ_three, weightedLyapunovMatrix_def,
        Matrix.of_apply, hc₂₃, hp, hw₁₂]; ring
    rw [hq_eq]
    exact twoByTwo_quad_pos_of_minors hm₁ hm₂ hM_pos (hQ_bd x hx 0 0) (hQ_bd x hx 0 1)
      (hP₁ x hx) (hP₂ x hx) (v 0) (v 1 + v 2)
  refine P.isGloballyAsymptoticallyStableIn_of_quadLowerBound hP w hw hx_ hy_ hz_ hvf hX
    hW_cont hW_nonneg hQ_bound fun {c} hc z hz_d hzc t ht ↦ ?_
  have hz_sum0 (s : ℝ) (hs : s ≥ 0) :
      (z s 0 - x_) ^ 2 + (z s 1 - y_ + (z s 2 - z_)) ^ 2 = 0 := by
    have hW0 := (hzc s hs).2
    have h1 := (mul_eq_zero.mp hW0).resolve_left hα_pos.ne'
    simpa only [Pi.sub_apply, vec_three_zero, vec_three_one, vec_three_two,
      add_sub_add_comm] using h1
  have hz0 : ∀ s ≥ 0, z s 0 = x_ := fun s hs ↦ by
    have h1 := hz_sum0 s hs
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (z s 0 - x_), sq_nonneg (z s 1 - y_ + (z s 2 - z_))]))
  have hz12 : ∀ s ≥ 0, z s 1 + z s 2 = y_ + z_ := fun s hs ↦ by
    have h1 := hz_sum0 s hs
    have hsub : z s 1 - y_ + (z s 2 - z_) = 0 := sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (z s 0 - x_), sq_nonneg (z s 1 - y_ + (z s 2 - z_))])
    linarith
  have heq1 : P.a₂ = P.c₂ * (y_ + z_) / (P.k₂ + x_) + P.theta * z_ := by
    have h1 : (![x_, y_, z_] : Fin 3 → ℝ) 1 * P.perCapitaSusceptible ![x_, y_, z_] = 0 := by
      rw [P.mul_perCapitaSusceptible_eq ![x_, y_, z_], hvf]; rfl
    change y_ * P.perCapitaSusceptible ![x_, y_, z_] = 0 at h1
    have hpc := (mul_eq_zero.mp h1).resolve_left hy_.ne'
    rw [perCapitaSusceptible_def, vec_three_zero, vec_three_one, vec_three_two] at hpc
    linarith
  let u : ℝ → ℝ := fun s ↦ z s 1 - y_
  let q : ℝ → ℝ := fun s ↦ u s ^ 2
  have hu_deriv : ∀ s ≥ 0, HasDerivAt u (P.theta * z s 1 * u s) s := fun s hs ↦ by
    have hz1 := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 ↦ ℝ) 1 (z s)).comp_hasDerivAt
      s (hz_d s hs)
    refine (hz1.sub_const y_).congr_deriv ?_
    rw [ContinuousLinearMap.proj_apply, vectorField_apply_one, hz0 s hs, hz12 s hs, heq1]
    have hzs2 : z s 2 = z_ - u s := by dsimp [u]; linarith [hz12 s hs]
    rw [hzs2]; dsimp [u]; ring
  have hq_deriv : ∀ s ≥ 0, HasDerivAt q (2 * P.theta * z s 1 * q s) s := fun s hs ↦
    ((hu_deriv s hs).pow 2).congr_deriv (by dsimp [q]; ring)
  have hq_cont : ContinuousOn q (Ici 0) :=
    fun s hs ↦ (hq_deriv s hs).continuousAt.continuousWithinAt
  have hq_up : ∀ s ≥ 0, q s ≤ (y_ + z_) ^ 2 := fun s hs ↦ by
    have hc1 : c ≤ z s 1 := (hzc s hs).1 1
    have hc2 : c ≤ z s 2 := (hzc s hs).1 2
    have hsum := hz12 s hs
    have habs : |u s| ≤ y_ + z_ := abs_le.mpr ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
    rw [show q s = |u s| ^ 2 by dsimp [q]; exact (sq_abs _).symm]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hμ : 0 < 2 * P.theta * c := mul_pos (mul_pos two_pos hP.theta_pos) hc
  have hq_low : ∀ s ≥ 0, q 0 * Real.exp (2 * P.theta * c * s) ≤ q s := fun s hs ↦ by
    have hneg := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := fun τ ↦ -q τ) (V' := fun τ ↦ -(2 * P.theta * z τ 1 * q τ))
      (lam := -(2 * P.theta * c)) hq_cont.neg
      (fun τ hτ ↦ (hq_deriv τ hτ).neg.hasDerivWithinAt) (fun τ hτ ↦ by
        have hc1 : c ≤ z τ 1 := (hzc τ hτ).1 1
        have hqτ : 0 ≤ q τ := sq_nonneg _
        nlinarith [mul_nonneg (mul_pos two_pos hP.theta_pos).le hqτ]) hs
    rw [sub_zero, neg_neg] at hneg; linarith
  have hq0 : q 0 = 0 := by
    by_contra hne
    have hq0_pos : 0 < q 0 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    let T : ℝ := ((y_ + z_) ^ 2 / q 0 + 1) / (2 * P.theta * c)
    have hT : 0 ≤ T := by positivity
    have h1 := hq_low T hT
    have h2 := hq_up T hT
    have h3 : q 0 * (1 + 2 * P.theta * c * T) ≤ q 0 * Real.exp (2 * P.theta * c * T) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * P.theta * c * T)])
        hq0_pos.le
    have h4 : q 0 * (1 + 2 * P.theta * c * T) = q 0 + (y_ + z_) ^ 2 + q 0 := by
      dsimp [T]; field_simp [hq0_pos.ne', hP.theta_pos.ne', hc.ne']; ring
    linarith
  have hq_zero : q t = 0 := by
    have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := q) (V' := fun τ ↦ 2 * P.theta * z τ 1 * q τ) (lam := -(2 * P.theta * (y_ + z_)))
      hq_cont (fun τ hτ ↦ (hq_deriv τ hτ).hasDerivWithinAt) (fun τ hτ ↦ by
        have hzs1 : z τ 1 ≤ y_ + z_ := by linarith [(hzc τ hτ).1 2, hz12 τ hτ]
        nlinarith [mul_nonneg (mul_pos two_pos hP.theta_pos).le (sq_nonneg (u τ))]) ht
    rw [hq0, zero_mul] at hle; exact le_antisymm hle (sq_nonneg _)
  have hzt1 : z t 1 = y_ := sub_eq_zero.mp (sq_eq_zero_iff.mp hq_zero)
  have hzt2 : z t 2 = z_ := by linarith [hz12 t ht]
  ext i; fin_cases i
  · exact hz0 t ht
  · exact hzt1
  · exact hzt2

end LeslieGowerParams

private lemma div_x_sq_add_ten_le (x : ℝ) : x / (x ^ 2 + 10) ≤ 1 / 5 := by
  have hden : 0 < x ^ 2 + 10 := by positivity
  rw [div_le_div_iff₀ hden (by norm_num)]; nlinarith [sq_nonneg (2 * x - 5)]

private lemma inv_x_add_one_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    1 / 3 ≤ (x + 1)⁻¹ ∧ (x + 1)⁻¹ ≤ 1 := by
  have hx1 : 0 < x + 1 := by linarith
  exact ⟨(le_inv_comm₀ (by norm_num) hx1).mpr (by linarith),
    inv_le_one_iff₀.mpr (Or.inr (by linarith))⟩

private lemma one_le_weighted_diag00 (c : ℝ) (hc : 0 ≤ c) {x : ℝ} (hx2 : x ≤ 2) :
    1 ≤ 1 * (1 - c * (x * 1 - 10) / ((1 ^ 2 + 10) * (x ^ 2 + 10))) := by
  have hpos : 0 ≤ c * (10 - x * 1) / ((1 ^ 2 + 10) * (x ^ 2 + 10)) :=
    div_nonneg (mul_nonneg hc (by linarith)) (by positivity)
  linarith [show 1 * (1 - c * (x * 1 - 10) / ((1 ^ 2 + 10) * (x ^ 2 + 10))) =
      1 + c * (10 - x * 1) / ((1 ^ 2 + 10) * (x ^ 2 + 10)) by ring]

/-- **Concrete Repair 1 witness**: `E_* = ![1, 1, 1]` is globally asymptotically stable in
`posOrthant` for `paramGlobalWeighted` (with weights `w = ![1, 1, 2]` on `[0, 2]`). -/
theorem isGloballyAsymptoticallyStableIn_paramGlobalWeighted :
    ODE.IsGloballyAsymptoticallyStableIn paramGlobalWeighted.vectorField posOrthant ![1, 1, 1] := by
  have hP := paramGlobalWeighted_isBiological.isPositive
  have hvf : paramGlobalWeighted.vectorField ![1, 1, 1] = 0 := eqCoexist_paramGlobalWeighted.2
  have hX : paramGlobalWeighted.a₁ / paramGlobalWeighted.b₁ < (2 : ℝ) := by
    simp only [paramGlobalWeighted_a₁, paramGlobalWeighted_b₁]; norm_num
  have hA : ∀ x ∈ Icc 0 2, 1 ≤ paramGlobalWeighted.weightedLyapunovMatrix ![1, 1, 2] 1 1 1 x 0 0 :=
    fun x hx ↦ by
      simp only [LeslieGowerParams.weightedLyapunovMatrix_def, Matrix.of_apply, vec_three_zero,
        paramGlobalWeighted_b₁, paramGlobalWeighted_c₁, paramGlobalWeighted_k₁,
        paramGlobalWeighted_p]
      exact one_le_weighted_diag00 ((1 / 10 : ℝ) * (1 + 1 / 2 * 1)) (by norm_num) hx.2
  refine paramGlobalWeighted.isGloballyAsymptoticallyStableIn_of_weightedLyapunov hP ![1, 1, 2]
    (fun i ↦ by fin_cases i <;> norm_num) one_pos one_pos one_pos hvf hX
    (m₁ := 1) (m₂ := 1 / 4) (m₃ := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
    hA (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨hu_lo, hu_hi⟩ := inv_x_add_one_bounds hx.1 hx.2
    have ht_nn : 0 ≤ x / (20 * (x ^ 2 + 10)) := div_nonneg hx.1 (by positivity)
    have ht_le : x / (20 * (x ^ 2 + 10)) ≤ 1 / 100 := by
      have h := div_x_sq_add_ten_le x
      rw [show x / (20 * (x ^ 2 + 10)) = (x / (x ^ 2 + 10)) / 20 by field_simp]; linarith
    have hB : paramGlobalWeighted.weightedLyapunovMatrix ![1, 1, 2] 1 1 1 x 1 1 =
        2 * (x + 1)⁻¹ := by
      simp only [LeslieGowerParams.weightedLyapunovMatrix_def, Matrix.of_apply, vec_three_one,
        paramGlobalWeighted_c₂, paramGlobalWeighted_k₂]; ring
    have hH : paramGlobalWeighted.weightedLyapunovMatrix ![1, 1, 2] 1 1 1 x 0 1 =
        x / (20 * (x ^ 2 + 10)) - (x + 1)⁻¹ := by
      simp only [LeslieGowerParams.weightedLyapunovMatrix_def, Matrix.of_apply, vec_three_zero,
        vec_three_one, paramGlobalWeighted_c₁, paramGlobalWeighted_c₂, paramGlobalWeighted_k₁,
        paramGlobalWeighted_k₂]
      field_simp; ring
    have hH_sq : (x / (20 * (x ^ 2 + 10)) - (x + 1)⁻¹) ^ 2 ≤ (x + 1)⁻¹ ^ 2 := by
      have habs : |x / (20 * (x ^ 2 + 10)) - (x + 1)⁻¹| ≤ (x + 1)⁻¹ :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      calc (x / (20 * (x ^ 2 + 10)) - (x + 1)⁻¹) ^ 2 =
            |x / (20 * (x ^ 2 + 10)) - (x + 1)⁻¹| ^ 2 := (sq_abs _).symm
        _ ≤ ((x + 1)⁻¹) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [hB, hH]
    have hAB : 2 * (x + 1)⁻¹ ≤
        paramGlobalWeighted.weightedLyapunovMatrix ![1, 1, 2] 1 1 1 x 0 0 * (2 * (x + 1)⁻¹) :=
      le_mul_of_one_le_left (by positivity [hu_lo]) (hA x hx)
    nlinarith [sq_nonneg ((x + 1)⁻¹ - 1)]
  · obtain ⟨hu_lo, hu_hi⟩ := inv_x_add_one_bounds hx.1 hx.2
    set u := (x + 1)⁻¹; set t := x / (20 * (x ^ 2 + 10))
    have ht_nn : 0 ≤ t := div_nonneg hx.1 (by positivity)
    have ht_le : t ≤ 1 / 100 := by
      have h := div_x_sq_add_ten_le x
      rw [show t = (x / (x ^ 2 + 10)) / 20 by dsimp [t]; field_simp]; linarith
    set Q := paramGlobalWeighted.weightedLyapunovMatrix ![1, 1, 2] 1 1 1 x
    have hB_eq : Q 1 1 = 2 * u := by
      simp only [Q, u, LeslieGowerParams.weightedLyapunovMatrix_def, Matrix.of_apply, vec_three_one,
        paramGlobalWeighted_c₂, paramGlobalWeighted_k₂]; ring
    have hC_eq : Q 2 2 = 2 * u := by
      simp only [Q, u, LeslieGowerParams.weightedLyapunovMatrix_def, Matrix.of_apply, vec_three_two,
        paramGlobalWeighted_c₃, paramGlobalWeighted_k₂]; ring
    have hF_eq : Q 1 2 = 2 * u - 1 / 4 := by
      simp only [Q, u, LeslieGowerParams.weightedLyapunovMatrix_def, Matrix.of_apply, vec_three_one,
        vec_three_two, paramGlobalWeighted_c₂, paramGlobalWeighted_c₃, paramGlobalWeighted_k₂,
        paramGlobalWeighted_theta]; ring
    have hH_eq : Q 0 1 = t - u := by
      simp only [Q, u, t, LeslieGowerParams.weightedLyapunovMatrix_def, Matrix.of_apply,
        vec_three_zero, vec_three_one, paramGlobalWeighted_c₁, paramGlobalWeighted_c₂,
        paramGlobalWeighted_k₁, paramGlobalWeighted_k₂]
      field_simp; ring
    have hG_eq : Q 0 2 = t / 2 - u := by
      simp only [Q, u, t, LeslieGowerParams.weightedLyapunovMatrix_def, Matrix.of_apply,
        vec_three_zero, vec_three_two, paramGlobalWeighted_c₁, paramGlobalWeighted_c₃,
        paramGlobalWeighted_k₁, paramGlobalWeighted_k₂, paramGlobalWeighted_p]
      field_simp; ring
    have hsym10 : Q 1 0 = Q 0 1 := by simp [Q, LeslieGowerParams.weightedLyapunovMatrix_def]
    have hsym20 : Q 2 0 = Q 0 2 := by simp [Q, LeslieGowerParams.weightedLyapunovMatrix_def]
    have hsym21 : Q 2 1 = Q 1 2 := by simp [Q, LeslieGowerParams.weightedLyapunovMatrix_def]
    have hdet_eq : Q.det =
        Q 0 0 * (u - 1 / 16) - (2 * u * (t / 2) ^ 2 + (1 / 2) * (u - t) * (u - t / 2)) := by
      rw [Matrix.det_fin_three, hsym10, hsym20, hsym21, hB_eq, hC_eq, hF_eq, hH_eq, hG_eq]; ring
    have hsub_pos : 0 < u - 1 / 16 := by linarith
    have hlead : u - 1 / 16 ≤ Q 0 0 * (u - 1 / 16) := le_mul_of_one_le_left hsub_pos.le (hA x hx)
    have ht_sq : (t / 2) ^ 2 ≤ 1 / 40000 := by nlinarith
    have hcross1 : 2 * u * (t / 2) ^ 2 ≤ 2 * u * (1 / 40000) := by nlinarith
    have hcross2 : (u - t) * (u - t / 2) ≤ u ^ 2 := by nlinarith
    have hu_sq : u ^ 2 ≤ u := by nlinarith
    linarith

/-- **Concrete Repair 2 witness**: `E_* = ![1, 1, 1]` is globally asymptotically stable in
`posOrthant` for `paramGlobalLaSalle` (with equal competition `c₂ = c₃ = 1`, `p = 1`, and
`w = ![1, 1, 1]` on `[0, 2]`). -/
theorem isGloballyAsymptoticallyStableIn_paramGlobalLaSalle :
    ODE.IsGloballyAsymptoticallyStableIn paramGlobalLaSalle.vectorField posOrthant ![1, 1, 1] := by
  have hP := paramGlobalLaSalle_isBiological.isPositive
  have hvf : paramGlobalLaSalle.vectorField ![1, 1, 1] = 0 := eqCoexist_paramGlobalLaSalle.2
  have hX : paramGlobalLaSalle.a₁ / paramGlobalLaSalle.b₁ < (2 : ℝ) := by
    simp only [paramGlobalLaSalle_a₁, paramGlobalLaSalle_b₁]; norm_num
  have hA : ∀ x ∈ Icc 0 2, 1 ≤ paramGlobalLaSalle.weightedLyapunovMatrix ![1, 1, 1] 1 1 1 x 0 0 :=
    fun x hx ↦ by
      simp only [LeslieGowerParams.weightedLyapunovMatrix_def, Matrix.of_apply, vec_three_zero,
        paramGlobalLaSalle_b₁, paramGlobalLaSalle_c₁, paramGlobalLaSalle_k₁, paramGlobalLaSalle_p]
      exact one_le_weighted_diag00 ((1 / 10 : ℝ) * (1 + 1 * 1)) (by norm_num) hx.2
  refine paramGlobalLaSalle.isGloballyAsymptoticallyStableIn_of_equalCompetition_lasalle hP rfl rfl
    ![1, 1, 1] one_pos one_pos rfl one_pos one_pos one_pos hvf hX (m₁ := 1) (m₂ := 1 / 4)
    (by norm_num) (by norm_num) hA fun x hx ↦ ?_
  obtain ⟨hu_lo, hu_hi⟩ := inv_x_add_one_bounds hx.1 hx.2
  have ht_nn : 0 ≤ x / (10 * (x ^ 2 + 10)) := div_nonneg hx.1 (by positivity)
  have ht_le : x / (10 * (x ^ 2 + 10)) ≤ 1 / 50 := by
    have h := div_x_sq_add_ten_le x
    rw [show x / (10 * (x ^ 2 + 10)) = (x / (x ^ 2 + 10)) / 10 by field_simp]; linarith
  have hB : paramGlobalLaSalle.weightedLyapunovMatrix ![1, 1, 1] 1 1 1 x 1 1 = (x + 1)⁻¹ := by
    simp only [LeslieGowerParams.weightedLyapunovMatrix_def, Matrix.of_apply, vec_three_one,
      paramGlobalLaSalle_c₂, paramGlobalLaSalle_k₂]; ring
  have hH : paramGlobalLaSalle.weightedLyapunovMatrix ![1, 1, 1] 1 1 1 x 0 1 =
      (x / (10 * (x ^ 2 + 10)) - (x + 1)⁻¹) / 2 := by
    simp only [LeslieGowerParams.weightedLyapunovMatrix_def, Matrix.of_apply, vec_three_zero,
      vec_three_one, paramGlobalLaSalle_c₁, paramGlobalLaSalle_c₂, paramGlobalLaSalle_k₁,
      paramGlobalLaSalle_k₂]
    field_simp
  have hH_sq : ((x / (10 * (x ^ 2 + 10)) - (x + 1)⁻¹) / 2) ^ 2 ≤ ((x + 1)⁻¹ / 2) ^ 2 := by
    have habs : |x / (10 * (x ^ 2 + 10)) - (x + 1)⁻¹| ≤ (x + 1)⁻¹ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc ((x / (10 * (x ^ 2 + 10)) - (x + 1)⁻¹) / 2) ^ 2
        = (|x / (10 * (x ^ 2 + 10)) - (x + 1)⁻¹| / 2) ^ 2 := by
          rw [div_pow, div_pow, sq_abs]
      _ ≤ ((x + 1)⁻¹ / 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [hB, hH]
  have hAB : (x + 1)⁻¹ ≤
      paramGlobalLaSalle.weightedLyapunovMatrix ![1, 1, 1] 1 1 1 x 0 0 * (x + 1)⁻¹ :=
    le_mul_of_one_le_left (by positivity [hu_lo]) (hA x hx)
  nlinarith [sq_nonneg ((x + 1)⁻¹ - 2)]

end Papers.arxiv_1706_09144
