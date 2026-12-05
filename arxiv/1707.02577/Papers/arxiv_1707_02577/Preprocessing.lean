module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Dariusz Leniowski, Claire
   Mathieu, "Dynamic clustering to minimize the sum of radii", arXiv:1707.02577,
   https://arxiv.org/abs/1707.02577. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1707_02577.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Discretization of Radii (Section 2.1, Lemma 1)

Formalizes Section 2.1 (`lemma:preprocessing`) of Monika Henzinger, Dariusz Leniowski, and
Claire Mathieu, *Dynamic clustering to minimize the sum of radii* (`arXiv:1707.02577`).

## Main results

* `discretize_ball_cover`: given any valid ball cover `B` of a client set `C`, there exists a
  discretized cover `S` of facility-logradius pairs `⟨j, r⟩` with `j ∈ F`,
  `ρ_min ≤ r ≤ ρ_max`, `f_min ≤ f_j ≤ 5^r ≤ 5 * W`, covering `C` by closed balls `B(j, 5^r)`,
  satisfying both `∑ 5^r ≤ 5 * ballCoverCost f B` and
  `∑ (f_j + 5^r) ≤ 6 * ballCoverCost f B`.
* `lemma_preprocessing`: Lemma 1 (`lemma:preprocessing`, `main.tex:348-360`): for every client
  set `C ⊆ V`, there exists a discretized valid ball cover whose radii are integer powers of `5`
  in `[f_j, 5 * W]` and whose cost is at most `10 * optCost F f C` (in fact `≤ 6 * optCost`).
-/

public section

namespace Papers.arxiv_1707_02577

universe u

/-- A finite set `S` of facility-logradius pairs `⟨j, r⟩` is a valid discretized cover for client
set `C` if every pair satisfies `j ∈ F`, `ρ_min ≤ r ≤ ρ_max`, `f_j ≤ 5^r ≤ 5 * W`, and the closed
balls `B(j, 5^r)` cover `C`. -/
def IsDiscretizedCover {V : Type u} [MetricSpace V] (F : Finset V) (f : V → ℝ) (fMin W : ℝ)
    (C : Set V) (S : Finset (FacilityPair V)) : Prop :=
  (∀ u ∈ S, u.fac ∈ F ∧ minLogRadius fMin ≤ u.level ∧ u.level ≤ maxLogRadius W ∧
    f u.fac ≤ (5 : ℝ) ^ u.level ∧ (5 : ℝ) ^ u.level ≤ 5 * W) ∧
    ∀ c ∈ C, ∃ u ∈ S, c ∈ Metric.closedBall u.fac ((5 : ℝ) ^ u.level)

/-- Every pair in a discretized cover satisfies the facility, logradius, and radius bounds. -/
theorem IsDiscretizedCover.pair_prop {V : Type u} [MetricSpace V] {F : Finset V} {f : V → ℝ}
    {fMin W : ℝ} {C : Set V} {S : Finset (FacilityPair V)}
    (hS : IsDiscretizedCover F f fMin W C S) {u : FacilityPair V} (hu : u ∈ S) :
    u.fac ∈ F ∧ minLogRadius fMin ≤ u.level ∧ u.level ≤ maxLogRadius W ∧
      f u.fac ≤ (5 : ℝ) ^ u.level ∧ (5 : ℝ) ^ u.level ≤ 5 * W :=
  hS.1 u hu

/-- Every client in `C` is covered by some ball `B(u.fac, 5^u.level)` with `u ∈ S`. -/
theorem IsDiscretizedCover.covers {V : Type u} [MetricSpace V] {F : Finset V} {f : V → ℝ}
    {fMin W : ℝ} {C : Set V} {S : Finset (FacilityPair V)}
    (hS : IsDiscretizedCover F f fMin W C S) {c : V} (hc : c ∈ C) :
    ∃ u ∈ S, c ∈ Metric.closedBall u.fac ((5 : ℝ) ^ u.level) :=
  hS.2 c hc

/-- The ball collection `{B(j, 5^r) | ⟨j, r⟩ ∈ S}` associated with a discretized pair set `S`. -/
noncomputable def discretizedToBallCover {V : Type u} (S : Finset (FacilityPair V)) :
    Finset (FacilityBall V) := by
  classical
  exact S.image fun u ↦ ⟨u.fac, (5 : ℝ) ^ u.level⟩

/-- A valid discretized cover yields a valid ball cover. -/
theorem discretizedToBallCover_isValid {V : Type u} [MetricSpace V] {F : Finset V} {f : V → ℝ}
    {fMin W : ℝ} {C : Set V} {S : Finset (FacilityPair V)}
    (hS : IsDiscretizedCover F f fMin W C S) :
    IsValidBallCover F C (discretizedToBallCover S) := by
  classical
  rw [isValidBallCover_iff]
  refine ⟨?_, ?_⟩
  · intro b hb
    unfold discretizedToBallCover at hb
    rw [Finset.mem_image] at hb
    obtain ⟨u, hu, rfl⟩ := hb
    exact ⟨(hS.1 u hu).1, by positivity⟩
  · intro c hc
    obtain ⟨u, hu, hcu⟩ := hS.2 c hc
    refine ⟨⟨u.fac, (5 : ℝ) ^ u.level⟩, ?_, hcu⟩
    unfold discretizedToBallCover
    exact Finset.mem_image.mpr ⟨u, hu, rfl⟩

/-- The cost of `discretizedToBallCover S` equals `∑ u ∈ S, (f u.fac + 5^u.level)`. -/
theorem ballCoverCost_discretizedToBallCover {V : Type u} (f : V → ℝ)
    (S : Finset (FacilityPair V)) :
    ballCoverCost f (discretizedToBallCover S) = ∑ u ∈ S, (f u.fac + (5 : ℝ) ^ u.level) := by
  classical
  rw [ballCoverCost_eq_sum]
  unfold discretizedToBallCover
  rw [Finset.sum_image]
  intro u₁ _ u₂ _ h
  have hfac : u₁.fac = u₂.fac := congrArg FacilityBall.center h
  have hpow : (5 : ℝ) ^ u₁.level = (5 : ℝ) ^ u₂.level := congrArg FacilityBall.radius h
  have hrpow : (5 : ℝ) ^ (u₁.level : ℝ) = (5 : ℝ) ^ (u₂.level : ℝ) := by
    simpa [Real.rpow_intCast] using hpow
  have hlevR : (u₁.level : ℝ) = (u₂.level : ℝ) :=
    Real.rpow_right_inj (by norm_num : (0 : ℝ) < 5) (by norm_num : (5 : ℝ) ≠ 1) |>.mp hrpow
  have hlev : u₁.level = u₂.level := by exact_mod_cast hlevR
  exact FacilityPair.ext hfac hlev

/-- Discretizing any valid ball cover `B` produces a discretized cover `S` whose radii are integer
powers of `5` in `[f_j, 5 * W]` with `∑ 5^r ≤ 5 * cost(B)` and `∑ (f_j + 5^r) ≤ 6 * cost(B)`. -/
theorem discretize_ball_cover {V : Type u} [MetricSpace V] {F : Finset V} (hF : F.Nonempty)
    {f : V → ℝ} {W : ℝ} (hf : ∀ j ∈ F, 0 < f j)
    (hfW : minOpeningCost F hF f ≤ W) (hW : ∀ x y : V, dist x y ≤ W)
    {C : Set V} {B : Finset (FacilityBall V)} (hB : IsValidBallCover F C B) :
    ∃ S : Finset (FacilityPair V),
      IsDiscretizedCover F f (minOpeningCost F hF f) W C S ∧
      (∑ u ∈ S, (5 : ℝ) ^ u.level) ≤ 5 * ballCoverCost f B ∧
      (∑ u ∈ S, (f u.fac + (5 : ℝ) ^ u.level)) ≤ 6 * ballCoverCost f B := by
  classical
  set fMin := minOpeningCost F hF f
  have hfMin_pos : 0 < fMin := minOpeningCost_pos hF hf
  have hW_pos : 0 < W := lt_of_lt_of_le hfMin_pos hfW
  have hf_nn : ∀ j ∈ F, 0 ≤ f j := fun j hj ↦ le_of_lt (hf j hj)
  by_cases hbig : ∃ b ∈ B, W < max (f b.center) b.radius
  · -- Case 1: Some ball has `max(f_j, R) > W`; replace entire solution by `⟨j_min, ρ_max⟩`.
    obtain ⟨b₀, hb₀, hb₀_gt⟩ := hbig
    obtain ⟨jMin, hjMin, hjMin_eq⟩ := exists_mem_eq_minOpeningCost hF f
    have hsingle : f b₀.center + b₀.radius ≤ ballCoverCost f B :=
      ballCoverCost_single_le hf_nn hB hb₀
    have hcost_gt_W : W < ballCoverCost f B := by
      have hfb : 0 < f b₀.center := hf b₀.center (hB.mem_fac hb₀)
      have hrb : 0 ≤ b₀.radius := hB.radius_nonneg hb₀
      have hmax_le : max (f b₀.center) b₀.radius ≤ f b₀.center + b₀.radius :=
        max_le (by linarith) (by linarith)
      linarith
    have h5 : (5 : ℝ) ^ maxLogRadius W < 5 * W := zpow_maxLogRadius_lt_five_mul hW_pos
    refine ⟨{⟨jMin, maxLogRadius W⟩}, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro u hu
        rw [Finset.mem_singleton] at hu
        subst hu
        refine ⟨hjMin, minLogRadius_le_maxLogRadius hfMin_pos hfW, le_rfl, ?_, ?_⟩
        · rw [hjMin_eq]
          exact le_trans hfW (le_zpow_maxLogRadius hW_pos)
        · exact le_of_lt h5
      · intro c _
        refine ⟨⟨jMin, maxLogRadius W⟩, Finset.mem_singleton_self _, ?_⟩
        exact Metric.mem_closedBall.mpr (le_trans (hW c jMin) (le_zpow_maxLogRadius hW_pos))
    · simp only [Finset.sum_singleton]
      linarith
    · simp only [Finset.sum_singleton, hjMin_eq]
      linarith
  · -- Case 2: Every ball has `max(f_j, R) ≤ W`; lift each radius to `5^⌈log_5 max(f_j, R)⌉`.
    push Not at hbig
    let lift : FacilityBall V → FacilityPair V :=
      fun b ↦ ⟨b.center, ⌈Real.logb 5 (max (f b.center) b.radius)⌉⟩
    have hlift_bound : ∀ b ∈ B,
        (5 : ℝ) ^ (lift b).level < 5 * max (f b.center) b.radius := by
      intro b hb
      have hfb : 0 < f b.center := hf b.center (hB.mem_fac hb)
      have hR1_pos : 0 < max (f b.center) b.radius := lt_of_lt_of_le hfb (le_max_left _ _)
      have h1 : (⌈Real.logb 5 (max (f b.center) b.radius)⌉ : ℝ) <
          Real.logb 5 (max (f b.center) b.radius) + 1 := Int.ceil_lt_add_one _
      have h2 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 5) h1
      rw [Real.rpow_intCast, Real.rpow_add (by norm_num : (0 : ℝ) < 5), Real.rpow_one,
        Real.rpow_logb (by norm_num : (0 : ℝ) < 5) (by norm_num : (5 : ℝ) ≠ 1) hR1_pos,
        mul_comm] at h2
      exact h2
    refine ⟨B.image lift, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro u hu
        rw [Finset.mem_image] at hu
        obtain ⟨b, hb, rfl⟩ := hu
        have hmem := hB.mem_fac hb
        have hfb : 0 < f b.center := hf b.center hmem
        have hR1_pos : 0 < max (f b.center) b.radius := lt_of_lt_of_le hfb (le_max_left _ _)
        have hR1_ge : fMin ≤ max (f b.center) b.radius :=
          le_trans (minOpeningCost_le hF f hmem) (le_max_left _ _)
        have hR1_le : max (f b.center) b.radius ≤ W := hbig b hb
        refine ⟨hmem, ?_, ?_, ?_, ?_⟩
        · have hlog : Real.logb 5 fMin ≤ Real.logb 5 (max (f b.center) b.radius) :=
            Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 5) hfMin_pos hR1_ge
          have hle : (minLogRadius fMin : ℝ) ≤
              (⌈Real.logb 5 (max (f b.center) b.radius)⌉ : ℝ) :=
            le_trans (minLogRadius_le_logb fMin) (le_trans hlog (Int.le_ceil _))
          exact_mod_cast hle
        · exact ceil_logb_le_maxLogRadius hR1_pos hR1_le
        · have hle : max (f b.center) b.radius ≤
              (5 : ℝ) ^ (⌈Real.logb 5 (max (f b.center) b.radius)⌉ : ℤ) :=
            (le_zpow_five_iff_logb_le hR1_pos _).mpr (Int.le_ceil _)
          exact le_trans (le_max_left _ _) hle
        · linarith [hlift_bound b hb]
      · intro c hc
        obtain ⟨b, hb, hcb⟩ := hB.covers hc
        have hfb : 0 < f b.center := hf b.center (hB.mem_fac hb)
        have hR1_pos : 0 < max (f b.center) b.radius := lt_of_lt_of_le hfb (le_max_left _ _)
        have hrad_le : b.radius ≤ (5 : ℝ) ^ (lift b).level :=
          le_trans (le_max_right _ _) ((le_zpow_five_iff_logb_le hR1_pos _).mpr (Int.le_ceil _))
        exact ⟨lift b, Finset.mem_image_of_mem lift hb,
          Metric.closedBall_subset_closedBall hrad_le hcb⟩
    · have himg : ∑ u ∈ B.image lift, (5 : ℝ) ^ u.level ≤ ∑ b ∈ B, (5 : ℝ) ^ (lift b).level :=
        Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
      have hterm : ∑ b ∈ B, (5 : ℝ) ^ (lift b).level ≤ ∑ b ∈ B, 5 * (f b.center + b.radius) := by
        refine Finset.sum_le_sum fun b hb ↦ ?_
        have hfb : 0 < f b.center := hf b.center (hB.mem_fac hb)
        have hrb : 0 ≤ b.radius := hB.radius_nonneg hb
        have hmax_le : max (f b.center) b.radius ≤ f b.center + b.radius :=
          max_le (by linarith) (by linarith)
        linarith [hlift_bound b hb]
      rw [ballCoverCost_eq_sum, Finset.mul_sum]
      exact le_trans himg hterm
    · have himg : ∑ u ∈ B.image lift, (f u.fac + (5 : ℝ) ^ u.level) ≤
          ∑ b ∈ B, (f (lift b).fac + (5 : ℝ) ^ (lift b).level) := by
        refine Finset.sum_image_le_of_nonneg fun u hu ↦ ?_
        rw [Finset.mem_image] at hu
        obtain ⟨b, hb, rfl⟩ := hu
        have hfb : 0 < f b.center := hf b.center (hB.mem_fac hb)
        change 0 ≤ f b.center + (5 : ℝ) ^ (lift b).level
        positivity
      have hterm : ∑ b ∈ B, (f (lift b).fac + (5 : ℝ) ^ (lift b).level) ≤
          ∑ b ∈ B, 6 * (f b.center + b.radius) := by
        refine Finset.sum_le_sum fun b hb ↦ ?_
        have hfb : 0 < f b.center := hf b.center (hB.mem_fac hb)
        have hrb : 0 ≤ b.radius := hB.radius_nonneg hb
        have hmax_le : max (f b.center) b.radius ≤ f b.center + b.radius :=
          max_le (by linarith) (by linarith)
        have hlt := hlift_bound b hb
        change f b.center + (5 : ℝ) ^ (lift b).level ≤ 6 * (f b.center + b.radius)
        linarith
      rw [ballCoverCost_eq_sum, Finset.mul_sum]
      exact le_trans himg hterm

/-- **Lemma 1 (`lemma:preprocessing`, `main.tex:348-360`)**: For every subset of clients `C ⊆ V`,
there exists a valid clustering solution whose balls all have radii `R = 5^r` (for integer
logradii `r ∈ [ρ_min, ρ_max]`) satisfying `f_min ≤ f_j ≤ R ≤ 5 * W`, and whose total cost is at
most `6 * OPT(C)` (hence `≤ 10 * OPT(C)` and `O(OPT(C))`). -/
theorem lemma_preprocessing {V : Type u} [MetricSpace V] {F : Finset V} (hF : F.Nonempty)
    {f : V → ℝ} {W : ℝ} (hf : ∀ j ∈ F, 0 < f j)
    (hfW : minOpeningCost F hF f ≤ W) (hW : ∀ x y : V, dist x y ≤ W)
    (C : Set V) :
    ∃ B : Finset (FacilityBall V),
      IsValidBallCover F C B ∧
      (∀ b ∈ B, minOpeningCost F hF f ≤ f b.center ∧ f b.center ≤ b.radius ∧
        b.radius ≤ 5 * W ∧ ∃ r : ℤ, b.radius = (5 : ℝ) ^ r) ∧
      ballCoverCost f B ≤ 6 * optCost F f C := by
  classical
  set fMin := minOpeningCost F hF f
  have hfMin_pos : 0 < fMin := minOpeningCost_pos hF hf
  have hW_pos : 0 < W := lt_of_lt_of_le hfMin_pos hfW
  let allPairs : Finset (FacilityPair V) :=
    (F ×ˢ Finset.Icc (minLogRadius fMin) (maxLogRadius W)).image fun p ↦ ⟨p.1, p.2⟩
  let goodSets : Finset (Finset (FacilityPair V)) :=
    allPairs.powerset.filter fun S ↦ IsDiscretizedCover F f fMin W C S
  have hgood_ne : goodSets.Nonempty := by
    have ⟨j₀, hj₀⟩ := hF
    have hvalid := isValidBallCover_singleton_of_diam (C := C) hj₀ (le_of_lt hW_pos) hW
    obtain ⟨S, hS, _, _⟩ := discretize_ball_cover hF hf hfW hW hvalid
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hS⟩⟩
    intro u hu
    have ⟨hfac, hlo, hhi, _, _⟩ := hS.1 u hu
    exact Finset.mem_image.mpr ⟨(u.fac, u.level),
      Finset.mem_product.mpr ⟨hfac, Finset.mem_Icc.mpr ⟨hlo, hhi⟩⟩, rfl⟩
  let costFn : Finset (FacilityPair V) → ℝ := fun S ↦ ∑ u ∈ S, (f u.fac + (5 : ℝ) ^ u.level)
  obtain ⟨Smin, hSmin_mem, hSmin_le⟩ :=
    Finset.exists_min_image goodSets costFn hgood_ne
  have hSmin : IsDiscretizedCover F f fMin W C Smin := (Finset.mem_filter.mp hSmin_mem).2
  refine ⟨discretizedToBallCover Smin, discretizedToBallCover_isValid hSmin, ?_, ?_⟩
  · intro b hb
    unfold discretizedToBallCover at hb
    rw [Finset.mem_image] at hb
    obtain ⟨u, hu, rfl⟩ := hb
    have ⟨hfac, _, _, hfu, h5W⟩ := hSmin.1 u hu
    exact ⟨minOpeningCost_le hF f hfac, hfu, h5W, u.level, rfl⟩
  · rw [ballCoverCost_discretizedToBallCover]
    have hbound : costFn Smin / 6 ≤ optCost F f C := by
      refine le_optCost_of_forall hF (le_of_lt hW_pos) hW fun B hB ↦ ?_
      obtain ⟨S, hS, _, hScost⟩ := discretize_ball_cover hF hf hfW hW hB
      have hS_mem : S ∈ goodSets := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hS⟩
        intro u hu
        have ⟨hfac, hlo, hhi, _, _⟩ := hS.1 u hu
        exact Finset.mem_image.mpr ⟨(u.fac, u.level),
          Finset.mem_product.mpr ⟨hfac, Finset.mem_Icc.mpr ⟨hlo, hhi⟩⟩, rfl⟩
      have hle := hSmin_le S hS_mem
      linarith
    linarith

end Papers.arxiv_1707_02577

end
