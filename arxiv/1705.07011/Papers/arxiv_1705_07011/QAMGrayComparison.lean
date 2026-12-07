module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Sheikh, Alexandre Graell i Amat,
   Gianluigi Liva, "Achievable Information Rates for Coded Modulation with Hard Decision
   Decoding for Coherent Fiber-Optic Systems", arXiv:1705.07011 (v7),
   https://arxiv.org/abs/1705.07011, DOI: https://doi.org/10.1109/JLT.2017.2766978. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1705_07011.PAMProductChannel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Gray-Code Bit Error Bounds and Coupled AWGN Rate Comparisons for Square QAM

This module builds on `Papers/arxiv_1705_07011/PAMProductChannel.lean` to prove the analytical
Section V-A rate comparisons of `arXiv:1705.07011v7` directly on unit-energy `16`-QAM, `64`-QAM,
and `256`-QAM over complex AWGN with Voronoi hard detection `hardDecisionDMC` and Gray labeling
`squareQAMGrayLabel`:

1. **Gray Bit Error Bounds & Non-Identical Bit Reliabilities (`avgBitErrorProb_pam_gray_le`,
   `exists_inducedBitErrorProb_lt_pam_gray`)**: establishes the Gray-code average bit error bound
   $\bar{\epsilon}_{\mathsf{PAM}} \le \frac{2}{k}(1 - 2^{-k}) Q(u) + 2 Q(3u)$ (where
   $u = d / \sigma$ is the normalized half-distance) and proves strictly unequal bit-level error
   probabilities on Gray-labeled $2^k$-PAM whenever $k \nmid (2^k - 1)$ (in particular for $16$-,
   $64$-, and $256$-QAM).
2. **Elementary Gaussian Tail and Binary Entropy Bounds**: explicit rational enclosures for
   `Q(1)`, `Q(3)`, and `binaryEntropy2` via `Real.exp_one_*`, `Real.pi_*`, and Birnbaum/Mitrinovic
   bounds.
3. **Coupled AWGN QAM Benchmarks (`qam16_hdd_bw_gt_sw`, `qam64_hdd_bw_gt_sw`,
   `qam256_hdd_bw_gt_sw`)**: exhibits explicit AWGN noise standard deviations `σ > 0` on
   `qam16Constellation`, `qam64Constellation`, and `qam256Constellation` with
   $$0 < I_{\mathsf{HDD-SW}}^{\mathsf{gmi}} < I_{\mathsf{HDD-BW}}^{\mathsf{gmi}} <
     I_{\mathsf{HdChaD-BW}}^{\mathsf{gmi}}$$
   (and for $64$-QAM verifies the rate separation across the spectral efficiency threshold of $3$
   bits/symbol).

## Main declarations

* `Papers.arxiv_1705_07011.avgBitErrorProb_pam_gray_le`,
  `Papers.arxiv_1705_07011.exists_inducedBitErrorProb_lt_pam_gray`.
* `Papers.arxiv_1705_07011.qam16_hdd_bw_gt_sw`,
  `Papers.arxiv_1705_07011.qam64_hdd_bw_gt_sw`,
  `Papers.arxiv_1705_07011.qam256_hdd_bw_gt_sw`.

## Source correspondence

Corresponds to Section IV and Section V-A (lines 320–381) of
`CMH_finalversion_v02_arxive.tex` (`arXiv:1705.07011v7`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset PaperLib

namespace Papers.arxiv_1705_07011

/-! ### 3. Gray-Code Bit Error Bounds and Unequal Bit Reliabilities on 1D PAM -/

section PAMGrayBitBounds

private lemma sum_union_le_add {α : Type*} [DecidableEq α] (s t : Finset α)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ ↦ hf x
  linarith

private lemma pamDecisionProb_succ_bounds {k : ℕ} (_hk : 1 ≤ k) {σ : ℝ} (_hσ : 0 < σ)
    {x xHat : Fin (2 ^ k)} (hx : xHat.1 = x.1 + 1) :
    ProbabilityTheory.gaussianQ (pamHalfDist k / σ) -
        ProbabilityTheory.gaussianQ (3 * (pamHalfDist k / σ)) ≤
      pamDecisionProb k σ x xHat ∧
      pamDecisionProb k σ x xHat ≤ ProbabilityTheory.gaussianQ (pamHalfDist k / σ) := by
  have hx1_pos : 0 < xHat.1 := by omega
  have heq1 : (pamMid k xHat.1 - pamCoord k x) / σ = pamHalfDist k / σ := by
    rw [pamMid_sub_pamCoord, hx]; push_cast; ring
  rw [pamDecisionProb_def, pamUpperTail_of_pos_of_lt x hx1_pos xHat.2, heq1]
  by_cases hlast : xHat.1 + 1 = 2 ^ k
  · rw [hlast, pamUpperTail_pow, sub_zero]
    exact ⟨by linarith [ProbabilityTheory.gaussianQ_nonneg (3 * (pamHalfDist k / σ))], le_rfl⟩
  · have hlt : xHat.1 + 1 < 2 ^ k := by omega
    have heq2 : (pamMid k (xHat.1 + 1) - pamCoord k x) / σ = 3 * (pamHalfDist k / σ) := by
      rw [pamMid_sub_pamCoord, hx]; push_cast; ring
    rw [pamUpperTail_of_pos_of_lt x (Nat.succ_pos _) hlt, heq2]
    exact ⟨le_rfl, by linarith [ProbabilityTheory.gaussianQ_nonneg (3 * (pamHalfDist k / σ))]⟩

private lemma pamDecisionProb_pred_bounds {k : ℕ} (_hk : 1 ≤ k) {σ : ℝ} (_hσ : 0 < σ)
    {x xHat : Fin (2 ^ k)} (hx : xHat.1 + 1 = x.1) :
    ProbabilityTheory.gaussianQ (pamHalfDist k / σ) -
        ProbabilityTheory.gaussianQ (3 * (pamHalfDist k / σ)) ≤
      pamDecisionProb k σ x xHat ∧
      pamDecisionProb k σ x xHat ≤ ProbabilityTheory.gaussianQ (pamHalfDist k / σ) := by
  have hx_lt : xHat.1 + 1 < 2 ^ k := by omega
  have heq2 : (pamMid k (xHat.1 + 1) - pamCoord k x) / σ = -(pamHalfDist k / σ) := by
    rw [pamMid_sub_pamCoord, hx]; ring
  rw [pamDecisionProb_def, pamUpperTail_of_pos_of_lt x (Nat.succ_pos _) hx_lt, heq2,
    ProbabilityTheory.gaussianQ_neg]
  have hq3_nn : 0 ≤ ProbabilityTheory.gaussianQ (3 * (pamHalfDist k / σ)) :=
    ProbabilityTheory.gaussianQ_nonneg _
  by_cases hx0 : xHat.1 = 0
  · rw [hx0, pamUpperTail_zero, sub_sub_cancel]
    exact ⟨by linarith, le_rfl⟩
  · have hx0_pos : 0 < xHat.1 := Nat.pos_of_ne_zero hx0
    have heq1 : (pamMid k xHat.1 - pamCoord k x) / σ = -(3 * (pamHalfDist k / σ)) := by
      rw [pamMid_sub_pamCoord]
      have hcast : (x.1 : ℝ) = (xHat.1 : ℝ) + 1 := by exact_mod_cast hx.symm
      rw [hcast]; ring
    rw [pamUpperTail_of_pos_of_lt x hx0_pos xHat.2, heq1, ProbabilityTheory.gaussianQ_neg]
    exact ⟨by linarith, by linarith⟩

private lemma sum_pamDecisionProb_far_le {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ)
    (x : Fin (2 ^ k)) :
    (∑ xHat ∈ Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦
        xHat ≠ x ∧ xHat.1 ≠ x.1 + 1 ∧ xHat.1 + 1 ≠ x.1),
      pamDecisionProb k σ x xHat) ≤
      2 * ProbabilityTheory.gaussianQ (3 * (pamHalfDist k / σ)) := by
  have hsub_union :
      (Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦
          xHat ≠ x ∧ xHat.1 ≠ x.1 + 1 ∧ xHat.1 + 1 ≠ x.1)) ⊆
        Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦ xHat.1 + 2 ≤ x.1) ∪
        Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦ x.1 + 2 ≤ xHat.1) := by
    intro xHat hxHat
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hxHat ⊢
    have hne : xHat.1 ≠ x.1 := fun h ↦ hxHat.1 (Fin.ext h)
    omega
  have hsum_le_union :
      (∑ xHat ∈ Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦
          xHat ≠ x ∧ xHat.1 ≠ x.1 + 1 ∧ xHat.1 + 1 ≠ x.1),
        pamDecisionProb k σ x xHat) ≤
      (∑ xHat ∈ Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦ xHat.1 + 2 ≤ x.1),
        pamDecisionProb k σ x xHat) +
      (∑ xHat ∈ Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦ x.1 + 2 ≤ xHat.1),
        pamDecisionProb k σ x xHat) := by
    calc ∑ xHat ∈ Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦
            xHat ≠ x ∧ xHat.1 ≠ x.1 + 1 ∧ xHat.1 + 1 ≠ x.1),
          pamDecisionProb k σ x xHat
        ≤ ∑ xHat ∈ Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦ xHat.1 + 2 ≤ x.1) ∪
            Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦ x.1 + 2 ≤ xHat.1),
          pamDecisionProb k σ x xHat :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_union
            fun _ _ _ ↦ pamDecisionProb_nonneg hk hσ x _
      _ ≤ _ := sum_union_le_add _ _ (fun xHat ↦ pamDecisionProb_nonneg hk hσ x xHat)
  have hleft_le :
      (∑ xHat ∈ Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦ xHat.1 + 2 ≤ x.1),
        pamDecisionProb k σ x xHat) ≤
      ProbabilityTheory.gaussianQ (3 * (pamHalfDist k / σ)) := by
    by_cases hx2 : 2 ≤ x.1
    · have heq_range :
          (∑ xHat ∈ Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦ xHat.1 + 2 ≤ x.1),
            pamDecisionProb k σ x xHat) =
          ∑ m ∈ Finset.range (x.1 - 1),
            (pamUpperTail k σ x m - pamUpperTail k σ x (m + 1)) := by
        refine Finset.sum_bij (fun xHat _ ↦ xHat.1)
          (fun xHat hxHat ↦ Finset.mem_range.mpr (by
            have h := (Finset.mem_filter.mp hxHat).2; omega))
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, by have h := Finset.mem_range.mp hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have h := Finset.mem_range.mp hm; dsimp; omega⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [heq_range, Finset.sum_range_sub' (fun m ↦ pamUpperTail k σ x m) (x.1 - 1),
        pamUpperTail_zero]
      have hm_pos : 0 < x.1 - 1 := by omega
      have hm_lt : x.1 - 1 < 2 ^ k := by omega
      have heq_q : (pamMid k (x.1 - 1) - pamCoord k x) / σ = -(3 * (pamHalfDist k / σ)) := by
        rw [pamMid_sub_pamCoord]; push_cast [Nat.cast_sub (by omega : 1 ≤ x.1)]; ring
      rw [pamUpperTail_of_pos_of_lt x hm_pos hm_lt, heq_q, ProbabilityTheory.gaussianQ_neg,
        sub_sub_cancel]
    · have hemp : Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦ xHat.1 + 2 ≤ x.1) = ∅ := by
        ext xHat; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [hemp, Finset.sum_empty]
      exact ProbabilityTheory.gaussianQ_nonneg _
  have hright_le :
      (∑ xHat ∈ Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦ x.1 + 2 ≤ xHat.1),
        pamDecisionProb k σ x xHat) ≤
      ProbabilityTheory.gaussianQ (3 * (pamHalfDist k / σ)) := by
    by_cases hx2 : x.1 + 2 < 2 ^ k
    · have heq_ico :
          (∑ xHat ∈ Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦ x.1 + 2 ≤ xHat.1),
            pamDecisionProb k σ x xHat) =
          ∑ m ∈ Finset.Ico (x.1 + 2) (2 ^ k),
            (pamUpperTail k σ x m - pamUpperTail k σ x (m + 1)) := by
        refine Finset.sum_bij (fun xHat _ ↦ xHat.1)
          (fun xHat hxHat ↦ Finset.mem_Ico.mpr
            ⟨(Finset.mem_filter.mp hxHat).2, xHat.2⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [heq_ico, Finset.sum_Ico_eq_sum_range]
      have hshift :
          (∑ m ∈ Finset.range (2 ^ k - (x.1 + 2)),
            (pamUpperTail k σ x (x.1 + 2 + m) - pamUpperTail k σ x (x.1 + 2 + m + 1))) =
          pamUpperTail k σ x (x.1 + 2) - pamUpperTail k σ x (2 ^ k) := by
        have ht := Finset.sum_range_sub' (fun m ↦ pamUpperTail k σ x (x.1 + 2 + m))
          (2 ^ k - (x.1 + 2))
        simp only [Nat.add_zero] at ht
        rw [show x.1 + 2 + (2 ^ k - (x.1 + 2)) = 2 ^ k by omega] at ht
        convert ht using 2 with m
      have heq_q : (pamMid k (x.1 + 2) - pamCoord k x) / σ = 3 * (pamHalfDist k / σ) := by
        rw [pamMid_sub_pamCoord]; push_cast; ring
      rw [hshift, pamUpperTail_pow, sub_zero,
        pamUpperTail_of_pos_of_lt x (by omega) hx2, heq_q]
    · have hemp : Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦ x.1 + 2 ≤ xHat.1) = ∅ := by
        ext xHat; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [hemp, Finset.sum_empty]
      exact ProbabilityTheory.gaussianQ_nonneg _
  linarith

/-- **Gray-code average bit error bound for $2^k$-PAM**: for `1 ≤ k` and `0 < σ`, with
`u = pamHalfDist k / σ`,
$$\bar{\epsilon}_{\mathsf{PAM}} \le \frac{2}{k}(1 - 2^{-k}) Q(u) + 2 Q(3u).$$ -/
theorem avgBitErrorProb_pam_gray_le {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) :
    avgBitErrorProb k
        (inducedBitErrorProb (pamDecisionDMC hk σ hσ) (InformationTheory.grayCodeEquiv k)) ≤
      (2 / (k : ℝ)) * (1 - ((2 : ℝ) ^ k)⁻¹) * ProbabilityTheory.gaussianQ (pamHalfDist k / σ) +
        2 * ProbabilityTheory.gaussianQ (3 * (pamHalfDist k / σ)) := by
  classical
  set g := InformationTheory.grayCodeEquiv k
  set u := pamHalfDist k / σ
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcard : (Fintype.card (Fin (2 ^ k)) : ℝ) = (2 : ℝ) ^ k := by
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hsplit_x : ∀ (j : Fin k) (x : Fin (2 ^ k)),
      (∑ xHat ∈ Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦ g xHat j ≠ g x j),
        pamDecisionProb k σ x xHat) ≤
      (if h1 : x.1 + 1 < 2 ^ k then
          if g ⟨x.1 + 1, h1⟩ j ≠ g x j then ProbabilityTheory.gaussianQ u else 0
        else 0) +
      (if h0 : 0 < x.1 then
          if g ⟨x.1 - 1, by omega⟩ j ≠ g x j then ProbabilityTheory.gaussianQ u else 0
        else 0) +
      2 * ProbabilityTheory.gaussianQ (3 * u) := by
    intro j x
    let S := Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦ g xHat j ≠ g x j)
    let S_far := Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦
      xHat ≠ x ∧ xHat.1 ≠ x.1 + 1 ∧ xHat.1 + 1 ≠ x.1)
    let fAdj1 : ℝ := if h1 : x.1 + 1 < 2 ^ k then
        if g ⟨x.1 + 1, h1⟩ j ≠ g x j then pamDecisionProb k σ x ⟨x.1 + 1, h1⟩ else 0
      else 0
    let fAdj0 : ℝ := if h0 : 0 < x.1 then
        if g ⟨x.1 - 1, by omega⟩ j ≠ g x j then pamDecisionProb k σ x ⟨x.1 - 1, by omega⟩ else 0
      else 0
    have hS_split : (∑ xHat ∈ S, pamDecisionProb k σ x xHat) ≤
        fAdj1 + fAdj0 + ∑ xHat ∈ S_far, pamDecisionProb k σ x xHat := by
      let S_all := S_far ∪
        (if h1 : x.1 + 1 < 2 ^ k then
          if g ⟨x.1 + 1, h1⟩ j ≠ g x j then {⟨x.1 + 1, h1⟩} else ∅ else ∅) ∪
        (if h0 : 0 < x.1 then
          if g ⟨x.1 - 1, by omega⟩ j ≠ g x j then {⟨x.1 - 1, by omega⟩} else ∅ else ∅)
      have hsub : S ⊆ S_all := by
        intro xHat hxHat
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxHat
        have hxne : xHat ≠ x := fun h ↦ hxHat (by rw [h])
        by_cases h1 : xHat.1 = x.1 + 1
        · have hlt : x.1 + 1 < 2 ^ k := h1 ▸ xHat.2
          have hxHat_eq : xHat = ⟨x.1 + 1, hlt⟩ := Fin.ext h1
          have hgne : g ⟨x.1 + 1, hlt⟩ j ≠ g x j := hxHat_eq ▸ hxHat
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          simp [hlt, hgne, hxHat_eq]
        · by_cases h0 : xHat.1 + 1 = x.1
          · have hpos : 0 < x.1 := by omega
            have hxHat_eq : xHat = ⟨x.1 - 1, by omega⟩ := Fin.ext (Nat.eq_sub_of_add_eq h0)
            have hgne : g ⟨x.1 - 1, by omega⟩ j ≠ g x j := hxHat_eq ▸ hxHat
            refine Finset.mem_union_right _ ?_
            simp [hpos, hgne, hxHat_eq]
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxne, h1, h0⟩))
      have h1_le :
          (∑ xHat ∈ (if h1 : x.1 + 1 < 2 ^ k then
              if g ⟨x.1 + 1, h1⟩ j ≠ g x j then {⟨x.1 + 1, h1⟩} else ∅ else ∅),
            pamDecisionProb k σ x xHat) = fAdj1 := by
        dsimp [fAdj1]; split_ifs <;> simp
      have h0_le :
          (∑ xHat ∈ (if h0 : 0 < x.1 then
              if g ⟨x.1 - 1, by omega⟩ j ≠ g x j then {⟨x.1 - 1, by omega⟩} else ∅ else ∅),
            pamDecisionProb k σ x xHat) = fAdj0 := by
        dsimp [fAdj0]; split_ifs <;> simp
      calc ∑ xHat ∈ S, pamDecisionProb k σ x xHat
          ≤ ∑ xHat ∈ S_all, pamDecisionProb k σ x xHat :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun _ _ _ ↦ pamDecisionProb_nonneg hk hσ x _
        _ ≤ (∑ xHat ∈ S_far, pamDecisionProb k σ x xHat) + fAdj1 + fAdj0 := by
            have hd1 := sum_union_le_add
              (S_far ∪ if h1 : x.1 + 1 < 2 ^ k then
                if g ⟨x.1 + 1, h1⟩ j ≠ g x j then {⟨x.1 + 1, h1⟩} else ∅ else ∅)
              (if h0 : 0 < x.1 then
                if g ⟨x.1 - 1, by omega⟩ j ≠ g x j then {⟨x.1 - 1, by omega⟩} else ∅ else ∅)
              (fun xHat ↦ pamDecisionProb_nonneg hk hσ x xHat)
            have hd2 := sum_union_le_add
              S_far
              (if h1 : x.1 + 1 < 2 ^ k then
                if g ⟨x.1 + 1, h1⟩ j ≠ g x j then {⟨x.1 + 1, h1⟩} else ∅ else ∅)
              (fun xHat ↦ pamDecisionProb_nonneg hk hσ x xHat)
            rw [h0_le] at hd1
            rw [h1_le] at hd2
            linarith
        _ = fAdj1 + fAdj0 + ∑ xHat ∈ S_far, pamDecisionProb k σ x xHat := by ring
    have hf1_le : fAdj1 ≤ if x.1 + 1 < 2 ^ k then
        if h1 : x.1 + 1 < 2 ^ k then
          if g ⟨x.1 + 1, h1⟩ j ≠ g x j then ProbabilityTheory.gaussianQ u else 0
        else 0 else 0 := by
      dsimp [fAdj1]
      by_cases h1 : x.1 + 1 < 2 ^ k
      · simp only [ite_eq_left h1, dite_eq_left h1]
        by_cases hg : g ⟨x.1 + 1, h1⟩ j ≠ g x j
        · simp only [ite_eq_left hg]
          exact (pamDecisionProb_succ_bounds hk hσ (xHat := ⟨x.1 + 1, h1⟩) rfl).2
        · simp [hg]
      · simp [h1]
    have hf0_le : fAdj0 ≤ if 0 < x.1 then
        if h0 : 0 < x.1 then
          if g ⟨x.1 - 1, by omega⟩ j ≠ g x j then ProbabilityTheory.gaussianQ u else 0
        else 0 else 0 := by
      dsimp [fAdj0]
      by_cases h0 : 0 < x.1
      · simp only [ite_eq_left h0, dite_eq_left h0]
        by_cases hg : g ⟨x.1 - 1, by omega⟩ j ≠ g x j
        · simp only [ite_eq_left hg]
          exact (pamDecisionProb_pred_bounds hk hσ (xHat := ⟨x.1 - 1, by omega⟩)
            (by dsimp; omega)).2
        · simp [hg]
      · simp [h0]
    have hf1_simp : (if x.1 + 1 < 2 ^ k then
        if h1 : x.1 + 1 < 2 ^ k then
          if g ⟨x.1 + 1, h1⟩ j ≠ g x j then ProbabilityTheory.gaussianQ u else 0
        else 0 else 0) =
        if h1 : x.1 + 1 < 2 ^ k then
          if g ⟨x.1 + 1, h1⟩ j ≠ g x j then ProbabilityTheory.gaussianQ u else 0
        else 0 := by
      by_cases h1 : x.1 + 1 < 2 ^ k <;> simp [h1]
    have hf0_simp : (if 0 < x.1 then
        if h0 : 0 < x.1 then
          if g ⟨x.1 - 1, by omega⟩ j ≠ g x j then ProbabilityTheory.gaussianQ u else 0
        else 0 else 0) =
        if h0 : 0 < x.1 then
          if g ⟨x.1 - 1, by omega⟩ j ≠ g x j then ProbabilityTheory.gaussianQ u else 0
        else 0 := by
      by_cases h0 : 0 < x.1 <;> simp [h0]
    rw [hf1_simp] at hf1_le; rw [hf0_simp] at hf0_le
    have hfar_le := sum_pamDecisionProb_far_le hk hσ x
    linarith
  have hadj_sum_le : ∀ {a b : Fin (2 ^ k)} (hab : a.1 + 1 = b.1),
      (∑ j : Fin k, if g b j ≠ g a j then ProbabilityTheory.gaussianQ u else 0) ≤
        ProbabilityTheory.gaussianQ u := by
    intro a b hab
    have hlt : a.1 + 1 < 2 ^ k := hab ▸ b.2
    obtain ⟨r, hr⟩ := InformationTheory.grayCodeEquiv_adj hlt
    have ha_eq : a = ⟨a.1, Nat.lt_of_succ_lt hlt⟩ := Fin.ext rfl
    have hb_eq : b = ⟨a.1 + 1, hlt⟩ := Fin.ext hab.symm
    have hle :
        (∑ j : Fin k, if g b j ≠ g a j then ProbabilityTheory.gaussianQ u else 0) ≤
          ∑ j : Fin k, if j = r then ProbabilityTheory.gaussianQ u else 0 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : j = r
      · rw [ite_eq_left hj]
        split_ifs
        · exact le_rfl
        · exact ProbabilityTheory.gaussianQ_nonneg _
      · have heq : g b j = g a j := by
          rw [ha_eq, hb_eq]
          exact (hr j hj).symm
        simp [hj, heq]
    refine hle.trans ?_
    simp
  have hsum_all :
      (∑ j : Fin k, inducedBitErrorProb (pamDecisionDMC hk σ hσ) g j) ≤
        ((2 : ℝ) ^ k)⁻¹ *
          ((∑ x : Fin (2 ^ k), if x.1 + 1 < 2 ^ k then ProbabilityTheory.gaussianQ u else 0) +
           (∑ x : Fin (2 ^ k), if 0 < x.1 then ProbabilityTheory.gaussianQ u else 0) +
           (2 : ℝ) ^ k * ((k : ℝ) * (2 * ProbabilityTheory.gaussianQ (3 * u)))) := by
    simp_rw [inducedBitErrorProb_def, toReal_pamDecisionDMC_apply, hcard, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h2k_pos.le)
    rw [Finset.sum_comm]
    calc ∑ x : Fin (2 ^ k), ∑ j : Fin k,
          ∑ xHat ∈ Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦ g xHat j ≠ g x j),
            pamDecisionProb k σ x xHat
        ≤ ∑ x : Fin (2 ^ k),
            ((if x.1 + 1 < 2 ^ k then ProbabilityTheory.gaussianQ u else 0) +
              (if 0 < x.1 then ProbabilityTheory.gaussianQ u else 0) +
              (k : ℝ) * (2 * ProbabilityTheory.gaussianQ (3 * u))) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have hx_j := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hsplit_x j x
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul] at hx_j
          have h1_bound :
              (∑ j : Fin k, if h1 : x.1 + 1 < 2 ^ k then
                if g ⟨x.1 + 1, h1⟩ j ≠ g x j then ProbabilityTheory.gaussianQ u else 0 else 0) ≤
              if x.1 + 1 < 2 ^ k then ProbabilityTheory.gaussianQ u else 0 := by
            by_cases h1 : x.1 + 1 < 2 ^ k
            · simp only [dite_eq_left h1, ite_eq_left h1]
              exact hadj_sum_le (a := x) (b := ⟨x.1 + 1, h1⟩) rfl
            · simp [h1]
          have h0_bound :
              (∑ j : Fin k, if h0 : 0 < x.1 then
                if g ⟨x.1 - 1, by omega⟩ j ≠ g x j then ProbabilityTheory.gaussianQ u else 0
                else 0) ≤
              if 0 < x.1 then ProbabilityTheory.gaussianQ u else 0 := by
            by_cases h0 : 0 < x.1
            · simp only [dite_eq_left h0, ite_eq_left h0]
              simpa only [ne_comm] using
                hadj_sum_le (a := ⟨x.1 - 1, by omega⟩) (b := x) (by dsimp; omega)
            · simp [h0]
          linarith
      _ = (∑ x : Fin (2 ^ k), if x.1 + 1 < 2 ^ k then ProbabilityTheory.gaussianQ u else 0) +
            (∑ x : Fin (2 ^ k), if 0 < x.1 then ProbabilityTheory.gaussianQ u else 0) +
            (2 : ℝ) ^ k * ((k : ℝ) * (2 * ProbabilityTheory.gaussianQ (3 * u))) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hcount1 :
      (∑ x : Fin (2 ^ k), if x.1 + 1 < 2 ^ k then ProbabilityTheory.gaussianQ u else 0) =
        ((2 : ℝ) ^ k - 1) * ProbabilityTheory.gaussianQ u := by
    let xL : Fin (2 ^ k) := ⟨2 ^ k - 1, Nat.sub_lt (Nat.pow_pos (by decide)) Nat.one_pos⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xL)]
    have hxL : (if xL.1 + 1 < 2 ^ k then ProbabilityTheory.gaussianQ u else 0) = 0 := by
      have : ¬ xL.1 + 1 < 2 ^ k := by dsimp [xL]; omega
      simp [this]
    have hrest :
        (∑ x ∈ Finset.univ.erase xL,
          if x.1 + 1 < 2 ^ k then ProbabilityTheory.gaussianQ u else 0) =
        ∑ _x ∈ Finset.univ.erase xL, ProbabilityTheory.gaussianQ u :=
      Finset.sum_congr rfl fun x hx ↦ ite_eq_left (by
        have hne : x ≠ xL := (Finset.mem_erase.mp hx).1
        have hv : x.1 ≠ 2 ^ k - 1 := fun h ↦ hne (Fin.ext h)
        omega)
    rw [hxL, zero_add, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ xL),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub Nat.one_le_two_pow,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hcount0 :
      (∑ x : Fin (2 ^ k), if 0 < x.1 then ProbabilityTheory.gaussianQ u else 0) =
        ((2 : ℝ) ^ k - 1) * ProbabilityTheory.gaussianQ u := by
    let x₀ : Fin (2 ^ k) := ⟨0, Nat.pow_pos (by decide)⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)]
    have hx₀ : (if 0 < x₀.1 then ProbabilityTheory.gaussianQ u else 0) = 0 := by simp [x₀]
    have hrest :
        (∑ x ∈ Finset.univ.erase x₀,
          if 0 < x.1 then ProbabilityTheory.gaussianQ u else 0) =
        ∑ _x ∈ Finset.univ.erase x₀, ProbabilityTheory.gaussianQ u :=
      Finset.sum_congr rfl fun x hx ↦ ite_eq_left (by
        have hne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
        exact Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h))
    rw [hx₀, zero_add, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x₀),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub Nat.one_le_two_pow,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [hcount1, hcount0] at hsum_all
  rw [avgBitErrorProb_def]
  have hdiv :
      (k : ℝ)⁻¹ * (((2 : ℝ) ^ k)⁻¹ *
        (((2 : ℝ) ^ k - 1) * ProbabilityTheory.gaussianQ u +
         ((2 : ℝ) ^ k - 1) * ProbabilityTheory.gaussianQ u +
         (2 : ℝ) ^ k * ((k : ℝ) * (2 * ProbabilityTheory.gaussianQ (3 * u))))) =
      (2 / (k : ℝ)) * (1 - ((2 : ℝ) ^ k)⁻¹) * ProbabilityTheory.gaussianQ u +
        2 * ProbabilityTheory.gaussianQ (3 * u) := by
    field_simp [hk_pos.ne', h2k_pos.ne']
    ring
  calc (k : ℝ)⁻¹ * ∑ j : Fin k, inducedBitErrorProb (pamDecisionDMC hk σ hσ) g j
      ≤ (k : ℝ)⁻¹ * (((2 : ℝ) ^ k)⁻¹ *
          (((2 : ℝ) ^ k - 1) * ProbabilityTheory.gaussianQ u +
           ((2 : ℝ) ^ k - 1) * ProbabilityTheory.gaussianQ u +
           (2 : ℝ) ^ k * ((k : ℝ) * (2 * ProbabilityTheory.gaussianQ (3 * u))))) :=
        mul_le_mul_of_nonneg_left hsum_all (inv_nonneg.mpr hk_pos.le)
    _ = _ := hdiv

private def grayFlipCount (k : ℕ) (j : Fin k) : ℕ :=
  (Finset.univ.filter fun i : Fin (2 ^ k - 1) ↦
    InformationTheory.grayCodeEquiv k ⟨i.1, by omega⟩ j ≠
      InformationTheory.grayCodeEquiv k ⟨i.1 + 1, by omega⟩ j).card

private lemma sum_grayFlipCount (k : ℕ) :
    (∑ j : Fin k, grayFlipCount k j) = 2 ^ k - 1 := by
  classical
  have huniq : ∀ i : Fin (2 ^ k - 1),
      ∃! j : Fin k,
        InformationTheory.grayCodeEquiv k ⟨i.1, by omega⟩ j ≠
          InformationTheory.grayCodeEquiv k ⟨i.1 + 1, by omega⟩ j := by
    intro i
    have hlt : i.1 + 1 < 2 ^ k := by omega
    obtain ⟨r, hr⟩ := InformationTheory.grayCodeEquiv_adj hlt
    refine ⟨r, ?_, fun j hj ↦ by by_contra hne; exact hj (hr j hne)⟩
    intro heq
    apply (InformationTheory.grayCodeEquiv k).injective.ne
      (a₁ := ⟨i.1, Nat.lt_of_succ_lt hlt⟩) (a₂ := ⟨i.1 + 1, hlt⟩)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    ext j
    by_cases hj : j = r
    · subst hj; exact heq
    · exact hr j hj
  simp_rw [grayFlipCount, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin (2 ^ k - 1),
      (∑ j : Fin k, if InformationTheory.grayCodeEquiv k ⟨i.1, by omega⟩ j ≠
          InformationTheory.grayCodeEquiv k ⟨i.1 + 1, by omega⟩ j then 1 else 0) = 1 := by
    intro i
    obtain ⟨r, hr, huniq_r⟩ := huniq i
    rw [Finset.sum_eq_single r]
    · simp [hr]
    · intro j _ hj; exact ite_eq_right (fun h ↦ hj (huniq_r j h))
    · intro hnot; exact absurd (Finset.mem_univ r) hnot
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

private lemma exists_grayFlipCount_lt {k : ℕ} (hk : 1 ≤ k) (hndvd : ¬ k ∣ (2 ^ k - 1)) :
    ∃ j₀ j₁ : Fin k, grayFlipCount k j₀ + 1 ≤ grayFlipCount k j₁ ∧
      grayFlipCount k j₁ ≤ 2 ^ k - 1 := by
  have hmax : ∀ j : Fin k, grayFlipCount k j ≤ 2 ^ k - 1 := fun j ↦ by
    simpa [grayFlipCount] using
      Finset.card_filter_le (Finset.univ : Finset (Fin (2 ^ k - 1))) _
  have hnc : ∃ j₀ j₁ : Fin k, grayFlipCount k j₀ ≠ grayFlipCount k j₁ := by
    by_contra! hall
    let r₀ : Fin k := ⟨0, hk⟩
    have hsum := sum_grayFlipCount k
    have hconst : (∑ j : Fin k, grayFlipCount k j) = k * grayFlipCount k r₀ := by
      simp_rw [fun j ↦ hall j r₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    rw [hconst] at hsum
    exact hndvd ⟨grayFlipCount k r₀, hsum.symm⟩
  obtain ⟨a, b, hab⟩ := hnc
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, hlt, hmax b⟩
  · exact ⟨b, a, hgt, hmax a⟩

private lemma two_pow_mul_inducedBitErrorProb_gray_bounds {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ)
    (j : Fin k) :
    let u := pamHalfDist k / σ
    2 * (grayFlipCount k j : ℝ) *
        (ProbabilityTheory.gaussianQ u - ProbabilityTheory.gaussianQ (3 * u)) ≤
      (2 : ℝ) ^ k *
        inducedBitErrorProb (pamDecisionDMC hk σ hσ) (InformationTheory.grayCodeEquiv k) j ∧
      (2 : ℝ) ^ k *
        inducedBitErrorProb (pamDecisionDMC hk σ hσ) (InformationTheory.grayCodeEquiv k) j ≤
      2 * (grayFlipCount k j : ℝ) * ProbabilityTheory.gaussianQ u +
        2 * (2 : ℝ) ^ k * ProbabilityTheory.gaussianQ (3 * u) := by
  classical
  intro u
  set g := InformationTheory.grayCodeEquiv k
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hcard : (Fintype.card (Fin (2 ^ k)) : ℝ) = (2 : ℝ) ^ k := by
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hleft_cancel :
      (2 : ℝ) ^ k *
        inducedBitErrorProb (pamDecisionDMC hk σ hσ) g j =
      ∑ x : Fin (2 ^ k), ∑ xHat ∈ Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦ g xHat j ≠ g x j),
        pamDecisionProb k σ x xHat := by
    rw [inducedBitErrorProb_def, hcard, mul_inv_cancel_left₀ h2k_pos.ne']
    simp_rw [toReal_pamDecisionDMC_apply]
  let adjSet : Finset (Fin (2 ^ k - 1)) :=
    Finset.univ.filter fun i : Fin (2 ^ k - 1) ↦
      g ⟨i.1, by omega⟩ j ≠ g ⟨i.1 + 1, by omega⟩ j
  have hadj_lb :
      (∑ i ∈ adjSet,
        (pamDecisionProb k σ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ +
         pamDecisionProb k σ ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩)) ≤
      ∑ x : Fin (2 ^ k), ∑ xHat ∈ Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦ g xHat j ≠ g x j),
        pamDecisionProb k σ x xHat := by
    let upTerm (x : Fin (2 ^ k)) : ℝ :=
      if h1 : x.1 + 1 < 2 ^ k then
        if g ⟨x.1 + 1, h1⟩ j ≠ g x j then pamDecisionProb k σ x ⟨x.1 + 1, h1⟩ else 0
      else 0
    let dnTerm (x : Fin (2 ^ k)) : ℝ :=
      if h0 : 0 < x.1 then
        if g ⟨x.1 - 1, by omega⟩ j ≠ g x j then pamDecisionProb k σ x ⟨x.1 - 1, by omega⟩ else 0
      else 0
    have hrow_ge (x : Fin (2 ^ k)) :
        upTerm x + dnTerm x ≤
          ∑ xHat ∈ Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦ g xHat j ≠ g x j),
            pamDecisionProb k σ x xHat := by
      let S_adj : Finset (Fin (2 ^ k)) :=
        (if h1 : x.1 + 1 < 2 ^ k then
          if g ⟨x.1 + 1, h1⟩ j ≠ g x j then {⟨x.1 + 1, h1⟩} else ∅ else ∅) ∪
        (if h0 : 0 < x.1 then
          if g ⟨x.1 - 1, by omega⟩ j ≠ g x j then {⟨x.1 - 1, by omega⟩} else ∅ else ∅)
      have hsub : S_adj ⊆ Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦ g xHat j ≠ g x j) := by
        intro xHat hxHat
        simp only [S_adj, Finset.mem_union] at hxHat
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hxHat with h | h
        · split_ifs at h with h1 hg
          · rw [Finset.mem_singleton] at h; rw [h]; exact hg
          · simp at h
          · simp at h
        · split_ifs at h with h0 hg
          · rw [Finset.mem_singleton] at h; rw [h]; exact hg
          · simp at h
          · simp at h
      have hdisj : Disjoint
          (if h1 : x.1 + 1 < 2 ^ k then
            if g ⟨x.1 + 1, h1⟩ j ≠ g x j then ({⟨x.1 + 1, h1⟩} : Finset (Fin (2 ^ k))) else ∅
          else ∅)
          (if h0 : 0 < x.1 then
            if g ⟨x.1 - 1, by omega⟩ j ≠ g x j then
              ({⟨x.1 - 1, by omega⟩} : Finset (Fin (2 ^ k))) else ∅
          else ∅) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        split_ifs at ha1 <;> split_ifs at ha2 <;>
          simp only [Finset.notMem_empty, Finset.mem_singleton] at ha1 ha2
        have hv := congrArg Fin.val (ha1.symm.trans ha2)
        dsimp at hv; omega
      have hsum_adj : (∑ xHat ∈ S_adj, pamDecisionProb k σ x xHat) = upTerm x + dnTerm x := by
        rw [Finset.sum_union hdisj]
        congr 1
        · dsimp [upTerm]; split_ifs <;> simp
        · dsimp [dnTerm]; split_ifs <;> simp
      rw [← hsum_adj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pamDecisionProb_nonneg hk hσ x _
    have hup_eq : (∑ x : Fin (2 ^ k), upTerm x) =
        ∑ i ∈ adjSet, pamDecisionProb k σ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by
      have hfilt : (∑ x : Fin (2 ^ k), upTerm x) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) ↦
            ∃ h1 : x.1 + 1 < 2 ^ k, g ⟨x.1 + 1, h1⟩ j ≠ g x j), upTerm x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases h1 : x.1 + 1 < 2 ^ k
        · by_cases hg : g ⟨x.1 + 1, h1⟩ j ≠ g x j
          · simp [upTerm, h1, hg]
          · dsimp [upTerm]; rw [dite_eq_left h1, ite_eq_right hg, ite_eq_right]
            rintro ⟨_, h⟩; exact hg h
        · dsimp [upTerm]; rw [dite_eq_right h1, ite_eq_right]
          rintro ⟨h, _⟩; exact h1 h
      rw [hfilt]
      refine Finset.sum_bij (fun x hx ↦ ⟨x.1, by
          have h := (Finset.mem_filter.mp hx).2; obtain ⟨h1, _⟩ := h; omega⟩)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          obtain ⟨h1, hg⟩ := (Finset.mem_filter.mp hx).2; exact hg.symm⟩)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (2 ^ k - 1) → ℕ) h))
        (fun i hi ↦ have hi_lt := i.2; ⟨⟨i.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; omega,
            (Finset.mem_filter.mp hi).2.symm⟩⟩, rfl⟩)
        (fun x hx ↦ by
          obtain ⟨h1, hg⟩ := (Finset.mem_filter.mp hx).2
          dsimp [upTerm]; rw [dite_eq_left h1, ite_eq_left hg])
    have hdn_eq : (∑ x : Fin (2 ^ k), dnTerm x) =
        ∑ i ∈ adjSet, pamDecisionProb k σ ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ := by
      have hfilt : (∑ x : Fin (2 ^ k), dnTerm x) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) ↦
            ∃ h0 : 0 < x.1, g ⟨x.1 - 1, by omega⟩ j ≠ g x j), dnTerm x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases h0 : 0 < x.1
        · by_cases hg : g ⟨x.1 - 1, by omega⟩ j ≠ g x j
          · simp [dnTerm, h0, hg]
          · dsimp [dnTerm]; rw [dite_eq_left h0, ite_eq_right hg, ite_eq_right]
            rintro ⟨_, h⟩; exact hg h
        · dsimp [dnTerm]; rw [dite_eq_right h0, ite_eq_right]
          rintro ⟨h, _⟩; exact h0 h
      rw [hfilt]
      refine Finset.sum_bij (fun x hx ↦ ⟨x.1 - 1, by
          obtain ⟨h0, _⟩ := (Finset.mem_filter.mp hx).2; omega⟩)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          obtain ⟨h0, hg⟩ := (Finset.mem_filter.mp hx).2
          have hx_eq : (⟨(⟨x.1 - 1, by omega⟩ : Fin (2 ^ k - 1)).1 + 1, by omega⟩ : Fin (2 ^ k)) =
              x := Fin.ext (by dsimp; omega)
          rw [hx_eq]; exact hg⟩)
        (fun x₁ hx₁ x₂ hx₂ h ↦ by
          obtain ⟨h0₁, _⟩ := (Finset.mem_filter.mp hx₁).2
          obtain ⟨h0₂, _⟩ := (Finset.mem_filter.mp hx₂).2
          have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
        (fun i hi ↦ have hi_lt := i.2; ⟨⟨i.1 + 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; omega, by
            simpa using (Finset.mem_filter.mp hi).2⟩⟩, rfl⟩)
        (fun x hx ↦ by
          obtain ⟨h0, hg⟩ := (Finset.mem_filter.mp hx).2
          dsimp [dnTerm]; rw [dite_eq_left h0, ite_eq_left hg]
          congr 1; exact Fin.ext (by dsimp; omega))
    calc ∑ i ∈ adjSet,
          (pamDecisionProb k σ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ +
           pamDecisionProb k σ ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩)
        = (∑ x : Fin (2 ^ k), upTerm x) + (∑ x : Fin (2 ^ k), dnTerm x) := by
          rw [Finset.sum_add_distrib, hup_eq, hdn_eq]
      _ = ∑ x : Fin (2 ^ k), (upTerm x + dnTerm x) := (Finset.sum_add_distrib).symm
      _ ≤ _ := Finset.sum_le_sum fun x _ ↦ hrow_ge x
  have hadj_ub :
      (∑ x : Fin (2 ^ k), ∑ xHat ∈ Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦ g xHat j ≠ g x j),
        pamDecisionProb k σ x xHat) ≤
      (∑ i ∈ adjSet,
        (pamDecisionProb k σ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ +
         pamDecisionProb k σ ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩)) +
      (2 : ℝ) * (2 : ℝ) ^ k * ProbabilityTheory.gaussianQ (3 * u) := by
    let upCap (x : Fin (2 ^ k)) : ℝ :=
      if h1 : x.1 + 1 < 2 ^ k then
        if g ⟨x.1 + 1, h1⟩ j ≠ g x j then pamDecisionProb k σ x ⟨x.1 + 1, h1⟩ else 0
      else 0
    let dnCap (x : Fin (2 ^ k)) : ℝ :=
      if h0 : 0 < x.1 then
        if g ⟨x.1 - 1, by omega⟩ j ≠ g x j then pamDecisionProb k σ x ⟨x.1 - 1, by omega⟩ else 0
      else 0
    let S_far (x : Fin (2 ^ k)) := Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦
      xHat ≠ x ∧ xHat.1 ≠ x.1 + 1 ∧ xHat.1 + 1 ≠ x.1)
    have hrow_le (x : Fin (2 ^ k)) :
        (∑ xHat ∈ Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦ g xHat j ≠ g x j),
          pamDecisionProb k σ x xHat) ≤
        upCap x + dnCap x + 2 * ProbabilityTheory.gaussianQ (3 * u) := by
      let S := Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦ g xHat j ≠ g x j)
      let S_all : Finset (Fin (2 ^ k)) := S_far x ∪
        (if h1 : x.1 + 1 < 2 ^ k then
          if g ⟨x.1 + 1, h1⟩ j ≠ g x j then {⟨x.1 + 1, h1⟩} else ∅ else ∅) ∪
        (if h0 : 0 < x.1 then
          if g ⟨x.1 - 1, by omega⟩ j ≠ g x j then {⟨x.1 - 1, by omega⟩} else ∅ else ∅)
      have hsub : S ⊆ S_all := by
        intro xHat hxHat
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxHat
        have hxne : xHat ≠ x := fun h ↦ hxHat (by rw [h])
        by_cases h1 : xHat.1 = x.1 + 1
        · have hlt : x.1 + 1 < 2 ^ k := h1 ▸ xHat.2
          have hxHat_eq : xHat = ⟨x.1 + 1, hlt⟩ := Fin.ext h1
          have hgne : g ⟨x.1 + 1, hlt⟩ j ≠ g x j := hxHat_eq ▸ hxHat
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          simp [hlt, hgne, hxHat_eq]
        · by_cases h0 : xHat.1 + 1 = x.1
          · have hpos : 0 < x.1 := by omega
            have hxHat_eq : xHat = ⟨x.1 - 1, by omega⟩ := Fin.ext (Nat.eq_sub_of_add_eq h0)
            have hgne : g ⟨x.1 - 1, by omega⟩ j ≠ g x j := hxHat_eq ▸ hxHat
            refine Finset.mem_union_right _ ?_
            simp [hpos, hgne, hxHat_eq]
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxne, h1, h0⟩))
      have h1_le :
          (∑ xHat ∈ (if h1 : x.1 + 1 < 2 ^ k then
              if g ⟨x.1 + 1, h1⟩ j ≠ g x j then {⟨x.1 + 1, h1⟩} else ∅ else ∅),
            pamDecisionProb k σ x xHat) = upCap x := by
        dsimp [upCap]; split_ifs <;> simp
      have h0_le :
          (∑ xHat ∈ (if h0 : 0 < x.1 then
              if g ⟨x.1 - 1, by omega⟩ j ≠ g x j then {⟨x.1 - 1, by omega⟩} else ∅ else ∅),
            pamDecisionProb k σ x xHat) = dnCap x := by
        dsimp [dnCap]; split_ifs <;> simp
      calc ∑ xHat ∈ S, pamDecisionProb k σ x xHat
          ≤ ∑ xHat ∈ S_all, pamDecisionProb k σ x xHat :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun _ _ _ ↦ pamDecisionProb_nonneg hk hσ x _
        _ ≤ (∑ xHat ∈ S_far x, pamDecisionProb k σ x xHat) + upCap x + dnCap x := by
            have hd1 := sum_union_le_add
              (S_far x ∪ if h1 : x.1 + 1 < 2 ^ k then
                if g ⟨x.1 + 1, h1⟩ j ≠ g x j then {⟨x.1 + 1, h1⟩} else ∅ else ∅)
              (if h0 : 0 < x.1 then
                if g ⟨x.1 - 1, by omega⟩ j ≠ g x j then {⟨x.1 - 1, by omega⟩} else ∅ else ∅)
              (fun xHat ↦ pamDecisionProb_nonneg hk hσ x xHat)
            have hd2 := sum_union_le_add
              (S_far x)
              (if h1 : x.1 + 1 < 2 ^ k then
                if g ⟨x.1 + 1, h1⟩ j ≠ g x j then {⟨x.1 + 1, h1⟩} else ∅ else ∅)
              (fun xHat ↦ pamDecisionProb_nonneg hk hσ x xHat)
            rw [h0_le] at hd1
            rw [h1_le] at hd2
            linarith
        _ ≤ upCap x + dnCap x + 2 * ProbabilityTheory.gaussianQ (3 * u) := by
            linarith [sum_pamDecisionProb_far_le hk hσ x]
    have hup_eq : (∑ x : Fin (2 ^ k), upCap x) =
        ∑ i ∈ adjSet, pamDecisionProb k σ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by
      have hfilt : (∑ x : Fin (2 ^ k), upCap x) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) ↦
            ∃ h1 : x.1 + 1 < 2 ^ k, g ⟨x.1 + 1, h1⟩ j ≠ g x j), upCap x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases h1 : x.1 + 1 < 2 ^ k
        · by_cases hg : g ⟨x.1 + 1, h1⟩ j ≠ g x j
          · simp [upCap, h1, hg]
          · dsimp [upCap]; rw [dite_eq_left h1, ite_eq_right hg, ite_eq_right]
            rintro ⟨_, h⟩; exact hg h
        · dsimp [upCap]; rw [dite_eq_right h1, ite_eq_right]
          rintro ⟨h, _⟩; exact h1 h
      rw [hfilt]
      refine Finset.sum_bij (fun x hx ↦ ⟨x.1, by
          obtain ⟨h1, _⟩ := (Finset.mem_filter.mp hx).2; omega⟩)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          obtain ⟨h1, hg⟩ := (Finset.mem_filter.mp hx).2; exact hg.symm⟩)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (2 ^ k - 1) → ℕ) h))
        (fun i hi ↦ have hi_lt := i.2; ⟨⟨i.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; omega,
            (Finset.mem_filter.mp hi).2.symm⟩⟩, rfl⟩)
        (fun x hx ↦ by
          obtain ⟨h1, hg⟩ := (Finset.mem_filter.mp hx).2
          dsimp [upCap]; rw [dite_eq_left h1, ite_eq_left hg])
    have hdn_eq : (∑ x : Fin (2 ^ k), dnCap x) =
        ∑ i ∈ adjSet, pamDecisionProb k σ ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ := by
      have hfilt : (∑ x : Fin (2 ^ k), dnCap x) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) ↦
            ∃ h0 : 0 < x.1, g ⟨x.1 - 1, by omega⟩ j ≠ g x j), dnCap x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases h0 : 0 < x.1
        · by_cases hg : g ⟨x.1 - 1, by omega⟩ j ≠ g x j
          · simp [dnCap, h0, hg]
          · dsimp [dnCap]; rw [dite_eq_left h0, ite_eq_right hg, ite_eq_right]
            rintro ⟨_, h⟩; exact hg h
        · dsimp [dnCap]; rw [dite_eq_right h0, ite_eq_right]
          rintro ⟨h, _⟩; exact h0 h
      rw [hfilt]
      refine Finset.sum_bij (fun x hx ↦ ⟨x.1 - 1, by
          obtain ⟨h0, _⟩ := (Finset.mem_filter.mp hx).2; omega⟩)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          obtain ⟨h0, hg⟩ := (Finset.mem_filter.mp hx).2
          have hx_eq : (⟨(⟨x.1 - 1, by omega⟩ : Fin (2 ^ k - 1)).1 + 1, by omega⟩ : Fin (2 ^ k)) =
              x := Fin.ext (by dsimp; omega)
          rw [hx_eq]; exact hg⟩)
        (fun x₁ hx₁ x₂ hx₂ h ↦ by
          obtain ⟨h0₁, _⟩ := (Finset.mem_filter.mp hx₁).2
          obtain ⟨h0₂, _⟩ := (Finset.mem_filter.mp hx₂).2
          have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
        (fun i hi ↦ have hi_lt := i.2; ⟨⟨i.1 + 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; omega, by
            simpa using (Finset.mem_filter.mp hi).2⟩⟩, rfl⟩)
        (fun x hx ↦ by
          obtain ⟨h0, hg⟩ := (Finset.mem_filter.mp hx).2
          dsimp [dnCap]; rw [dite_eq_left h0, ite_eq_left hg]
          congr 1; exact Fin.ext (by dsimp; omega))
    calc ∑ x : Fin (2 ^ k),
          ∑ xHat ∈ Finset.univ.filter (fun xHat : Fin (2 ^ k) ↦ g xHat j ≠ g x j),
            pamDecisionProb k σ x xHat
        ≤ ∑ x : Fin (2 ^ k), (upCap x + dnCap x + 2 * ProbabilityTheory.gaussianQ (3 * u)) :=
          Finset.sum_le_sum fun x _ ↦ hrow_le x
      _ = (∑ x : Fin (2 ^ k), upCap x) + (∑ x : Fin (2 ^ k), dnCap x) +
            (2 : ℝ) ^ k * (2 * ProbabilityTheory.gaussianQ (3 * u)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ = (∑ i ∈ adjSet,
            (pamDecisionProb k σ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ +
             pamDecisionProb k σ ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩)) +
            (2 : ℝ) * (2 : ℝ) ^ k * ProbabilityTheory.gaussianQ (3 * u) := by
          rw [hup_eq, hdn_eq, Finset.sum_add_distrib]; ring
  have hterm_bounds : ∀ i : Fin (2 ^ k - 1),
      2 * (ProbabilityTheory.gaussianQ u - ProbabilityTheory.gaussianQ (3 * u)) ≤
        pamDecisionProb k σ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ +
          pamDecisionProb k σ ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ ∧
      pamDecisionProb k σ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ +
        pamDecisionProb k σ ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ ≤
      2 * ProbabilityTheory.gaussianQ u := fun i ↦ by
    have hs := pamDecisionProb_succ_bounds hk hσ (x := ⟨i.1, by omega⟩)
      (xHat := ⟨i.1 + 1, by omega⟩) rfl
    have hp := pamDecisionProb_pred_bounds hk hσ (x := ⟨i.1 + 1, by omega⟩)
      (xHat := ⟨i.1, by omega⟩) rfl
    exact ⟨by linarith, by linarith⟩
  have hsum_adj_lb :
      2 * (grayFlipCount k j : ℝ) *
        (ProbabilityTheory.gaussianQ u - ProbabilityTheory.gaussianQ (3 * u)) ≤
      ∑ i ∈ adjSet,
        (pamDecisionProb k σ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ +
         pamDecisionProb k σ ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩) := by
    calc 2 * (grayFlipCount k j : ℝ) *
          (ProbabilityTheory.gaussianQ u - ProbabilityTheory.gaussianQ (3 * u))
        = ∑ _i ∈ adjSet,
            2 * (ProbabilityTheory.gaussianQ u - ProbabilityTheory.gaussianQ (3 * u)) := by
          rw [Finset.sum_const, nsmul_eq_mul, show adjSet.card = grayFlipCount k j from rfl]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ (hterm_bounds i).1
  have hsum_adj_ub :
      (∑ i ∈ adjSet,
        (pamDecisionProb k σ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ +
         pamDecisionProb k σ ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩)) ≤
      2 * (grayFlipCount k j : ℝ) * ProbabilityTheory.gaussianQ u := by
    calc _ ≤ ∑ _i ∈ adjSet, 2 * ProbabilityTheory.gaussianQ u :=
          Finset.sum_le_sum fun i _ ↦ (hterm_bounds i).2
      _ = 2 * (grayFlipCount k j : ℝ) * ProbabilityTheory.gaussianQ u := by
          rw [Finset.sum_const, nsmul_eq_mul, show adjSet.card = grayFlipCount k j from rfl]; ring
  rw [hleft_cancel]
  exact ⟨hsum_adj_lb.trans hadj_lb, hadj_ub.trans (by linarith)⟩

/-- Whenever `1 ≤ k`, `¬ k ∣ (2 ^ k - 1)`, and `u = pamHalfDist k / σ` satisfies
`(2 * 2 ^ k - 1) * Q(3 * u) < Q(u)`, Gray-labeled $2^k$-PAM induces two distinct bit-level error
probabilities `ε j₀ < ε j₁`. -/
theorem exists_inducedBitErrorProb_lt_pam_gray {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ)
    (hndvd : ¬ k ∣ (2 ^ k - 1))
    (hQ : ((2 : ℝ) * (2 : ℝ) ^ k - 1) * ProbabilityTheory.gaussianQ (3 * (pamHalfDist k / σ)) <
      ProbabilityTheory.gaussianQ (pamHalfDist k / σ)) :
    ∃ j₀ j₁ : Fin k,
      inducedBitErrorProb (pamDecisionDMC hk σ hσ) (InformationTheory.grayCodeEquiv k) j₀ <
        inducedBitErrorProb (pamDecisionDMC hk σ hσ) (InformationTheory.grayCodeEquiv k) j₁ := by
  obtain ⟨j₀, j₁, hlt, hmax⟩ := exists_grayFlipCount_lt hk hndvd
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  obtain ⟨_, hj₀_ub⟩ := two_pow_mul_inducedBitErrorProb_gray_bounds hk hσ j₀
  obtain ⟨hj₁_lb, _⟩ := two_pow_mul_inducedBitErrorProb_gray_bounds hk hσ j₁
  have hc_lt : (grayFlipCount k j₀ : ℝ) + 1 ≤ (grayFlipCount k j₁ : ℝ) := by exact_mod_cast hlt
  have hc_max : (grayFlipCount k j₁ : ℝ) ≤ (2 : ℝ) ^ k - 1 := by
    calc (grayFlipCount k j₁ : ℝ)
        ≤ ((2 ^ k - 1 : ℕ) : ℝ) := by exact_mod_cast hmax
      _ = (2 : ℝ) ^ k - 1 := by
          rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hQ_pos : 0 ≤ ProbabilityTheory.gaussianQ (pamHalfDist k / σ) :=
    ProbabilityTheory.gaussianQ_nonneg _
  have hQ3_nn : 0 ≤ ProbabilityTheory.gaussianQ (3 * (pamHalfDist k / σ)) :=
    ProbabilityTheory.gaussianQ_nonneg _
  have hmul :
      (2 : ℝ) ^ k *
        inducedBitErrorProb (pamDecisionDMC hk σ hσ) (InformationTheory.grayCodeEquiv k) j₀ <
      (2 : ℝ) ^ k *
        inducedBitErrorProb (pamDecisionDMC hk σ hσ) (InformationTheory.grayCodeEquiv k) j₁ := by
    nlinarith
  exact ⟨j₀, j₁, lt_of_mul_lt_mul_left hmul h2k_pos.le⟩

end PAMGrayBitBounds

/-! ### 4. Elementary Gaussian Tail and Binary Entropy Bounds for AWGN Benchmarks -/

section ConcreteGaussianBounds

private lemma sqrt_exp_one_bounds :
    (1.6487 : ℝ) < Real.sqrt (Real.exp 1) ∧ Real.sqrt (Real.exp 1) < 1.6488 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num at *; linarith)
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num at *
    linarith

private lemma sqrt_two_pi_bounds :
    (2.5065 : ℝ) < Real.sqrt (2 * Real.pi) ∧ Real.sqrt (2 * Real.pi) < 2.5067 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num at *; linarith)
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num at *
    linarith

private lemma gaussianQ_one_bounds :
    (0.14949 : ℝ) < ProbabilityTheory.gaussianQ 1 ∧
      ProbabilityTheory.gaussianQ 1 < 0.16788 := by
  obtain ⟨he_lo, he_hi⟩ := sqrt_exp_one_bounds
  obtain ⟨hpi_lo, hpi_hi⟩ := sqrt_two_pi_bounds
  have hexp_neg : Real.exp (-(1 : ℝ) / 2) = (Real.sqrt (Real.exp 1))⁻¹ := by
    rw [← Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.exp_neg, ← Real.exp_mul]
    norm_num
  have hpdf_eq : ProbabilityTheory.gaussianPDFReal 0 1 1 =
      (Real.sqrt (2 * Real.pi) * Real.sqrt (Real.exp 1))⁻¹ := by
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, one_pow]
    rw [hexp_neg, ← mul_inv]
  have hpdf_lo : (2.5067 * 1.6488 : ℝ)⁻¹ < ProbabilityTheory.gaussianPDFReal 0 1 1 := by
    rw [hpdf_eq]
    exact inv_strictAnti₀ (by positivity) (by nlinarith)
  have hpdf_hi : ProbabilityTheory.gaussianPDFReal 0 1 1 < (2.5065 * 1.6487 : ℝ)⁻¹ := by
    rw [hpdf_eq]
    exact inv_strictAnti₀ (by positivity) (by nlinarith)
  have hsqrt5 : Real.sqrt ((1 : ℝ) ^ 2 + 4) < 2.237 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hmitr_den : (1.883 : ℝ) < Real.sqrt ((1 : ℝ) ^ 2 + 8 / Real.pi) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    have h8pi : (8 : ℝ) / 3.1416 < 8 / Real.pi :=
      div_lt_div_of_pos_left (by norm_num) Real.pi_pos hpi
    norm_num at *; linarith
  have hlb_birn : (0.14949 : ℝ) <
      2 * ProbabilityTheory.gaussianPDFReal 0 1 1 / (Real.sqrt ((1 : ℝ) ^ 2 + 4) + 1) := by
    have hden_pos : 0 < Real.sqrt ((1 : ℝ) ^ 2 + 4) + 1 := by positivity
    rw [lt_div_iff₀ hden_pos]
    nlinarith [hpdf_lo]
  have hub_mitr :
      2 * ProbabilityTheory.gaussianPDFReal 0 1 1 / (1 + Real.sqrt ((1 : ℝ) ^ 2 + 8 / Real.pi)) <
        0.16788 := by
    have hden_pos : 0 < 1 + Real.sqrt ((1 : ℝ) ^ 2 + 8 / Real.pi) := by positivity
    rw [div_lt_iff₀ hden_pos]
    nlinarith [hpdf_hi]
  exact ⟨hlb_birn.trans (ProbabilityTheory.two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ 1),
    (ProbabilityTheory.gaussianQ_lt_mitrinovic (by norm_num : (0 : ℝ) < 1)).trans hub_mitr⟩

private lemma gaussianQ_three_lt : ProbabilityTheory.gaussianQ 3 < 0.00139 := by
  obtain ⟨he_lo, _⟩ := sqrt_exp_one_bounds
  obtain ⟨hpi_lo, _⟩ := sqrt_two_pi_bounds
  have hexp_lo : (2.718281828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp9_eq : Real.exp (-(3 : ℝ) ^ 2 / 2) =
      ((Real.exp 1) ^ 4 * Real.sqrt (Real.exp 1))⁻¹ := by
    have hsqrt_e : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num
    rw [show -(3 : ℝ) ^ 2 / 2 = -(1 + 1 + 1 + 1 + 1 / 2 : ℝ) by norm_num, Real.exp_neg,
      Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, ← hsqrt_e]
    congr 1; ring
  have hpdf_eq : ProbabilityTheory.gaussianPDFReal 0 1 3 =
      (Real.sqrt (2 * Real.pi) * ((Real.exp 1) ^ 4 * Real.sqrt (Real.exp 1)))⁻¹ := by
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, hexp9_eq, mul_inv]
  have hpow4 : (2.718281828 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by
    gcongr
  have hprod_lt : (2.5065 : ℝ) * ((2.718281828 : ℝ) ^ 4 * 1.6487) <
      Real.sqrt (2 * Real.pi) * ((Real.exp 1) ^ 4 * Real.sqrt (Real.exp 1)) := by
    have ha : (0 : ℝ) < (2.718281828 : ℝ) ^ 4 * 1.6487 := by positivity
    have hb : (2.718281828 : ℝ) ^ 4 * 1.6487 < (Real.exp 1) ^ 4 * Real.sqrt (Real.exp 1) := by
      gcongr
    nlinarith
  have hpdf_hi : ProbabilityTheory.gaussianPDFReal 0 1 3 <
      (2.5065 * ((2.718281828 : ℝ) ^ 4 * 1.6487))⁻¹ := by
    rw [hpdf_eq]
    exact inv_strictAnti₀ (by positivity) hprod_lt
  have hmitr_den : (3.397 : ℝ) < Real.sqrt ((3 : ℝ) ^ 2 + 8 / Real.pi) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    have h8pi : (8 : ℝ) / 3.1416 < 8 / Real.pi :=
      div_lt_div_of_pos_left (by norm_num) Real.pi_pos hpi
    norm_num at *; linarith
  have hmitr_ub :
      2 * ProbabilityTheory.gaussianPDFReal 0 1 3 / (3 + Real.sqrt ((3 : ℝ) ^ 2 + 8 / Real.pi)) <
        0.00139 := by
    have hden_pos : 0 < 3 + Real.sqrt ((3 : ℝ) ^ 2 + 8 / Real.pi) := by positivity
    rw [div_lt_iff₀ hden_pos]
    have hnum : ProbabilityTheory.gaussianPDFReal 0 1 3 < 0.004437 := by
      refine hpdf_hi.trans ?_
      norm_num
    nlinarith
  exact (ProbabilityTheory.gaussianQ_lt_mitrinovic (by norm_num : (0 : ℝ) < 3)).trans hmitr_ub

private lemma logb_two_two_local : Real.logb 2 2 = 1 :=
  div_self (Real.log_pos (by norm_num)).ne'

private lemma binaryEntropy2_le_of_le_half {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ 1 / 2) : binaryEntropy2 p ≤ binaryEntropy2 q := by
  have hmono := Real.qaryEntropyBase_strictMonoOn (q := 2) (by decide)
  simp_rw [binaryEntropy2_eq_qaryEntropyBase]
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_rfl
  · exact (hmono ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hlt).le

private lemma binaryEntropy2_two_fifteenths_lt : binaryEntropy2 (2 / 15) < 89 / 150 := by
  have h3_pow : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ) := by norm_num
  have h5_pow : (5 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (7 : ℕ) := by norm_num
  have h13_pow : (2 : ℝ) ^ (37 : ℕ) < (13 : ℝ) ^ (10 : ℕ) := by norm_num
  have hl3 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h3_pow
  have hl5 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h5_pow
  have hl13 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h13_pow
  rw [Real.logb_pow, Real.logb_pow, logb_two_two_local, mul_one] at hl3 hl5 hl13
  have hlog3 : Real.logb 2 3 < 8 / 5 := by norm_num at hl3; linarith
  have hlog5 : Real.logb 2 5 < 7 / 3 := by norm_num at hl5; linarith
  have hlog13 : (37 : ℝ) / 10 < Real.logb 2 13 := by norm_num at hl13; linarith
  have hlog15 : Real.logb 2 15 = Real.logb 2 3 + Real.logb 2 5 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.logb_mul (by norm_num) (by norm_num)]
  have h1 : Real.logb 2 (2 / 15 : ℝ) = 1 - Real.logb 2 15 := by
    rw [Real.logb_div (by norm_num) (by norm_num), logb_two_two_local]
  have h2 : Real.logb 2 (1 - (2 / 15 : ℝ)) = Real.logb 2 13 - Real.logb 2 15 := by
    rw [show (1 : ℝ) - 2 / 15 = 13 / 15 by norm_num, Real.logb_div (by norm_num) (by norm_num)]
  rw [binaryEntropy2_eq_neg_mul_logb_sub, h1, h2, hlog15]
  linarith

private lemma binaryEntropy2_thirteen_one_twentyeight_lt :
    binaryEntropy2 (13 / 128) < 1 / 2 := by
  have h13_pow : (2 : ℝ) ^ (37 : ℕ) < (13 : ℝ) ^ (10 : ℕ) := by norm_num
  have h115_pow : (2 : ℝ) ^ (41 : ℕ) < (115 : ℝ) ^ (6 : ℕ) := by norm_num
  have hl13 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h13_pow
  have hl115 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h115_pow
  rw [Real.logb_pow, Real.logb_pow, logb_two_two_local, mul_one] at hl13 hl115
  have hlog13 : (37 : ℝ) / 10 < Real.logb 2 13 := by norm_num at hl13; linarith
  have hlog115 : (41 : ℝ) / 6 < Real.logb 2 115 := by norm_num at hl115; linarith
  have hlog128 : Real.logb 2 128 = 7 := by
    rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, Real.logb_pow, logb_two_two_local, mul_one]
    norm_num
  have h1 : Real.logb 2 (13 / 128 : ℝ) = Real.logb 2 13 - 7 := by
    rw [Real.logb_div (by norm_num) (by norm_num), hlog128]
  have h2 : Real.logb 2 (1 - (13 / 128 : ℝ)) = Real.logb 2 115 - 7 := by
    rw [show (1 : ℝ) - 13 / 128 = 115 / 128 by norm_num, Real.logb_div (by norm_num) (by norm_num),
      hlog128]
  rw [binaryEntropy2_eq_neg_mul_logb_sub, h1, h2]
  linarith

private lemma binaryEntropy2_one_tenth_lt_local : binaryEntropy2 (1 / 10) < 29 / 60 := by
  have h3_pow : (2 : ℝ) ^ (19 : ℕ) < (3 : ℝ) ^ (12 : ℕ) := by norm_num
  have h5_pow : (5 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (7 : ℕ) := by norm_num
  have hl3 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h3_pow
  have hl5 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h5_pow
  rw [Real.logb_pow, Real.logb_pow, logb_two_two_local, mul_one] at hl3 hl5
  have hlog3 : (19 : ℝ) / 12 < Real.logb 2 3 := by norm_num at hl3; linarith
  have hlog5 : Real.logb 2 5 < 7 / 3 := by norm_num at hl5; linarith
  have hlog10 : Real.logb 2 10 = 1 + Real.logb 2 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.logb_mul (by norm_num) (by norm_num),
      logb_two_two_local]
  have hlog9 : Real.logb 2 9 = 2 * Real.logb 2 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]; norm_num
  have h1 : Real.logb 2 (1 / 10 : ℝ) = -(1 + Real.logb 2 5) := by
    rw [one_div, Real.logb_inv, hlog10]
  have h2 : Real.logb 2 (1 - (1 / 10 : ℝ)) = 2 * Real.logb 2 3 - (1 + Real.logb 2 5) := by
    rw [show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num, Real.logb_div (by norm_num) (by norm_num),
      hlog9, hlog10]
  rw [binaryEntropy2_eq_neg_mul_logb_sub, h1, h2]
  linarith

end ConcreteGaussianBounds

/-! ### 5. Coupled AWGN Bit-Wise vs. Symbol-Wise HDD Ordering for $16$-, $64$-, and $256$-QAM -/

section QAMBenchmarks

private lemma symbolErrorProb_qam_at_pamHalfDist {k : ℕ} (hk : 1 ≤ k) :
    let σ := pamHalfDist k
    let hσ := pamHalfDist_pos hk
    let W := hardDecisionDMC (squareQAMEmbedding k) σ hσ
    let δPAM := symbolErrorProb (pamDecisionDMC hk σ hσ)
    2 * (1 - ((2 : ℝ) ^ k)⁻¹) * (0.14949 : ℝ) < δPAM ∧
      δPAM < 2 * (1 - ((2 : ℝ) ^ k)⁻¹) * (0.16788 : ℝ) ∧
      symbolErrorProb W = 2 * δPAM - δPAM ^ 2 := by
  intro σ hσ W δPAM
  have hsym_pam : δPAM = 2 * (1 - ((2 : ℝ) ^ k)⁻¹) * ProbabilityTheory.gaussianQ 1 := by
    dsimp [δPAM]
    rw [symbolErrorProb_pamDecisionDMC hk hσ, div_self hσ.ne']
  have hsym_qam := symbolErrorProb_hardDecisionDMC_squareQAM hk hσ
  obtain ⟨hq1_lo, hq1_hi⟩ := gaussianQ_one_bounds
  have h2k_ge : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have hpos_coeff : 0 < 2 * (1 - ((2 : ℝ) ^ k)⁻¹) := by
    have hinv : ((2 : ℝ) ^ k)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
    linarith
  refine ⟨?_, ?_, hsym_qam⟩
  · rw [hsym_pam]; nlinarith
  · rw [hsym_pam]; nlinarith

private lemma gmiHDDBW_lt_gmiHdChaDBW_squareQAM_at_pamHalfDist {k : ℕ} (hk : 1 ≤ k)
    (hk_le : k ≤ 4) (hndvd : ¬ k ∣ (2 ^ k - 1)) :
    let σ := pamHalfDist k
    let hσ := pamHalfDist_pos hk
    let W := hardDecisionDMC (squareQAMEmbedding k) σ hσ
    let ε := inducedBitErrorProb W (squareQAMGrayLabel k)
    gmiHDDBW (2 * k) ε < gmiHdChaDBW (2 * k) ε := by
  intro σ hσ W ε
  have hQ_bnd :
      ((2 : ℝ) * (2 : ℝ) ^ k - 1) * ProbabilityTheory.gaussianQ (3 * (pamHalfDist k / σ)) <
        ProbabilityTheory.gaussianQ (pamHalfDist k / σ) := by
    rw [div_self hσ.ne', mul_one]
    obtain ⟨hq1_lo, _⟩ := gaussianQ_one_bounds
    have hq3_lt := gaussianQ_three_lt
    have hq3_nn : 0 ≤ ProbabilityTheory.gaussianQ 3 := ProbabilityTheory.gaussianQ_nonneg _
    have h2k_le : (2 : ℝ) ^ k ≤ 16 := by
      calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (4 : ℕ) :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk_le
        _ = 16 := by norm_num
    have hcoeff_le : (2 : ℝ) * (2 : ℝ) ^ k - 1 ≤ 31 := by linarith
    have hmul : ((2 : ℝ) * (2 : ℝ) ^ k - 1) * ProbabilityTheory.gaussianQ 3 ≤ 31 * 0.00139 := by
      nlinarith
    linarith
  obtain ⟨j₀, j₁, hlt⟩ := exists_inducedBitErrorProb_lt_pam_gray (k := k) hk hσ hndvd hQ_bnd
  have hqam_lt : ε ⟨j₀.1, by omega⟩ < ε ⟨j₁.1, by omega⟩ := by
    dsimp [ε, W]
    rw [inducedBitErrorProb_squareQAM_fst (k := k) hk hσ j₀,
      inducedBitErrorProb_squareQAM_fst (k := k) hk hσ j₁]
    exact hlt
  have hε_mem : ∀ i : Fin (2 * k), ε i ∈ Set.Icc (0 : ℝ) 1 :=
    fun i ↦ ⟨inducedBitErrorProb_nonneg _ _ _, inducedBitErrorProb_le_one _ _ _⟩
  exact gmiHDDBW_lt_gmiHdChaDBW_of_ne hε_mem hqam_lt.ne

/-- **Analytical Section V-A rate ordering for normalized unit-energy $16$-QAM over AWGN**:
there exists an AWGN noise standard deviation `σ > 0` (concretely `σ = pamHalfDist 2`) such that
for the Voronoi hard-decision DMC `W = hardDecisionDMC qam16Constellation σ hσ` and Gray labeling
`squareQAMGrayLabel 2`,
$$0 < I_{\mathsf{HDD-SW}}^{\mathsf{gmi}}(W) < I_{\mathsf{HDD-BW}}^{\mathsf{gmi}}(W) <
  I_{\mathsf{HdChaD-BW}}^{\mathsf{gmi}}(W).$$ -/
theorem qam16_hdd_bw_gt_sw :
    ∃ (σ : ℝ) (hσ : 0 < σ),
      let W := hardDecisionDMC qam16Constellation σ hσ
      let δ := symbolErrorProb W
      let ε := inducedBitErrorProb W (squareQAMGrayLabel 2)
      0 < gmiHDDSWClosedForm 16 δ ∧
        gmiHDDSWClosedForm 16 δ < gmiHDDBW 4 ε ∧
        gmiHDDBW 4 ε < gmiHdChaDBW 4 ε := by
  let σ : ℝ := pamHalfDist 2
  have hσ : 0 < σ := pamHalfDist_pos (by decide)
  refine ⟨σ, hσ, ?_⟩
  dsimp only
  set W := hardDecisionDMC qam16Constellation σ hσ
  set δ := symbolErrorProb W
  set ε := inducedBitErrorProb W (squareQAMGrayLabel 2)
  have hδ_qam : δ = symbolErrorProb (hardDecisionDMC (squareQAMEmbedding 2) σ hσ) := rfl
  obtain ⟨hpam_lo, hpam_hi, hsym_qam⟩ := symbolErrorProb_qam_at_pamHalfDist (k := 2) (by decide)
  norm_num at hpam_lo hpam_hi
  have hδ_gt : (3 / 8 : ℝ) < δ := by
    rw [hδ_qam, hsym_qam]
    nlinarith [sq_nonneg (symbolErrorProb (pamDecisionDMC (by decide : 1 ≤ 2) σ hσ) - 1 / 4)]
  have hδ_lt_max : δ < (15 / 16 : ℝ) := by
    rw [hδ_qam, hsym_qam]
    nlinarith [sq_nonneg (symbolErrorProb (pamDecisionDMC (by decide : 1 ≤ 2) σ hσ))]
  have hM16 : 2 ≤ 16 := by decide
  have hanti := gmiHDDSWClosedForm_strictAntiOn hM16
  norm_num at hanti
  have hsw_pos : 0 < gmiHDDSWClosedForm 16 δ := by
    have hmax := gmiHDDSWClosedForm_max_error hM16
    norm_num at hmax
    linarith [hanti ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hδ_lt_max]
  have hsw_le : gmiHDDSWClosedForm 16 δ ≤ gmiHDDSWClosedForm 16 (3 / 8) :=
    (hanti ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hδ_gt).le
  have hsw_ub : gmiHDDSWClosedForm 16 (3 / 8) < 19 / 12 := by
    have h5_pow : (5 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (7 : ℕ) := by norm_num
    have hl5 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h5_pow
    rw [Real.logb_pow, Real.logb_pow, logb_two_two_local, mul_one] at hl5
    have hlog5 : Real.logb 2 5 < 7 / 3 := by norm_num at hl5; linarith
    have hlog16 : Real.logb 2 ((16 : ℕ) : ℝ) = 4 := by
      rw [Nat.cast_ofNat, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
        logb_two_two_local, mul_one]
      norm_num
    have hlog15 : Real.logb 2 15 = Real.logb 2 3 + Real.logb 2 5 := by
      rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.logb_mul (by norm_num) (by norm_num)]
    have hlog8 : Real.logb 2 8 = 3 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow, logb_two_two_local, mul_one]
      norm_num
    have h1 : Real.logb 2 (3 / 8 : ℝ) = Real.logb 2 3 - 3 := by
      rw [Real.logb_div (by norm_num) (by norm_num), hlog8]
    have h2 : Real.logb 2 (1 - (3 / 8 : ℝ)) = Real.logb 2 5 - 3 := by
      rw [show (1 : ℝ) - 3 / 8 = 5 / 8 by norm_num, Real.logb_div (by norm_num) (by norm_num),
        hlog8]
    rw [gmiHDDSWClosedForm_def, binaryEntropy2_eq_neg_mul_logb_sub, hlog16]
    norm_num [h1, h2, hlog15]
    linarith
  have havg_eq : avgBitErrorProb 4 ε =
      avgBitErrorProb 2
        (inducedBitErrorProb (pamDecisionDMC (by decide : 1 ≤ 2) σ hσ)
          (InformationTheory.grayCodeEquiv 2)) :=
    avgBitErrorProb_squareQAM_eq_pam (k := 2) (by decide) hσ
  have havg_le_two_fifteenths : avgBitErrorProb 4 ε ≤ 2 / 15 := by
    rw [havg_eq]
    have hub := avgBitErrorProb_pam_gray_le (k := 2) (by decide) hσ
    rw [div_self hσ.ne', mul_one] at hub
    obtain ⟨_, hq1_hi⟩ := gaussianQ_one_bounds
    have hq3_lt := gaussianQ_three_lt
    norm_num at hub
    linarith
  have hε_mem : ∀ i : Fin 4, ε i ∈ Set.Icc (0 : ℝ) 1 :=
    fun i ↦ ⟨inducedBitErrorProb_nonneg _ _ _, inducedBitErrorProb_le_one _ _ _⟩
  have havg_nn : 0 ≤ avgBitErrorProb 4 ε := avgBitErrorProb_nonneg fun i ↦ (hε_mem i).1
  have hent_lt : binaryEntropy2 (avgBitErrorProb 4 ε) < 89 / 150 :=
    (binaryEntropy2_le_of_le_half havg_nn havg_le_two_fifteenths (by norm_num)).trans_lt
      binaryEntropy2_two_fifteenths_lt
  have hbw_gt : (19 : ℝ) / 12 < gmiHDDBW 4 ε := by
    rw [gmiHDDBW_def]
    norm_num
    linarith
  have hstrict_bw : gmiHDDBW 4 ε < gmiHdChaDBW 4 ε :=
    gmiHDDBW_lt_gmiHdChaDBW_squareQAM_at_pamHalfDist (k := 2) (by decide) (by decide) (by decide)
  exact ⟨hsw_pos, by linarith, hstrict_bw⟩

/-- **Analytical Section V-A rate ordering for normalized unit-energy $64$-QAM over AWGN**:
there exists an AWGN noise standard deviation `σ > 0` (concretely `σ = pamHalfDist 3`, where
`awgnSNR σ = 21`) such that for `W = hardDecisionDMC qam64Constellation σ hσ` and Gray labeling
`squareQAMGrayLabel 3`,
$$0 < I_{\mathsf{HDD-SW}}^{\mathsf{gmi}}(W) < 3 < I_{\mathsf{HDD-BW}}^{\mathsf{gmi}}(W) <
  I_{\mathsf{HdChaD-BW}}^{\mathsf{gmi}}(W).$$ -/
theorem qam64_hdd_bw_gt_sw :
    ∃ (σ : ℝ) (hσ : 0 < σ),
      let W := hardDecisionDMC qam64Constellation σ hσ
      let δ := symbolErrorProb W
      let ε := inducedBitErrorProb W (squareQAMGrayLabel 3)
      awgnSNR σ = 21 ∧
        0 < gmiHDDSWClosedForm 64 δ ∧
        gmiHDDSWClosedForm 64 δ < 3 ∧
        3 < gmiHDDBW 6 ε ∧
        gmiHDDBW 6 ε < gmiHdChaDBW 6 ε := by
  let σ : ℝ := pamHalfDist 3
  have hσ : 0 < σ := pamHalfDist_pos (by decide)
  refine ⟨σ, hσ, ?_⟩
  dsimp only
  have hsnr : awgnSNR σ = 21 := by
    rw [awgnSNR_def]
    dsimp [σ]
    rw [pamHalfDist_def, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  set W := hardDecisionDMC qam64Constellation σ hσ
  set δ := symbolErrorProb W
  set ε := inducedBitErrorProb W (squareQAMGrayLabel 3)
  have hδ_qam : δ = symbolErrorProb (hardDecisionDMC (squareQAMEmbedding 3) σ hσ) := rfl
  obtain ⟨hpam_lo, hpam_hi, hsym_qam⟩ := symbolErrorProb_qam_at_pamHalfDist (k := 3) (by decide)
  norm_num at hpam_lo hpam_hi
  have hδ_gt : (7 / 16 : ℝ) < δ := by
    rw [hδ_qam, hsym_qam]
    nlinarith [sq_nonneg (symbolErrorProb (pamDecisionDMC (by decide : 1 ≤ 3) σ hσ) - 1 / 4)]
  have hM64 : 2 ≤ 64 := by decide
  have hanti := gmiHDDSWClosedForm_strictAntiOn hM64
  norm_num at hanti
  have hδ_lt_max : δ < (63 / 64 : ℝ) := by
    rw [hδ_qam, hsym_qam]
    nlinarith [sq_nonneg (symbolErrorProb (pamDecisionDMC (by decide : 1 ≤ 3) σ hσ))]
  have hsw_pos : 0 < gmiHDDSWClosedForm 64 δ := by
    have hmax := gmiHDDSWClosedForm_max_error hM64
    norm_num at hmax
    linarith [hanti ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hδ_lt_max]
  have hsw_le : gmiHDDSWClosedForm 64 δ ≤ gmiHDDSWClosedForm 64 (7 / 16) :=
    (hanti ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hδ_gt).le
  have hsw_ub : gmiHDDSWClosedForm 64 (7 / 16) < 3 := by
    have h9_pow : (9 : ℝ) < (2 : ℝ) ^ (4 : ℕ) := by norm_num
    have hl9 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h9_pow
    rw [Real.logb_pow, logb_two_two_local, mul_one] at hl9
    have hlog9 : Real.logb 2 9 < 4 := by norm_num at hl9; linarith
    have hlog64 : Real.logb 2 ((64 : ℕ) : ℝ) = 6 := by
      rw [Nat.cast_ofNat, show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.logb_pow,
        logb_two_two_local, mul_one]
      norm_num
    have hlog63 : Real.logb 2 63 = Real.logb 2 7 + Real.logb 2 9 := by
      rw [show (63 : ℝ) = 7 * 9 by norm_num, Real.logb_mul (by norm_num) (by norm_num)]
    have hlog16 : Real.logb 2 16 = 4 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow, logb_two_two_local, mul_one]
      norm_num
    have h1 : Real.logb 2 (7 / 16 : ℝ) = Real.logb 2 7 - 4 := by
      rw [Real.logb_div (by norm_num) (by norm_num), hlog16]
    have h2 : Real.logb 2 (1 - (7 / 16 : ℝ)) = Real.logb 2 9 - 4 := by
      rw [show (1 : ℝ) - 7 / 16 = 9 / 16 by norm_num, Real.logb_div (by norm_num) (by norm_num),
        hlog16]
    rw [gmiHDDSWClosedForm_def, binaryEntropy2_eq_neg_mul_logb_sub, hlog64]
    norm_num [h1, h2, hlog63]
    linarith
  have havg_eq : avgBitErrorProb 6 ε =
      avgBitErrorProb 3
        (inducedBitErrorProb (pamDecisionDMC (by decide : 1 ≤ 3) σ hσ)
          (InformationTheory.grayCodeEquiv 3)) :=
    avgBitErrorProb_squareQAM_eq_pam (k := 3) (by decide) hσ
  have havg_le : avgBitErrorProb 6 ε ≤ 13 / 128 := by
    rw [havg_eq]
    have hub := avgBitErrorProb_pam_gray_le (k := 3) (by decide) hσ
    rw [div_self hσ.ne', mul_one] at hub
    obtain ⟨_, hq1_hi⟩ := gaussianQ_one_bounds
    have hq3_lt := gaussianQ_three_lt
    norm_num at hub
    linarith
  have hε_mem : ∀ i : Fin 6, ε i ∈ Set.Icc (0 : ℝ) 1 :=
    fun i ↦ ⟨inducedBitErrorProb_nonneg _ _ _, inducedBitErrorProb_le_one _ _ _⟩
  have havg_nn : 0 ≤ avgBitErrorProb 6 ε := avgBitErrorProb_nonneg fun i ↦ (hε_mem i).1
  have hent_lt : binaryEntropy2 (avgBitErrorProb 6 ε) < 1 / 2 :=
    (binaryEntropy2_le_of_le_half havg_nn havg_le (by norm_num)).trans_lt
      binaryEntropy2_thirteen_one_twentyeight_lt
  have hbw_gt : (3 : ℝ) < gmiHDDBW 6 ε := by
    rw [gmiHDDBW_def]
    norm_num
    linarith
  have hstrict_bw : gmiHDDBW 6 ε < gmiHdChaDBW 6 ε :=
    gmiHDDBW_lt_gmiHdChaDBW_squareQAM_at_pamHalfDist (k := 3) (by decide) (by decide) (by decide)
  exact ⟨hsnr, hsw_pos, by linarith, hbw_gt, hstrict_bw⟩

/-- **Analytical Section V-A rate ordering for normalized unit-energy $256$-QAM over AWGN**:
there exists an AWGN noise standard deviation `σ > 0` (concretely `σ = pamHalfDist 4`) such that
for `W = hardDecisionDMC qam256Constellation σ hσ` and Gray labeling `squareQAMGrayLabel 4`,
$$0 < I_{\mathsf{HDD-SW}}^{\mathsf{gmi}}(W) < I_{\mathsf{HDD-BW}}^{\mathsf{gmi}}(W) <
  I_{\mathsf{HdChaD-BW}}^{\mathsf{gmi}}(W).$$ -/
theorem qam256_hdd_bw_gt_sw :
    ∃ (σ : ℝ) (hσ : 0 < σ),
      let W := hardDecisionDMC qam256Constellation σ hσ
      let δ := symbolErrorProb W
      let ε := inducedBitErrorProb W (squareQAMGrayLabel 4)
      0 < gmiHDDSWClosedForm 256 δ ∧
        gmiHDDSWClosedForm 256 δ < gmiHDDBW 8 ε ∧
        gmiHDDBW 8 ε < gmiHdChaDBW 8 ε := by
  let σ : ℝ := pamHalfDist 4
  have hσ : 0 < σ := pamHalfDist_pos (by decide)
  refine ⟨σ, hσ, ?_⟩
  dsimp only
  set W := hardDecisionDMC qam256Constellation σ hσ
  set δ := symbolErrorProb W
  set ε := inducedBitErrorProb W (squareQAMGrayLabel 4)
  have hδ_qam : δ = symbolErrorProb (hardDecisionDMC (squareQAMEmbedding 4) σ hσ) := rfl
  obtain ⟨hpam_lo, hpam_hi, hsym_qam⟩ := symbolErrorProb_qam_at_pamHalfDist (k := 4) (by decide)
  norm_num at hpam_lo hpam_hi
  have hδ_gt : (15 / 32 : ℝ) < δ := by
    rw [hδ_qam, hsym_qam]
    nlinarith [sq_nonneg (symbolErrorProb (pamDecisionDMC (by decide : 1 ≤ 4) σ hσ) - 1 / 4)]
  have hδ_lt_max : δ < (255 / 256 : ℝ) := by
    rw [hδ_qam, hsym_qam]
    nlinarith [sq_nonneg (symbolErrorProb (pamDecisionDMC (by decide : 1 ≤ 4) σ hσ))]
  have hM256 : 2 ≤ 256 := by decide
  have hanti := gmiHDDSWClosedForm_strictAntiOn hM256
  norm_num at hanti
  have hsw_pos : 0 < gmiHDDSWClosedForm 256 δ := by
    have hmax := gmiHDDSWClosedForm_max_error hM256
    norm_num at hmax
    linarith [hanti ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hδ_lt_max]
  have hsw_le : gmiHDDSWClosedForm 256 δ ≤ gmiHDDSWClosedForm 256 (15 / 32) :=
    (hanti ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hδ_gt).le
  have hsw_ub : gmiHDDSWClosedForm 256 (15 / 32) < 53 / 16 := by
    have h17_pow : (17 : ℝ) < (2 : ℝ) ^ (5 : ℕ) := by norm_num
    have hl17 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h17_pow
    rw [Real.logb_pow, logb_two_two_local, mul_one] at hl17
    have hlog17 : Real.logb 2 17 < 5 := by norm_num at hl17; linarith
    have hlog256 : Real.logb 2 ((256 : ℕ) : ℝ) = 8 := by
      rw [Nat.cast_ofNat, show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.logb_pow,
        logb_two_two_local, mul_one]
      norm_num
    have hlog255 : Real.logb 2 255 = Real.logb 2 15 + Real.logb 2 17 := by
      rw [show (255 : ℝ) = 15 * 17 by norm_num, Real.logb_mul (by norm_num) (by norm_num)]
    have hlog32 : Real.logb 2 32 = 5 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.logb_pow, logb_two_two_local, mul_one]
      norm_num
    have h1 : Real.logb 2 (15 / 32 : ℝ) = Real.logb 2 15 - 5 := by
      rw [Real.logb_div (by norm_num) (by norm_num), hlog32]
    have h2 : Real.logb 2 (1 - (15 / 32 : ℝ)) = Real.logb 2 17 - 5 := by
      rw [show (1 : ℝ) - 15 / 32 = 17 / 32 by norm_num, Real.logb_div (by norm_num) (by norm_num),
        hlog32]
    rw [gmiHDDSWClosedForm_def, binaryEntropy2_eq_neg_mul_logb_sub, hlog256]
    norm_num [h1, h2, hlog255]
    linarith
  have havg_eq : avgBitErrorProb 8 ε =
      avgBitErrorProb 4
        (inducedBitErrorProb (pamDecisionDMC (by decide : 1 ≤ 4) σ hσ)
          (InformationTheory.grayCodeEquiv 4)) :=
    avgBitErrorProb_squareQAM_eq_pam (k := 4) (by decide) hσ
  have havg_le : avgBitErrorProb 8 ε ≤ 1 / 10 := by
    rw [havg_eq]
    have hub := avgBitErrorProb_pam_gray_le (k := 4) (by decide) hσ
    rw [div_self hσ.ne', mul_one] at hub
    obtain ⟨_, hq1_hi⟩ := gaussianQ_one_bounds
    have hq3_lt := gaussianQ_three_lt
    norm_num at hub
    linarith
  have hε_mem : ∀ i : Fin 8, ε i ∈ Set.Icc (0 : ℝ) 1 :=
    fun i ↦ ⟨inducedBitErrorProb_nonneg _ _ _, inducedBitErrorProb_le_one _ _ _⟩
  have havg_nn : 0 ≤ avgBitErrorProb 8 ε := avgBitErrorProb_nonneg fun i ↦ (hε_mem i).1
  have hent_lt : binaryEntropy2 (avgBitErrorProb 8 ε) < 29 / 60 :=
    (binaryEntropy2_le_of_le_half havg_nn havg_le (by norm_num)).trans_lt
      binaryEntropy2_one_tenth_lt_local
  have hbw_gt : (53 : ℝ) / 16 < gmiHDDBW 8 ε := by
    rw [gmiHDDBW_def]
    norm_num
    linarith
  have hstrict_bw : gmiHDDBW 8 ε < gmiHdChaDBW 8 ε :=
    gmiHDDBW_lt_gmiHdChaDBW_squareQAM_at_pamHalfDist (k := 4) (by decide) (by decide) (by decide)
  exact ⟨hsw_pos, by linarith, hstrict_bw⟩

end QAMBenchmarks

end Papers.arxiv_1705_07011
