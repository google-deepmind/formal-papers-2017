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

public import PaperLib.InformationTheory.Coding.MDSWeightDistribution
public import Papers.arxiv_1705_07011.BoundedDistanceDecoding

import Mathlib.Data.Nat.Choose.Sum

/-!
# MDS Weight Distribution and Density Evolution for Nonbinary GLDPC and SC-GLDPC Codes

This module formalizes the MDS / Reed–Solomon codeword weight distribution and the density
evolution (DE) recursions for nonbinary generalized low-density parity-check (GLDPC) and
spatially-coupled GLDPC (SC-GLDPC) codes (including nonbinary staircase codes) from Appendix A
of `arXiv:1705.07011v7`:

1. **MDS Weight Distribution (`mdsWeightDistribution`)**: closed-form weight distribution of
   `[q - 1, q - 1 - 2 * t, 2 * t + 1]_q` MDS codes, vanishing in `1 ≤ α ≤ 2 * t`, algebraic
   equivalence with `InformationTheory.mdsWeightCount`, and exact equality with the cardinality of
   `TauCeti.weightShell` intersected with any MDS code via
   `TauCeti.LinearCode.int_weightDistribution_eq_of_isMDS`.
2. **GLDPC, SC-GLDPC, and Sliding-Window Density Evolution (`gldpcDEMap`, `scGldpcStep`,
   `scGldpcWindowCNProb`, `scGldpcWindowIter`, `scGldpcPostFECProb`)**: single-iteration DE
   recursion (Equation (5)), unexpanded-to-simplified equivalence, coupled spatial-position updates
   (Equations (8)–(9), including the `w = 2` staircase specialization), sliding-window freezing
   (unnumbered freezing displays and Equation (10)), post-FEC spatial-average symbol error
   probability, and `[0, 1]` probability-interval invariance.

## Main declarations

* `Papers.arxiv_1705_07011.mdsWeightDistribution`,
  `Papers.arxiv_1705_07011.mdsWeightDistribution_eq_zero_of_le_two_mul`,
  `Papers.arxiv_1705_07011.mdsWeightCount_eq_mdsWeightDistribution`,
  `Papers.arxiv_1705_07011.card_weightShell_inter_mds_eq_mdsWeightDistribution`.
* `Papers.arxiv_1705_07011.gldpcDEUnexpanded`, `Papers.arxiv_1705_07011.gldpcDEMap`,
  `Papers.arxiv_1705_07011.gldpcDEUnexpanded_eq_gldpcDEMap`,
  `Papers.arxiv_1705_07011.gldpcDEMap_mem_Icc`, `Papers.arxiv_1705_07011.scGldpcCNProb`,
  `Papers.arxiv_1705_07011.scGldpcCNProb_mem_Icc`,
  `Papers.arxiv_1705_07011.scGldpcVNStep`, `Papers.arxiv_1705_07011.scGldpcStep`,
  `Papers.arxiv_1705_07011.scGldpcVNStep_scGldpcCNProb_eq_scGldpcStep`,
  `Papers.arxiv_1705_07011.scGldpcStep_mem_Icc`, `Papers.arxiv_1705_07011.scGldpcStep_two`,
  `Papers.arxiv_1705_07011.windowFreeze`, `Papers.arxiv_1705_07011.scGldpcWindowCNProb`,
  `Papers.arxiv_1705_07011.scGldpcWindowStep`,
  `Papers.arxiv_1705_07011.scGldpcWindowIter`,
  `Papers.arxiv_1705_07011.scGldpcWindowStep_mem_Icc`,
  `Papers.arxiv_1705_07011.scGldpcWindowIter_mem_Icc`,
  `Papers.arxiv_1705_07011.scGldpcPostFECProb`,
  `Papers.arxiv_1705_07011.scGldpcPostFECProb_mem_Icc`.

## Source correspondence

Corresponds to Appendix A of `CMH_finalversion_v02_arxive.tex` (`arXiv:1705.07011v7`, compiled
under `\mathtoolsset{showonlyrefs}`):
* Equation (5) and unnumbered simplified display (lines 557–569): `gldpcDEUnexpanded`,
  `gldpcDEMap`, `gldpcDEUnexpanded_eq_gldpcDEMap`.
* Unnumbered Reed–Solomon / MDS weight distribution display, repaired (lines 629–641):
  `mdsWeightDistribution`, `mdsWeightDistribution_eq_zero_of_le_two_mul`,
  `mdsWeightCount_eq_mdsWeightDistribution`,
  `card_weightShell_inter_mds_eq_mdsWeightDistribution`.
* Equations (8)–(9) and unnumbered combined recursion (lines 645–654): `scGldpcCNProb`,
  `scGldpcVNStep`, `scGldpcStep`, `scGldpcVNStep_scGldpcCNProb_eq_scGldpcStep`,
  `scGldpcStep_two`.
* Unnumbered sliding-window freezing displays, Equation (10), and post-FEC average
  (lines 657–690): `windowFreeze`, `scGldpcWindowCNProb`, `scGldpcWindowStep`,
  `scGldpcWindowIter`, `scGldpcPostFECProb`.

## Formalization notes

In the unnumbered MDS weight distribution display of Appendix A in `arXiv:1705.07011v7`
(`CMH_finalversion_v02_arxive.tex`, lines 629–641), the index `i` appears in place of `\alpha` in
`(q - 1)^i`, `(-1)^(i + j)`, and `\binom{i}{j}`. `mdsWeightDistribution` uses `\alpha` throughout;
see `Papers/arxiv_1705_07011/Errata.lean` and `README.md` for the concrete counterexample to the
literal display.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset

namespace Papers.arxiv_1705_07011

/-! ### 4. MDS and Reed–Solomon Weight Distribution -/

section MDSWeightDistribution

/-- Closed-form weight distribution `A_α` of a `[q - 1, q - 1 - 2 * t, 2 * t + 1]_q` MDS code over
`GF(q)` for `1 ≤ α ≤ q - 1`. -/
def mdsWeightDistribution (q t alpha : ℕ) : ℝ :=
  ((q - 1).choose alpha : ℝ) * (q : ℝ) ^ (-(2 * (t : ℤ))) *
    (((q - 1 : ℝ) ^ alpha) +
      ∑ j ∈ Finset.range (2 * t + 1),
        ((-1 : ℝ) ^ (alpha + j)) * (alpha.choose j : ℝ) *
          ((q : ℝ) ^ (2 * t) - (q : ℝ) ^ j))

/-- Definitional unfolding of `mdsWeightDistribution`. -/
theorem mdsWeightDistribution_def (q t alpha : ℕ) :
    mdsWeightDistribution q t alpha =
      ((q - 1).choose alpha : ℝ) * (q : ℝ) ^ (-(2 * (t : ℤ))) *
        (((q - 1 : ℝ) ^ alpha) +
          ∑ j ∈ Finset.range (2 * t + 1),
            ((-1 : ℝ) ^ (alpha + j)) * (alpha.choose j : ℝ) *
              ((q : ℝ) ^ (2 * t) - (q : ℝ) ^ j)) :=
  rfl

private lemma neg_one_pow_add_eq_sub {a b : ℕ} (hb : b ≤ a) :
    ((-1 : ℝ) ^ (a + b)) = (-1 : ℝ) ^ (a - b) := by
  have h1 : ((-1 : ℝ) ^ (a + b)) = ((-1 : ℝ) ^ (a - b)) * ((-1 : ℝ) ^ (2 * b)) := by
    rw [← pow_add]; congr 1; omega
  have h2 : ((-1 : ℝ) ^ (2 * b)) = 1 := by rw [pow_mul]; norm_num
  rw [h1, h2, mul_one]

/-- For `1 ≤ α ≤ 2 * t`, `mdsWeightDistribution q t α = 0`, matching the absence of nonzero
codewords of weight strictly below the minimum distance `d = 2 * t + 1`. -/
theorem mdsWeightDistribution_eq_zero_of_le_two_mul (q t alpha : ℕ)
    (ha1 : 1 ≤ alpha) (ha2 : alpha ≤ 2 * t) :
    mdsWeightDistribution q t alpha = 0 := by
  rw [mdsWeightDistribution_def]
  suffices hinner :
      ((q : ℝ) - 1) ^ alpha +
        ∑ j ∈ Finset.range (2 * t + 1),
          ((-1 : ℝ) ^ (alpha + j)) * (alpha.choose j : ℝ) *
            ((q : ℝ) ^ (2 * t) - (q : ℝ) ^ j) = 0 by
    rw [hinner, mul_zero]
  have htrunc :
      (∑ j ∈ Finset.range (2 * t + 1),
        ((-1 : ℝ) ^ (alpha + j)) * (alpha.choose j : ℝ) *
          ((q : ℝ) ^ (2 * t) - (q : ℝ) ^ j)) =
      ∑ j ∈ Finset.range (alpha + 1),
        ((-1 : ℝ) ^ (alpha + j)) * (alpha.choose j : ℝ) *
          ((q : ℝ) ^ (2 * t) - (q : ℝ) ^ j) := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
    intro j _ hnot; have hlt : alpha < j := by rw [Finset.mem_range] at hnot; omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  rw [htrunc]
  have hsplit :
      (∑ j ∈ Finset.range (alpha + 1),
        ((-1 : ℝ) ^ (alpha + j)) * (alpha.choose j : ℝ) *
          ((q : ℝ) ^ (2 * t) - (q : ℝ) ^ j)) =
      ((-1 : ℝ) ^ alpha * (q : ℝ) ^ (2 * t)) *
        (∑ j ∈ Finset.range (alpha + 1), ((-1 : ℝ) ^ j) * (alpha.choose j : ℝ)) -
      (∑ j ∈ Finset.range (alpha + 1),
        (q : ℝ) ^ j * ((-1 : ℝ) ^ (alpha - j)) * (alpha.choose j : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc ((-1 : ℝ) ^ (alpha + j)) * (alpha.choose j : ℝ) * ((q : ℝ) ^ (2 * t) - (q : ℝ) ^ j)
        = ((-1 : ℝ) ^ alpha * (q : ℝ) ^ (2 * t)) * ((-1 : ℝ) ^ j * (alpha.choose j : ℝ)) -
            (q : ℝ) ^ j * ((-1 : ℝ) ^ (alpha + j)) * (alpha.choose j : ℝ) := by rw [pow_add]; ring
      _ = ((-1 : ℝ) ^ alpha * (q : ℝ) ^ (2 * t)) * ((-1 : ℝ) ^ j * (alpha.choose j : ℝ)) -
            (q : ℝ) ^ j * ((-1 : ℝ) ^ (alpha - j)) * (alpha.choose j : ℝ) := by
          rw [neg_one_pow_add_eq_sub hj_le]
  have halt : (∑ j ∈ Finset.range (alpha + 1), ((-1 : ℝ) ^ j) * (alpha.choose j : ℝ)) = 0 := by
    have h := Int.alternating_sum_range_choose (n := alpha)
    rw [ite_eq_right (by omega : alpha ≠ 0)] at h
    have hreal :
        ((∑ m ∈ Finset.range (alpha + 1), ((-1 : ℤ) ^ m * (alpha.choose m : ℤ)) : ℤ) : ℝ) = 0 := by
      exact_mod_cast h
    simpa [Int.cast_sum] using hreal
  have hsubpow :
      (∑ j ∈ Finset.range (alpha + 1),
        (q : ℝ) ^ j * ((-1 : ℝ) ^ (alpha - j)) * (alpha.choose j : ℝ)) =
      ((q : ℝ) - 1) ^ alpha := by rw [sub_eq_add_neg, add_pow]
  rw [hsplit, halt, hsubpow]; ring

/-- Algebraic equivalence between `InformationTheory.mdsWeightCount q (q - 1) (2 * t + 1) α` and
the paper's repaired Appendix A MDS weight distribution `mdsWeightDistribution q t α` for `1 ≤ α`
and `2 * t + 1 ≤ q - 1`. -/
theorem mdsWeightCount_eq_mdsWeightDistribution {q t alpha : ℕ}
    (ht : 2 * t + 1 ≤ q - 1) (ha1 : 1 ≤ alpha) :
    (InformationTheory.mdsWeightCount q (q - 1) (2 * t + 1) alpha : ℝ) =
      mdsWeightDistribution q t alpha := by
  have hq_pos : 0 < q := by omega
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  by_cases ha_le : alpha ≤ 2 * t
  · rw [InformationTheory.mdsWeightCount_eq_zero_of_lt q (q - 1) (by omega : alpha < 2 * t + 1),
      Int.cast_zero, mdsWeightDistribution_eq_zero_of_le_two_mul q t alpha ha1 ha_le]
  · have ha_gt : 2 * t + 1 ≤ alpha := by omega
    rw [InformationTheory.mdsWeightCount_def, ite_eq_left ha_gt, mdsWeightDistribution_def]
    push_cast
    have hlen : alpha - (2 * t + 1) + 1 = alpha - 2 * t := by omega
    rw [hlen, mul_assoc (((q - 1).choose alpha : ℕ) : ℝ)]
    congr 1
    have hq2t_ne : (q : ℝ) ^ (2 * t) ≠ 0 := pow_ne_zero _ hq_ne
    have hq_zpow : (q : ℝ) ^ (-(2 * (t : ℤ))) = ((q : ℝ) ^ (2 * t))⁻¹ := by
      rw [show -(2 * (t : ℤ)) = -((2 * t : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    rw [hq_zpow, eq_inv_mul_iff_mul_eq₀ hq2t_ne]
    have hreind :
        (q : ℝ) ^ (2 * t) *
          (∑ j ∈ Finset.range (alpha - 2 * t),
            ((-1 : ℝ) ^ j) * (alpha.choose j : ℝ) *
              ((q : ℝ) ^ (alpha - 2 * t - j) - 1)) =
        ∑ r ∈ Finset.Ico (2 * t + 1) (alpha + 1),
          ((-1 : ℝ) ^ (alpha + r)) * (alpha.choose r : ℝ) *
            ((q : ℝ) ^ r - (q : ℝ) ^ (2 * t)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ alpha - j)
        (fun j hj ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          rw [Finset.mem_range] at hj₁ hj₂; omega)
        (fun r hr ↦ ⟨alpha - r, Finset.mem_range.mpr (by
          rw [Finset.mem_Ico] at hr; omega), by rw [Finset.mem_Ico] at hr; omega⟩)
        (fun j hj ↦ ?_)
      rw [Finset.mem_range] at hj
      have hj_le : j ≤ alpha := by omega
      have hj_2t : 2 * t ≤ alpha - j := by omega
      have hsub_pow :
          (q : ℝ) ^ (2 * t) * (q : ℝ) ^ (alpha - 2 * t - j) = (q : ℝ) ^ (alpha - j) := by
        rw [← pow_add]; congr 1; omega
      have hsign : (-1 : ℝ) ^ (alpha + (alpha - j)) = (-1 : ℝ) ^ j := by
        rw [neg_one_pow_add_eq_sub (Nat.sub_le alpha j), Nat.sub_sub_self hj_le]
      rw [Nat.choose_symm hj_le, hsign]
      calc (q : ℝ) ^ (2 * t) * ((-1 : ℝ) ^ j * (alpha.choose j : ℝ) *
              ((q : ℝ) ^ (alpha - 2 * t - j) - 1))
          = (-1 : ℝ) ^ j * (alpha.choose j : ℝ) *
              ((q : ℝ) ^ (2 * t) * (q : ℝ) ^ (alpha - 2 * t - j) - (q : ℝ) ^ (2 * t)) := by ring
        _ = (-1 : ℝ) ^ j * (alpha.choose j : ℝ) * ((q : ℝ) ^ (alpha - j) - (q : ℝ) ^ (2 * t)) := by
            rw [hsub_pow]
    have hbin_q :
        ((q - 1 : ℝ) ^ alpha) =
          (∑ r ∈ Finset.range (2 * t + 1),
            ((-1 : ℝ) ^ (alpha + r)) * (alpha.choose r : ℝ) * (q : ℝ) ^ r) +
          (∑ r ∈ Finset.Ico (2 * t + 1) (alpha + 1),
            ((-1 : ℝ) ^ (alpha + r)) * (alpha.choose r : ℝ) * (q : ℝ) ^ r) := by
      have hcongr (s : Finset ℕ) (hs : ∀ m ∈ s, m ≤ alpha) :
          (∑ m ∈ s, (q : ℝ) ^ m * (-1 : ℝ) ^ (alpha - m) * (alpha.choose m : ℝ)) =
          ∑ m ∈ s, ((-1 : ℝ) ^ (alpha + m)) * (alpha.choose m : ℝ) * (q : ℝ) ^ m := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [neg_one_pow_add_eq_sub (hs m hm)]; ring
      rw [sub_eq_add_neg, add_pow,
        ← Finset.sum_range_add_sum_Ico _ (by omega : 2 * t + 1 ≤ alpha + 1),
        hcongr _ (fun m hm ↦
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans (by omega : 2 * t ≤ alpha)),
        hcongr _ (fun m hm ↦ Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hm).2)]
    have hbin_zero :
        (∑ r ∈ Finset.range (2 * t + 1),
          ((-1 : ℝ) ^ (alpha + r)) * (alpha.choose r : ℝ) * (q : ℝ) ^ (2 * t)) +
        (∑ r ∈ Finset.Ico (2 * t + 1) (alpha + 1),
          ((-1 : ℝ) ^ (alpha + r)) * (alpha.choose r : ℝ) * (q : ℝ) ^ (2 * t)) = 0 := by
      have halt : (∑ j ∈ Finset.range (alpha + 1), ((-1 : ℝ) ^ j) * (alpha.choose j : ℝ)) = 0 := by
        have h := Int.alternating_sum_range_choose (n := alpha)
        rw [ite_eq_right (by omega : alpha ≠ 0)] at h
        have hreal :
            ((∑ m ∈ Finset.range (alpha + 1), ((-1 : ℤ) ^ m * (alpha.choose m : ℤ)) : ℤ) : ℝ) =
              0 := by
          exact_mod_cast h
        simpa [Int.cast_sum] using hreal
      have hsplit :
          (∑ r ∈ Finset.range (alpha + 1),
            ((-1 : ℝ) ^ (alpha + r)) * (alpha.choose r : ℝ)) = 0 := by
        have hmul :
            (∑ r ∈ Finset.range (alpha + 1), ((-1 : ℝ) ^ (alpha + r)) * (alpha.choose r : ℝ)) =
              (-1 : ℝ) ^ alpha *
                ∑ r ∈ Finset.range (alpha + 1), ((-1 : ℝ) ^ r) * (alpha.choose r : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [pow_add]; ring
        rw [hmul, halt, mul_zero]
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : 2 * t + 1 ≤ alpha + 1)] at hsplit
      calc (∑ r ∈ Finset.range (2 * t + 1),
              ((-1 : ℝ) ^ (alpha + r) * (alpha.choose r : ℝ) * (q : ℝ) ^ (2 * t))) +
            (∑ r ∈ Finset.Ico (2 * t + 1) (alpha + 1),
              ((-1 : ℝ) ^ (alpha + r) * (alpha.choose r : ℝ) * (q : ℝ) ^ (2 * t)))
          = ((∑ r ∈ Finset.range (2 * t + 1), (-1 : ℝ) ^ (alpha + r) * (alpha.choose r : ℝ)) +
              (∑ r ∈ Finset.Ico (2 * t + 1) (alpha + 1),
                (-1 : ℝ) ^ (alpha + r) * (alpha.choose r : ℝ))) * (q : ℝ) ^ (2 * t) := by
            simp_rw [← Finset.sum_mul]; ring
        _ = 0 * (q : ℝ) ^ (2 * t) := by rw [hsplit]
        _ = 0 := zero_mul _
    rw [hreind, hbin_q]
    have hsplit_lhs :
        (∑ r ∈ Finset.Ico (2 * t + 1) (alpha + 1),
          ((-1 : ℝ) ^ (alpha + r)) * (alpha.choose r : ℝ) * ((q : ℝ) ^ r - (q : ℝ) ^ (2 * t))) =
        (∑ r ∈ Finset.Ico (2 * t + 1) (alpha + 1),
          ((-1 : ℝ) ^ (alpha + r)) * (alpha.choose r : ℝ) * (q : ℝ) ^ r) -
        (∑ r ∈ Finset.Ico (2 * t + 1) (alpha + 1),
          ((-1 : ℝ) ^ (alpha + r)) * (alpha.choose r : ℝ) * (q : ℝ) ^ (2 * t)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hsplit_rhs_sum :
        (∑ j ∈ Finset.range (2 * t + 1),
          ((-1 : ℝ) ^ (alpha + j)) * (alpha.choose j : ℝ) * ((q : ℝ) ^ (2 * t) - (q : ℝ) ^ j)) =
        (∑ j ∈ Finset.range (2 * t + 1),
          ((-1 : ℝ) ^ (alpha + j)) * (alpha.choose j : ℝ) * (q : ℝ) ^ (2 * t)) -
        (∑ j ∈ Finset.range (2 * t + 1),
          ((-1 : ℝ) ^ (alpha + j)) * (alpha.choose j : ℝ) * (q : ℝ) ^ j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit_lhs, hsplit_rhs_sum]
    linarith [hbin_zero]

/-- **MDS weight distribution theorem**: for any `[q - 1, q - 1 - 2 * t, 2 * t + 1]_q` MDS linear
code `C` over `F` (`Fintype.card F = q`, `2 * t + 1 ≤ q - 1`) and every nonzero weight `1 ≤ α`,
the number of codewords of `C` in `TauCeti.weightShell (Fin (q - 1)) F α` equals
`mdsWeightDistribution q t α`. -/
theorem card_weightShell_inter_mds_eq_mdsWeightDistribution
    {q t alpha : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {C : TauCeti.LinearCode F (Fin (q - 1))}
    (hq : Fintype.card F = q) (ht : 2 * t + 1 ≤ q - 1)
    (hmds : TauCeti.IsMDS C) [DecidablePred (· ∈ C)] (hdim : Module.finrank F C = q - 1 - 2 * t)
    (ha1 : 1 ≤ alpha) :
    (((TauCeti.weightShell (Fin (q - 1)) F alpha).filter (· ∈ C)).card : ℝ) =
      mdsWeightDistribution q t alpha := by
  classical
  have hfin : (C : Set (Fin (q - 1) → F)).Finite := Set.toFinite _
  have hcard_eq :
      ((TauCeti.weightShell (Fin (q - 1)) F alpha).filter (· ∈ C)).card =
        (C : Set (Fin (q - 1) → F)).weightDistribution alpha := by
    rw [Set.weightDistribution_eq_card_filter hfin alpha]
    refine Finset.card_bij (fun x _ ↦ x) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro x hx
      rw [Finset.mem_filter, TauCeti.mem_weightShell] at hx
      exact Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hx.2, hx.1⟩
    · intro x hx
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hx
      exact ⟨x, Finset.mem_filter.mpr
        ⟨(TauCeti.mem_weightShell (Fin (q - 1)) F).mpr hx.2, hx.1⟩, rfl⟩
  have hd_eq : (C : Set (Fin (q - 1) → F)).hammingMinDist = 2 * t + 1 := by
    rw [hmds.hammingMinDist_eq, Fintype.card_fin, hdim]; omega
  have hint := TauCeti.LinearCode.int_weightDistribution_eq_of_isMDS C hmds ha1
  rw [hq, Fintype.card_fin, hd_eq] at hint
  have hreal : ((C : Set (Fin (q - 1) → F)).weightDistribution alpha : ℝ) =
      (InformationTheory.mdsWeightCount q (q - 1) (2 * t + 1) alpha : ℝ) := by
    exact_mod_cast hint
  rw [hcard_eq, hreal]
  exact mdsWeightCount_eq_mdsWeightDistribution ht ha1

end MDSWeightDistribution

/-! ### 5. GLDPC, SC-GLDPC, and Sliding-Window Density Evolution -/

section DensityEvolutionMaps

/-- Unexpanded single-iteration GLDPC density evolution map `f(x; p_s)` over a `q`-ary symmetric
channel. -/
def gldpcDEUnexpanded (q n : ℕ) (pErr pMiscorr : ℕ → ℝ) (x pS : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n,
    ((n - 1).choose i : ℝ) * (x / ((q : ℝ) - 1)) ^ i * ((q : ℝ) - 1) ^ i *
      (1 - x) ^ (n - i - 1) *
      ((∑ _j ∈ Finset.Icc 1 (q - 1), pS / ((q : ℝ) - 1)) * pErr i +
        (1 - pS) * pMiscorr i)

/-- Definitional unfolding of `gldpcDEUnexpanded`. -/
theorem gldpcDEUnexpanded_def (q n : ℕ) (pErr pMiscorr : ℕ → ℝ) (x pS : ℝ) :
    gldpcDEUnexpanded q n pErr pMiscorr x pS =
      ∑ i ∈ Finset.range n,
        ((n - 1).choose i : ℝ) * (x / ((q : ℝ) - 1)) ^ i * ((q : ℝ) - 1) ^ i *
          (1 - x) ^ (n - i - 1) *
          ((∑ _j ∈ Finset.Icc 1 (q - 1), pS / ((q : ℝ) - 1)) * pErr i +
            (1 - pS) * pMiscorr i) :=
  rfl

/-- Simplified single-iteration GLDPC density evolution map `f(x; p_s)`. -/
def gldpcDEMap (n : ℕ) (pErr pMiscorr : ℕ → ℝ) (x pS : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n,
    ((n - 1).choose i : ℝ) * (1 - x) ^ (n - i - 1) * x ^ i *
      (pS * pErr i + (1 - pS) * pMiscorr i)

/-- Definitional unfolding of `gldpcDEMap`. -/
theorem gldpcDEMap_def (n : ℕ) (pErr pMiscorr : ℕ → ℝ) (x pS : ℝ) :
    gldpcDEMap n pErr pMiscorr x pS =
      ∑ i ∈ Finset.range n,
        ((n - 1).choose i : ℝ) * (1 - x) ^ (n - i - 1) * x ^ i *
          (pS * pErr i + (1 - pS) * pMiscorr i) :=
  rfl

/-- Equivalence between `gldpcDEUnexpanded` and `gldpcDEMap` for `2 ≤ q`. -/
theorem gldpcDEUnexpanded_eq_gldpcDEMap {q : ℕ} (hq : 2 ≤ q) (n : ℕ)
    (pErr pMiscorr : ℕ → ℝ) (x pS : ℝ) :
    gldpcDEUnexpanded q n pErr pMiscorr x pS = gldpcDEMap n pErr pMiscorr x pS := by
  have hq1_ne : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq; linarith
  have hcard_q : ((Finset.Icc 1 (q - 1)).card : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.card_Icc, Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.cast_sub (by omega : 1 ≤ q),
      Nat.cast_one]
  have hsum_q : (∑ _j ∈ Finset.Icc 1 (q - 1), pS / ((q : ℝ) - 1)) = pS := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard_q, mul_div_cancel₀ _ hq1_ne]
  rw [gldpcDEUnexpanded_def, gldpcDEMap_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsum_q, div_pow, mul_assoc (((n - 1).choose i : ℝ)),
    div_mul_cancel₀ _ (pow_ne_zero i hq1_ne)]
  ring

/-- Nonnegativity of `gldpcDEMap` when `x, pS ∈ [0, 1]` and `pErr, pMiscorr` are nonnegative on
`range n`. -/
theorem gldpcDEMap_nonneg {n : ℕ} {pErr pMiscorr : ℕ → ℝ} {x pS : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hpS : pS ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ i < n, 0 ≤ pErr i ∧ 0 ≤ pMiscorr i) :
    0 ≤ gldpcDEMap n pErr pMiscorr x pS := by
  rw [gldpcDEMap_def]
  refine Finset.sum_nonneg fun i hi ↦ ?_
  obtain ⟨hpe, hpm⟩ := hp i (Finset.mem_range.mp hi)
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hpS1 : 0 ≤ 1 - pS := sub_nonneg.mpr hpS.2
  have h0 : 0 ≤ x := hx.1; have hpS0 : 0 ≤ pS := hpS.1
  positivity

/-- Upper bound `gldpcDEMap n pErr pMiscorr x pS ≤ 1` when `1 ≤ n`, `x, pS ∈ [0, 1]`, and
`pErr, pMiscorr ≤ 1` on `range n`. -/
theorem gldpcDEMap_le_one {n : ℕ} (hn : 1 ≤ n) {pErr pMiscorr : ℕ → ℝ} {x pS : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hpS : pS ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ i < n, pErr i ≤ 1 ∧ pMiscorr i ≤ 1) :
    gldpcDEMap n pErr pMiscorr x pS ≤ 1 := by
  rw [gldpcDEMap_def]
  have hx0 : 0 ≤ x := hx.1; have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hpS0 : 0 ≤ pS := hpS.1; have hpS1 : 0 ≤ 1 - pS := sub_nonneg.mpr hpS.2
  have hterm (i : ℕ) (hi : i ∈ Finset.range n) :
      ((n - 1).choose i : ℝ) * (1 - x) ^ (n - i - 1) * x ^ i *
        (pS * pErr i + (1 - pS) * pMiscorr i) ≤
      ((n - 1).choose i : ℝ) * (1 - x) ^ (n - i - 1) * x ^ i := by
    obtain ⟨hpe, hpm⟩ := hp i (Finset.mem_range.mp hi)
    have hprob : pS * pErr i + (1 - pS) * pMiscorr i ≤ 1 := by nlinarith
    have hcoeff : 0 ≤ ((n - 1).choose i : ℝ) * (1 - x) ^ (n - i - 1) * x ^ i := by positivity
    nlinarith
  calc ∑ i ∈ Finset.range n,
        ((n - 1).choose i : ℝ) * (1 - x) ^ (n - i - 1) * x ^ i *
          (pS * pErr i + (1 - pS) * pMiscorr i)
      ≤ ∑ i ∈ Finset.range n,
          ((n - 1).choose i : ℝ) * (1 - x) ^ (n - i - 1) * x ^ i :=
        Finset.sum_le_sum hterm
    _ = (x + (1 - x)) ^ (n - 1) := by
        have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
        conv_lhs => rw [hn_eq]
        rw [add_pow]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show n - 1 + 1 - i - 1 = n - 1 - i by omega, show n - 1 + 1 - 1 = n - 1 by omega]
        ring
    _ = 1 := by simp

/-- Invariance of `[0, 1]` under `gldpcDEMap` when `1 ≤ n`. -/
theorem gldpcDEMap_mem_Icc {n : ℕ} (hn : 1 ≤ n) {pErr pMiscorr : ℕ → ℝ} {x pS : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hpS : pS ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ i < n, pErr i ∈ Set.Icc (0 : ℝ) 1 ∧ pMiscorr i ∈ Set.Icc (0 : ℝ) 1) :
    gldpcDEMap n pErr pMiscorr x pS ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨gldpcDEMap_nonneg hx hpS fun i hi ↦ ⟨(hp i hi).1.1, (hp i hi).2.1⟩,
   gldpcDEMap_le_one hn hx hpS fun i hi ↦ ⟨(hp i hi).1.2, (hp i hi).2.2⟩⟩

/-- Average symbol error probability `x_{i,c}^{(ℓ)}` from constraint nodes at spatial position `i`
to variable nodes at positions `[i, i + w - 1]`. -/
def scGldpcCNProb (w : ℕ) (x : ℤ → ℝ) (i : ℤ) : ℝ :=
  (1 / (w : ℝ)) * ∑ j ∈ Finset.range w, x (i + (j : ℤ))

/-- Definitional unfolding of `scGldpcCNProb`. -/
theorem scGldpcCNProb_def (w : ℕ) (x : ℤ → ℝ) (i : ℤ) :
    scGldpcCNProb w x i = (1 / (w : ℝ)) * ∑ j ∈ Finset.range w, x (i + (j : ℤ)) :=
  rfl

/-- Invariance of `[0, 1]`-valued spatial error profiles under `scGldpcCNProb` when `1 ≤ w`. -/
theorem scGldpcCNProb_mem_Icc {w : ℕ} (hw : 1 ≤ w) {x : ℤ → ℝ}
    (hx : ∀ k : ℤ, x k ∈ Set.Icc (0 : ℝ) 1) (i : ℤ) :
    scGldpcCNProb w x i ∈ Set.Icc (0 : ℝ) 1 := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  rw [scGldpcCNProb_def]
  constructor
  · have hnn := Finset.sum_nonneg (s := Finset.range w) fun j _ ↦ (hx (i + j)).1
    positivity
  · have hle : (∑ j ∈ Finset.range w, x (i + (j : ℤ))) ≤ ∑ _j ∈ Finset.range w, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ (hx _).2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hle
    calc (1 / (w : ℝ)) * ∑ j ∈ Finset.range w, x (i + (j : ℤ))
        ≤ (1 / (w : ℝ)) * (w : ℝ) := by gcongr
      _ = 1 := one_div_mul_cancel hw_pos.ne'

/-- Variable-node update `x_i^{(ℓ+1)}` at spatial position `i` from constraint-node probabilities
`x_{i-l,c}^{(ℓ)}` for `0 ≤ l < w`. -/
def scGldpcVNStep (w : ℕ) (f : ℝ → ℝ → ℝ) (xc : ℤ → ℝ) (pS : ℝ) (i : ℤ) : ℝ :=
  (1 / (w : ℝ)) * ∑ l ∈ Finset.range w, f (xc (i - (l : ℤ))) pS

/-- Definitional unfolding of `scGldpcVNStep`. -/
theorem scGldpcVNStep_def (w : ℕ) (f : ℝ → ℝ → ℝ) (xc : ℤ → ℝ) (pS : ℝ) (i : ℤ) :
    scGldpcVNStep w f xc pS i = (1 / (w : ℝ)) * ∑ l ∈ Finset.range w, f (xc (i - (l : ℤ))) pS :=
  rfl

/-- Combined single-iteration SC-GLDPC density evolution recursion at spatial position `i`. -/
def scGldpcStep (w : ℕ) (f : ℝ → ℝ → ℝ) (x : ℤ → ℝ) (pS : ℝ) (i : ℤ) : ℝ :=
  (1 / (w : ℝ)) *
    ∑ l ∈ Finset.range w,
      f ((1 / (w : ℝ)) * ∑ j ∈ Finset.range w, x (i - (l : ℤ) + (j : ℤ))) pS

/-- Definitional unfolding of `scGldpcStep`. -/
theorem scGldpcStep_def (w : ℕ) (f : ℝ → ℝ → ℝ) (x : ℤ → ℝ) (pS : ℝ) (i : ℤ) :
    scGldpcStep w f x pS i =
      (1 / (w : ℝ)) *
        ∑ l ∈ Finset.range w,
          f ((1 / (w : ℝ)) * ∑ j ∈ Finset.range w, x (i - (l : ℤ) + (j : ℤ))) pS :=
  rfl

/-- Composing `scGldpcVNStep` with `scGldpcCNProb` yields `scGldpcStep`. -/
theorem scGldpcVNStep_scGldpcCNProb_eq_scGldpcStep (w : ℕ) (f : ℝ → ℝ → ℝ)
    (x : ℤ → ℝ) (pS : ℝ) (i : ℤ) :
    scGldpcVNStep w f (scGldpcCNProb w x) pS i = scGldpcStep w f x pS i :=
  rfl

/-- Invariance of `[0, 1]`-valued spatial error profiles under `scGldpcStep` when `1 ≤ w`. -/
theorem scGldpcStep_mem_Icc {w : ℕ} (hw : 1 ≤ w) {f : ℝ → ℝ → ℝ} {x : ℤ → ℝ} {pS : ℝ}
    (hx : ∀ k : ℤ, x k ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ u ∈ Set.Icc (0 : ℝ) 1, f u pS ∈ Set.Icc (0 : ℝ) 1) (i : ℤ) :
    scGldpcStep w f x pS i ∈ Set.Icc (0 : ℝ) 1 := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have havg_mem (l : ℕ) :
      ((1 / (w : ℝ)) * ∑ j ∈ Finset.range w, x (i - (l : ℤ) + (j : ℤ))) ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [scGldpcCNProb_def, add_assoc] using scGldpcCNProb_mem_Icc hw hx (i - (l : ℤ))
  rw [scGldpcStep_def]
  constructor
  · have hsum_nn :
        0 ≤ ∑ l ∈ Finset.range w,
          f ((1 / (w : ℝ)) * ∑ j ∈ Finset.range w, x (i - (l : ℤ) + (j : ℤ))) pS :=
      Finset.sum_nonneg fun l _ ↦ (hf _ (havg_mem l)).1
    positivity
  · have hsum_le :
        (∑ l ∈ Finset.range w,
          f ((1 / (w : ℝ)) * ∑ j ∈ Finset.range w, x (i - (l : ℤ) + (j : ℤ))) pS) ≤
        ∑ _l ∈ Finset.range w, (1 : ℝ) :=
      Finset.sum_le_sum fun l _ ↦ (hf _ (havg_mem l)).2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum_le
    calc (1 / (w : ℝ)) *
          ∑ l ∈ Finset.range w,
            f ((1 / (w : ℝ)) * ∑ j ∈ Finset.range w, x (i - (l : ℤ) + (j : ℤ))) pS
        ≤ (1 / (w : ℝ)) * (w : ℝ) := by gcongr
      _ = 1 := one_div_mul_cancel hw_pos.ne'

/-- Specialization of `scGldpcStep` to coupling width `w = 2` (nonbinary staircase codes). -/
theorem scGldpcStep_two (f : ℝ → ℝ → ℝ) (x : ℤ → ℝ) (pS : ℝ) (i : ℤ) :
    scGldpcStep 2 f x pS i =
      (1 / 2) * (f ((1 / 2) * (x i + x (i + 1))) pS + f ((1 / 2) * (x (i - 1) + x i)) pS) := by
  rw [scGldpcStep_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, sub_zero, add_zero, zero_add]
  rw [sub_add_cancel i 1]

/-- Window-freezing restriction setting spatial positions outside `W` to `0`. -/
def windowFreeze (W : Set ℤ) [DecidablePred (· ∈ W)] (x : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i ∈ W then x i else 0

/-- Definitional unfolding of `windowFreeze`. -/
theorem windowFreeze_def (W : Set ℤ) [DecidablePred (· ∈ W)] (x : ℤ → ℝ) (i : ℤ) :
    windowFreeze W x i = if i ∈ W then x i else 0 :=
  rfl

/-- Evaluation of `windowFreeze` inside the window `W`. -/
@[simp]
theorem windowFreeze_of_mem {W : Set ℤ} [DecidablePred (· ∈ W)] (x : ℤ → ℝ) {i : ℤ} (hi : i ∈ W) :
    windowFreeze W x i = x i :=
  ite_eq_left hi

/-- Evaluation of `windowFreeze` outside the window `W`. -/
@[simp]
theorem windowFreeze_of_notMem {W : Set ℤ} [DecidablePred (· ∈ W)] (x : ℤ → ℝ) {i : ℤ}
    (hi : i ∉ W) : windowFreeze W x i = 0 :=
  ite_eq_right hi

/-- `windowFreeze` preserves `[0, 1]`-valued spatial profiles. -/
theorem windowFreeze_mem_Icc (W : Set ℤ) [DecidablePred (· ∈ W)] {x : ℤ → ℝ}
    (hx : ∀ k : ℤ, x k ∈ Set.Icc (0 : ℝ) 1) (i : ℤ) :
    windowFreeze W x i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [windowFreeze_def]; split_ifs
  · exact hx i
  · exact ⟨le_rfl, zero_le_one⟩

/-- Window-frozen constraint-node symbol error probability `x'^{(ℓ)}_{i,c}` on window `W`
(Appendix A, unnumbered window-freezing display, lines 671–684), equal to `scGldpcCNProb w x i`
for `i ∈ W` and `0` for `i ∉ W`. -/
def scGldpcWindowCNProb (W : Set ℤ) [DecidablePred (· ∈ W)] (w : ℕ) (x : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i ∈ W then scGldpcCNProb w x i else 0

/-- Definitional unfolding of `scGldpcWindowCNProb`. -/
theorem scGldpcWindowCNProb_def (W : Set ℤ) [DecidablePred (· ∈ W)] (w : ℕ) (x : ℤ → ℝ)
    (i : ℤ) :
    scGldpcWindowCNProb W w x i = if i ∈ W then scGldpcCNProb w x i else 0 :=
  rfl

/-- `scGldpcWindowCNProb` equals `windowFreeze` applied to `scGldpcCNProb`. -/
theorem scGldpcWindowCNProb_eq_windowFreeze (W : Set ℤ) [DecidablePred (· ∈ W)] (w : ℕ)
    (x : ℤ → ℝ) (i : ℤ) :
    scGldpcWindowCNProb W w x i = windowFreeze W (scGldpcCNProb w x) i :=
  rfl

/-- Inside the active window `W`, `scGldpcWindowCNProb` agrees with `scGldpcCNProb`. -/
@[simp]
theorem scGldpcWindowCNProb_of_mem {W : Set ℤ} [DecidablePred (· ∈ W)] (w : ℕ) (x : ℤ → ℝ)
    {i : ℤ} (hi : i ∈ W) :
    scGldpcWindowCNProb W w x i = scGldpcCNProb w x i :=
  ite_eq_left hi

/-- Outside the active window `W`, `scGldpcWindowCNProb` vanishes. -/
@[simp]
theorem scGldpcWindowCNProb_of_notMem {W : Set ℤ} [DecidablePred (· ∈ W)] (w : ℕ) (x : ℤ → ℝ)
    {i : ℤ} (hi : i ∉ W) :
    scGldpcWindowCNProb W w x i = 0 :=
  ite_eq_right hi

/-- Invariance of `[0, 1]`-valued profiles under `scGldpcWindowCNProb` when `1 ≤ w`. -/
theorem scGldpcWindowCNProb_mem_Icc (W : Set ℤ) [DecidablePred (· ∈ W)] {w : ℕ} (hw : 1 ≤ w)
    {x : ℤ → ℝ} (hx : ∀ k : ℤ, x k ∈ Set.Icc (0 : ℝ) 1) (i : ℤ) :
    scGldpcWindowCNProb W w x i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [scGldpcWindowCNProb_def]; split_ifs
  · exact scGldpcCNProb_mem_Icc hw hx i
  · exact ⟨le_rfl, zero_le_one⟩

/-- Single sliding-window SC-GLDPC density evolution step on window `W`. -/
def scGldpcWindowStep (W : Set ℤ) [DecidablePred (· ∈ W)] (w : ℕ) (f : ℝ → ℝ → ℝ)
    (x : ℤ → ℝ) (pS : ℝ) (i : ℤ) : ℝ :=
  if i ∈ W then scGldpcStep w f (windowFreeze W x) pS i else 0

/-- Definitional unfolding of `scGldpcWindowStep`. -/
theorem scGldpcWindowStep_def (W : Set ℤ) [DecidablePred (· ∈ W)] (w : ℕ) (f : ℝ → ℝ → ℝ)
    (x : ℤ → ℝ) (pS : ℝ) (i : ℤ) :
    scGldpcWindowStep W w f x pS i =
      if i ∈ W then scGldpcStep w f (windowFreeze W x) pS i else 0 :=
  rfl

/-- Outside the active window `W`, `scGldpcWindowStep` vanishes. -/
@[simp]
theorem scGldpcWindowStep_of_notMem {W : Set ℤ} [DecidablePred (· ∈ W)] (w : ℕ) (f : ℝ → ℝ → ℝ)
    (x : ℤ → ℝ) (pS : ℝ) {i : ℤ} (hi : i ∉ W) :
    scGldpcWindowStep W w f x pS i = 0 :=
  ite_eq_right hi

/-- Inside the active window `W`, `scGldpcWindowStep` applies `scGldpcStep` to the frozen
profile. -/
@[simp]
theorem scGldpcWindowStep_of_mem {W : Set ℤ} [DecidablePred (· ∈ W)] (w : ℕ) (f : ℝ → ℝ → ℝ)
    (x : ℤ → ℝ) (pS : ℝ) {i : ℤ} (hi : i ∈ W) :
    scGldpcWindowStep W w f x pS i = scGldpcStep w f (windowFreeze W x) pS i :=
  ite_eq_left hi

/-- Inside the active window `W`, `scGldpcWindowStep` equals `scGldpcVNStep` evaluated on the
constraint-node probabilities `scGldpcCNProb w (windowFreeze W x)`. -/
theorem scGldpcWindowStep_eq_scGldpcVNStep (W : Set ℤ) [DecidablePred (· ∈ W)] (w : ℕ)
    (f : ℝ → ℝ → ℝ) (x : ℤ → ℝ) (pS : ℝ) {i : ℤ} (hi : i ∈ W) :
    scGldpcWindowStep W w f x pS i =
      scGldpcVNStep w f (scGldpcCNProb w (windowFreeze W x)) pS i := by
  rw [scGldpcWindowStep_of_mem w f x pS hi, scGldpcVNStep_scGldpcCNProb_eq_scGldpcStep]

/-- Invariance of `[0, 1]`-valued profiles under `scGldpcWindowStep` when `1 ≤ w`. -/
theorem scGldpcWindowStep_mem_Icc (W : Set ℤ) [DecidablePred (· ∈ W)] {w : ℕ} (hw : 1 ≤ w)
    {f : ℝ → ℝ → ℝ} {x : ℤ → ℝ} {pS : ℝ}
    (hx : ∀ k : ℤ, x k ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ u ∈ Set.Icc (0 : ℝ) 1, f u pS ∈ Set.Icc (0 : ℝ) 1) (i : ℤ) :
    scGldpcWindowStep W w f x pS i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [scGldpcWindowStep_def]; split_ifs
  · exact scGldpcStep_mem_Icc hw (windowFreeze_mem_Icc W hx) hf i
  · exact ⟨le_rfl, zero_le_one⟩

/-- Multi-iteration sliding-window SC-GLDPC density evolution trajectory `x'^{(ℓ)}_i`. -/
def scGldpcWindowIter (W : Set ℤ) [DecidablePred (· ∈ W)] (w : ℕ) (f : ℝ → ℝ → ℝ)
    (x0 : ℤ → ℝ) (pS : ℝ) : ℕ → ℤ → ℝ
  | 0 => windowFreeze W x0
  | ell + 1 => scGldpcWindowStep W w f (scGldpcWindowIter W w f x0 pS ell) pS

/-- Base case `ℓ = 0` of `scGldpcWindowIter`. -/
@[simp]
theorem scGldpcWindowIter_zero (W : Set ℤ) [DecidablePred (· ∈ W)] (w : ℕ) (f : ℝ → ℝ → ℝ)
    (x0 : ℤ → ℝ) (pS : ℝ) :
    scGldpcWindowIter W w f x0 pS 0 = windowFreeze W x0 :=
  rfl

/-- Inductive step `ℓ + 1` of `scGldpcWindowIter`. -/
@[simp]
theorem scGldpcWindowIter_succ (W : Set ℤ) [DecidablePred (· ∈ W)] (w : ℕ) (f : ℝ → ℝ → ℝ)
    (x0 : ℤ → ℝ) (pS : ℝ) (ell : ℕ) :
    scGldpcWindowIter W w f x0 pS (ell + 1) =
      scGldpcWindowStep W w f (scGldpcWindowIter W w f x0 pS ell) pS :=
  rfl

/-- Every iterate of `scGldpcWindowIter` remains `[0, 1]`-valued when `1 ≤ w`. -/
theorem scGldpcWindowIter_mem_Icc (W : Set ℤ) [DecidablePred (· ∈ W)] {w : ℕ} (hw : 1 ≤ w)
    {f : ℝ → ℝ → ℝ} {x0 : ℤ → ℝ} {pS : ℝ}
    (hx0 : ∀ k : ℤ, x0 k ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ u ∈ Set.Icc (0 : ℝ) 1, f u pS ∈ Set.Icc (0 : ℝ) 1) (ell : ℕ) (i : ℤ) :
    scGldpcWindowIter W w f x0 pS ell i ∈ Set.Icc (0 : ℝ) 1 := by
  induction ell generalizing i with
  | zero => exact windowFreeze_mem_Icc W hx0 i
  | succ ell ih => exact scGldpcWindowStep_mem_Icc W hw ih hf i

/-- Outside the active window `W`, every iterate of `scGldpcWindowIter` vanishes. -/
theorem scGldpcWindowIter_of_notMem {W : Set ℤ} [DecidablePred (· ∈ W)] (w : ℕ) (f : ℝ → ℝ → ℝ)
    (x0 : ℤ → ℝ) (pS : ℝ) (ell : ℕ) {i : ℤ} (hi : i ∉ W) :
    scGldpcWindowIter W w f x0 pS ell i = 0 := by
  cases ell with
  | zero => exact windowFreeze_of_notMem x0 hi
  | succ ell => exact scGldpcWindowStep_of_notMem w f _ pS hi

/-- Post-FEC average symbol error probability over a finite set of spatial positions `S : Finset ℤ`,
defined as the spatial arithmetic mean `(1 / (S.card : ℝ)) * ∑ i ∈ S, x i`. -/
def scGldpcPostFECProb (S : Finset ℤ) (x : ℤ → ℝ) : ℝ :=
  (1 / (S.card : ℝ)) * ∑ i ∈ S, x i

/-- Definitional unfolding of `scGldpcPostFECProb`. -/
theorem scGldpcPostFECProb_def (S : Finset ℤ) (x : ℤ → ℝ) :
    scGldpcPostFECProb S x = (1 / (S.card : ℝ)) * ∑ i ∈ S, x i :=
  rfl

/-- Nonnegativity of `scGldpcPostFECProb` for `[0, 1]`-valued spatial profiles. -/
theorem scGldpcPostFECProb_nonneg {S : Finset ℤ} {x : ℤ → ℝ}
    (hx : ∀ i ∈ S, 0 ≤ x i) :
    0 ≤ scGldpcPostFECProb S x := by
  rw [scGldpcPostFECProb_def]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg hx)

/-- Upper bound `scGldpcPostFECProb S x ≤ 1` on any nonempty spatial position set `S`. -/
theorem scGldpcPostFECProb_le_one {S : Finset ℤ} (hS : S.Nonempty) {x : ℤ → ℝ}
    (hx : ∀ i ∈ S, x i ≤ 1) :
    scGldpcPostFECProb S x ≤ 1 := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsum : (∑ i ∈ S, x i) ≤ (S.card : ℝ) := by
    calc ∑ i ∈ S, x i
        ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum hx
      _ = (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [scGldpcPostFECProb_def]
  calc (1 / (S.card : ℝ)) * ∑ i ∈ S, x i
      ≤ (1 / (S.card : ℝ)) * (S.card : ℝ) := by gcongr
    _ = 1 := one_div_mul_cancel hS_pos.ne'

/-- Interval invariance `scGldpcPostFECProb S x ∈ [0, 1]` on any nonempty finite position set
`S`. -/
theorem scGldpcPostFECProb_mem_Icc {S : Finset ℤ} (hS : S.Nonempty) {x : ℤ → ℝ}
    (hx : ∀ i ∈ S, x i ∈ Set.Icc (0 : ℝ) 1) :
    scGldpcPostFECProb S x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨scGldpcPostFECProb_nonneg fun i hi ↦ (hx i hi).1,
   scGldpcPostFECProb_le_one hS fun i hi ↦ (hx i hi).2⟩

/-- For any sliding-window SC-GLDPC DE trajectory `scGldpcWindowIter`, the post-FEC spatial average
over any nonempty finite set `S` remains in `[0, 1]`. -/
theorem scGldpcPostFECProb_scGldpcWindowIter_mem_Icc (S : Finset ℤ) (hS : S.Nonempty)
    (W : Set ℤ) [DecidablePred (· ∈ W)] {w : ℕ} (hw : 1 ≤ w) {f : ℝ → ℝ → ℝ}
    {x0 : ℤ → ℝ} {pS : ℝ} (hx0 : ∀ k : ℤ, x0 k ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ u ∈ Set.Icc (0 : ℝ) 1, f u pS ∈ Set.Icc (0 : ℝ) 1) (ell : ℕ) :
    scGldpcPostFECProb S (scGldpcWindowIter W w f x0 pS ell) ∈ Set.Icc (0 : ℝ) 1 :=
  scGldpcPostFECProb_mem_Icc hS fun i _ ↦ scGldpcWindowIter_mem_Icc W hw hx0 hf ell i

end DensityEvolutionMaps

end Papers.arxiv_1705_07011
