module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Yang, Ming Ding, Guoqiang Mao, Xiaohu
   Ge, "Performance Analysis of Dense Small Cell Networks with Generalized Fading",
   arXiv:1702.04936 (v1), https://arxiv.org/abs/1702.04936. Original paper copyright (c) 2017
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1702_04936.CellAssociation

/-!
# Boundary Counterexample for Zero Noise in Lemma 1

Provides a concrete nonnegative summable sequence `a : ℕ → ℝ` with `W = 0` demonstrating that the
equivalence `seqSinr a W m > seqSinr a W n ↔ a m > a n` requires positive noise power `W > 0` (or
positive interference-plus-noise denominators) when at most one base station has nonzero power.

## Main declarations

- `Papers.arxiv_1702_04936.zeroNoiseSinglePowerSeq`: nonnegative sequence supported at `0`.
- `Papers.arxiv_1702_04936.not_seqSinr_gt_iff_gt_at_zero_noise`: boundary check showing that
  under Lean's totalized real division (`x / 0 = 0`), the unguarded `W = 0` equivalence fails when
  at most one base station has nonzero power.

## Source correspondence

- `Draft_ICC2017_v4.tex` (`arXiv:1702.04936v1`),
  Section II-B (Lemma 1, lines 278–288).

## Formalization notes

- Lemma 1 leaves summability of `{a_q}` and positivity of the interference-plus-noise denominators
  implicit. When `W = 0` and at most one base station has positive power, the denominator
  `∑_{q ≠ 0} a_q + W` vanishes (so the ratio is undefined in standard real analysis, and evaluates
  to `0` under Lean's totalized division `x / 0 = 0`), motivating the explicit `Summable a` and
  positive-denominator (`0 < W` or `seqSinr_gt_iff_gt_of_pos_denom`) hypotheses in
  `CellAssociation.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_1702_04936

/-- Nonnegative power sequence on `ℕ` equal to `2` at `0` and `0` elsewhere. -/
@[expose] def zeroNoiseSinglePowerSeq (q : ℕ) : ℝ :=
  if q = 0 then 2 else 0

/-- Defining equation for `zeroNoiseSinglePowerSeq`. -/
theorem zeroNoiseSinglePowerSeq_def (q : ℕ) :
    zeroNoiseSinglePowerSeq q = if q = 0 then 2 else 0 :=
  rfl

/-- Every term of `zeroNoiseSinglePowerSeq` is nonnegative. -/
theorem zeroNoiseSinglePowerSeq_nonneg (q : ℕ) : 0 ≤ zeroNoiseSinglePowerSeq q := by
  unfold zeroNoiseSinglePowerSeq
  split_ifs <;> norm_num

/-- `zeroNoiseSinglePowerSeq` is summable with total sum `2`. -/
theorem summable_zeroNoiseSinglePowerSeq : Summable zeroNoiseSinglePowerSeq := by
  refine ⟨2, ?_⟩
  rw [hasSum_iff_tendsto_nat_of_nonneg zeroNoiseSinglePowerSeq_nonneg]
  have hsum : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.range n, zeroNoiseSinglePowerSeq i = 2 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Finset.sum_range_succ']
    simp [zeroNoiseSinglePowerSeq]
  exact tendsto_const_nhds.congr'
    ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ (hsum n hn).symm)

/-- Total sum of `zeroNoiseSinglePowerSeq` equals `2`. -/
theorem tsum_zeroNoiseSinglePowerSeq : ∑' q, zeroNoiseSinglePowerSeq q = 2 := by
  have h : HasSum zeroNoiseSinglePowerSeq 2 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg zeroNoiseSinglePowerSeq_nonneg]
    have hsum : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.range n, zeroNoiseSinglePowerSeq i = 2 := by
      intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Finset.sum_range_succ']
      simp [zeroNoiseSinglePowerSeq]
    exact tendsto_const_nhds.congr'
      ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ (hsum n hn).symm)
  exact h.tsum_eq

/-- At `W = 0`, `zeroNoiseSinglePowerSeq` satisfies `a 0 > a 1` while the denominator
`∑_{q ≠ 0} a q + 0` vanishes (so `seqSinr a 0 0 = 2 / 0 = 0 = seqSinr a 0 1` under Lean's
totalized division), illustrating why Lemma 1 requires positive denominators (`0 < W` or at least
two positive-power base stations). -/
theorem not_seqSinr_gt_iff_gt_at_zero_noise :
    ¬ (seqSinr zeroNoiseSinglePowerSeq 0 0 >
        seqSinr zeroNoiseSinglePowerSeq 0 1 ↔
        zeroNoiseSinglePowerSeq 0 > zeroNoiseSinglePowerSeq 1) := by
  have h0 : zeroNoiseSinglePowerSeq 0 = 2 := by simp [zeroNoiseSinglePowerSeq]
  have h1 : zeroNoiseSinglePowerSeq 1 = 0 := by simp [zeroNoiseSinglePowerSeq]
  have hs0 : seqSinr zeroNoiseSinglePowerSeq 0 0 = 0 := by
    simp [seqSinr_def, tsum_zeroNoiseSinglePowerSeq, h0]
  have hs1 : seqSinr zeroNoiseSinglePowerSeq 0 1 = 0 := by
    simp [seqSinr_def, tsum_zeroNoiseSinglePowerSeq, h1]
  rw [hs0, hs1, h0, h1]
  norm_num

end Papers.arxiv_1702_04936
