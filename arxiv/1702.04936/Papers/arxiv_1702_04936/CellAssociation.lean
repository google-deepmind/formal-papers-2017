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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Path Loss Model and Cell Association Scheme

Formalizes the downlink path-loss power model, the signal-to-interference-plus-noise ratio (SINR),
and the cell association equivalence between maximum SINR and strongest received signal power for
dense small cell networks with non-line-of-sight (NLOS) and line-of-sight (LOS) transmissions.

## Main declarations

- `Papers.arxiv_1702_04936.pathLossGain`, `Papers.arxiv_1702_04936.linkReceivedPower`:
  NLOS and LOS path-loss received power equations.
- `Papers.arxiv_1702_04936.seqSinr`: SINR of a tagged link in a countable or finite power family.
- `Papers.arxiv_1702_04936.seqSinr_gt_iff_gt`: equivalence between strict SINR inequality and
  strict received signal power inequality for nonnegative summable power families with positive
  noise power.
- `Papers.arxiv_1702_04936.isMaxSinr_iff_isMaxPower`: equivalence between maximum-SINR cell
  association and strongest-received-power cell association.

## Source correspondence

- `Draft_ICC2017_v4.tex` (`arXiv:1702.04936v1`):
  - Section II-A (Eqs. (2)–(6)): `pathLossGain`, `linkReceivedPower`, `seqSinr`.
  - Section II-B (Lemma 1, Eqs. (7)–(8)): `seqSinr_gt_iff_gt`, `seqSinr_gt_iff_gt_of_pos_denom`,
    `isMaxSinr_iff_isMaxPower`.

## Formalization notes

- Lemma 1 is formalized with explicit summability (`Summable a`) and positive-denominator
  (`0 < W` in `seqSinr_gt_iff_gt`, or positive interference-plus-noise denominators and total power
  in `seqSinr_gt_iff_gt_of_pos_denom`) hypotheses; see `Papers/arxiv-1702.04936/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_1702_04936

/-- Received signal power `B * r ^ (-α)` from a base station at Euclidean distance `r` with
path-loss constant `B` and path-loss exponent `α`. -/
@[expose] def pathLossGain (B α r : ℝ) : ℝ :=
  B * r ^ (-α)

/-- Defining equation for `pathLossGain`. -/
theorem pathLossGain_def (B α r : ℝ) : pathLossGain B α r = B * r ^ (-α) :=
  rfl

/-- Positivity of `pathLossGain` for positive constant `B` and positive distance `r`. -/
theorem pathLossGain_pos {B α r : ℝ} (hB : 0 < B) (hr : 0 < r) : 0 < pathLossGain B α r :=
  mul_pos hB (Real.rpow_pos_of_pos hr (-α))

/-- Nonnegativity of `pathLossGain` for nonnegative constant `B` and nonnegative distance `r`. -/
theorem pathLossGain_nonneg {B α r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) : 0 ≤ pathLossGain B α r :=
  mul_nonneg hB (Real.rpow_nonneg hr (-α))

/-- Downlink received power `P_i(R_i)` from a base station at distance `r` under indicator
`isNL` (`true` for NLOS transmission, `false` for LOS transmission). -/
@[expose] def linkReceivedPower (B_NL α_NL h_NL B_L α_L h_L : ℝ) (isNL : Bool) (r : ℝ) : ℝ :=
  if isNL then h_NL * pathLossGain B_NL α_NL r else h_L * pathLossGain B_L α_L r

/-- Defining equation for `linkReceivedPower`. -/
theorem linkReceivedPower_def (B_NL α_NL h_NL B_L α_L h_L : ℝ) (isNL : Bool) (r : ℝ) :
    linkReceivedPower B_NL α_NL h_NL B_L α_L h_L isNL r =
      if isNL then h_NL * pathLossGain B_NL α_NL r else h_L * pathLossGain B_L α_L r :=
  rfl

/-- Evaluation of `linkReceivedPower` on a NLOS link (`isNL = true`). -/
@[simp]
theorem linkReceivedPower_true (B_NL α_NL h_NL B_L α_L h_L r : ℝ) :
    linkReceivedPower B_NL α_NL h_NL B_L α_L h_L true r = h_NL * pathLossGain B_NL α_NL r :=
  rfl

/-- Evaluation of `linkReceivedPower` on a LOS link (`isNL = false`). -/
@[simp]
theorem linkReceivedPower_false (B_NL α_NL h_NL B_L α_L h_L r : ℝ) :
    linkReceivedPower B_NL α_NL h_NL B_L α_L h_L false r = h_L * pathLossGain B_L α_L r :=
  rfl

/-- Signal-to-interference-plus-noise ratio `a m / (∑_{q ≠ m} a q + W)` for a summable family of
received signal powers `a : ι → ℝ` and additive noise power `W`. -/
@[expose] def seqSinr {ι : Type*} (a : ι → ℝ) (W : ℝ) (m : ι) : ℝ :=
  a m / ((∑' q, a q) - a m + W)

/-- Defining equation for `seqSinr`. -/
theorem seqSinr_def {ι : Type*} (a : ι → ℝ) (W : ℝ) (m : ι) :
    seqSinr a W m = a m / ((∑' q, a q) - a m + W) :=
  rfl

private theorem le_tsum_of_nonneg {ι : Type*} {a : ι → ℝ}
    (ha : ∀ q, 0 ≤ a q) (hsum : Summable a) (m : ι) :
    a m ≤ ∑' q, a q :=
  hsum.le_tsum m (fun q _ ↦ ha q)

/-- Equivalence between strict SINR inequality and strict received signal power inequality when
both interference-plus-noise denominators are strictly positive. -/
theorem seqSinr_gt_iff_gt_of_pos_denom {ι : Type*} {a : ι → ℝ} {W : ℝ} {m n : ι}
    (hm_denom : 0 < (∑' q, a q) - a m + W)
    (hn_denom : 0 < (∑' q, a q) - a n + W)
    (hS : 0 < (∑' q, a q) + W) :
    seqSinr a W m > seqSinr a W n ↔ a m > a n := by
  simp only [seqSinr_def, gt_iff_lt]
  rw [div_lt_div_iff₀ hn_denom hm_denom]
  have halg :
      a n * ((∑' q, a q) - a m + W) < a m * ((∑' q, a q) - a n + W) ↔
        a n * ((∑' q, a q) + W) < a m * ((∑' q, a q) + W) := by
    constructor <;> intro h <;> linarith
  rw [halg, mul_lt_mul_iff_left₀ hS]

/-- Equivalence between strict SINR inequality and strict received signal power inequality for any
nonnegative summable family `a : ι → ℝ` and strictly positive noise power `W > 0`. -/
theorem seqSinr_gt_iff_gt {ι : Type*} {a : ι → ℝ} {W : ℝ}
    (ha : ∀ q, 0 ≤ a q) (hsum : Summable a) (hW : 0 < W) (m n : ι) :
    seqSinr a W m > seqSinr a W n ↔ a m > a n := by
  have hm_le : a m ≤ ∑' q, a q := le_tsum_of_nonneg ha hsum m
  have hn_le : a n ≤ ∑' q, a q := le_tsum_of_nonneg ha hsum n
  have hS_nonneg : 0 ≤ ∑' q, a q := le_trans (ha m) hm_le
  exact seqSinr_gt_iff_gt_of_pos_denom (by linarith) (by linarith) (by linarith)

/-- Equivalence between maximum-SINR cell association and strongest-received-power cell
association for any nonnegative summable power family `a : ι → ℝ` with `W > 0`. -/
theorem isMaxSinr_iff_isMaxPower {ι : Type*} {a : ι → ℝ} {W : ℝ}
    (ha : ∀ q, 0 ≤ a q) (hsum : Summable a) (hW : 0 < W) (m : ι) :
    (∀ n, seqSinr a W n ≤ seqSinr a W m) ↔ (∀ n, a n ≤ a m) := by
  constructor
  · intro h n
    by_contra hlt
    push Not at hlt
    have hsinr : seqSinr a W n > seqSinr a W m := (seqSinr_gt_iff_gt ha hsum hW n m).2 hlt
    linarith [h n]
  · intro h n
    by_contra hlt
    push Not at hlt
    have hp : a n > a m := (seqSinr_gt_iff_gt ha hsum hW n m).1 hlt
    linarith [h n]

end Papers.arxiv_1702_04936
