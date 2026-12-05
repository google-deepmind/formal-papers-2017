module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Sheikh, Alexandre Graell i Amat,
   Gianluigi Liva, "Achievable Information Rates for Coded Modulation with Hard Decision
   Decoding for Coherent Fiber-Optic Systems", arXiv:1705.07011 (v1),
   https://arxiv.org/abs/1705.07011, DOI: https://doi.org/10.1109/JLT.2017.2766978. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1705_07011.SymbolWiseAIR

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Jensen
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Achievable Information Rates with Bit-Wise Decoding

This module formalizes Section IV (lines 320–354) and realizable bit-wise vs. symbol-wise HDD
rate comparisons from `arXiv:1705.07011v1`:

1. **$m$-Bit Constellation Labelings and Induced Bit-Level Error Probabilities
   (`inducedBitErrorProb`, `avgBitErrorProb`)**: marginal bit error probabilities
   $\epsilon_i = \Pr\{\hat{B}_i \neq B_i\}$ induced by a symbol-level DMC
   `W : InformationTheory.DiscreteChannel X X` under an $m$-bit labeling
   `label : X ≃ (Fin m → Bool)`, the average bit error probability
   $\bar{\epsilon} = \frac{1}{m}\sum_{i=1}^m \epsilon_i$, the universal two-sided relation
   $\bar{\epsilon} \le \delta \le m \bar{\epsilon}$ connecting symbol and bit error probabilities,
   and the exact formula $\epsilon_i = \frac{2^{m-1}}{2^m - 1} p$ on the $2^m$-ary symmetric
   channel.
2. **Parallel Independent Binary Symmetric Channel Model (`parallelBSCChannel`, Section IV
   unnumbered displays, lines 329–340)**:
   the $m$-bit product channel
   $P_{\hat{\mathbf{B}}|\mathbf{B}}(\hat{\mathbf{b}} \mid \mathbf{b}) =
   \prod_{i=1}^m P_{\hat{B}_i|B_i}(\hat{b}_i \mid b_i)$ of $m$ parallel independent BSCs with
   crossover probabilities $\epsilon_1, \ldots, \epsilon_m$, together with its recovered marginal
   bit error probabilities `inducedBitErrorProb_parallelBSCChannel`.
3. **Bit-Wise Hard-Detection Channel-Aware Decoding GMI (`gmiHdChaDBW`, Section IV unnumbered
   display, lines 325–327)**:
   $$I_{\mathsf{HdChaD-BW}}^{\mathsf{gmi}} = m - \sum_{i=1}^m h_{\mathrm{b}}(\epsilon_i)$$
   and its identity both with the sum of single-letter bit-level mutual informations and with
   `InformationTheory.channelMutualInfo` of `parallelBSCChannel` under uniform input.
4. **Bit-Wise Standard Hard Decision Decoding Metric and GMI (`bitWiseHDDMetric`,
   `blockBitWiseHDDMetric`, `gmiHDDBW`, Section IV unnumbered displays, lines 347–353)**:
   * Exact equivalence between maximizing the bit-wise mismatched metric `blockBitWiseHDDMetric`
     and minimum Hamming distance decoding over any binary code if and only if
     $0 < \epsilon_{\mathrm{m}} < 1/2$.
   * $I_{\mathsf{HDD-BW}}^{\mathsf{gmi}} = m \left[1 - h_{\mathrm{b}}(\bar{\epsilon})\right]$,
     its derivation as the supremum over $s > 0$ of `gmiHDDBWObjective`, identification at $s = 1$
     with `InformationTheory.mismatchedMutualInfo`, and the **Jensen concavity theorem**
     (`gmiHDDBW_le_gmiHdChaDBW`, `gmiHDDBW_eq_gmiHdChaDBW_iff`):
     $$I_{\mathsf{HDD-BW}}^{\mathsf{gmi}} \le I_{\mathsf{HdChaD-BW}}^{\mathsf{gmi}}.$$
5. **Bit-Wise vs. Symbol-Wise Hard Decision Decoding Comparison (`gmiHDDBW_sub_gmiHDDSWClosedForm`,
   `gmiHDDSWClosedForm_lt_gmiHDDBW_iff`)**: exact difference formula and realizable threshold
   criteria respecting $\delta \le m \bar{\epsilon}$ (for concrete AWGN Gray-labeled $16$/$64$/
   $256$-QAM witnesses, see `Papers.arxiv_1705_07011.QAMGrayComparison`).

## Main declarations

* `Papers.arxiv_1705_07011.card_eq_two_pow_of_bitLabeling`,
  `Papers.arxiv_1705_07011.inducedBitErrorProb`,
  `Papers.arxiv_1705_07011.avgBitErrorProb`,
  `Papers.arxiv_1705_07011.avgBitErrorProb_inducedBitErrorProb_le_symbolErrorProb`,
  `Papers.arxiv_1705_07011.symbolErrorProb_le_mul_avgBitErrorProb_inducedBitErrorProb`,
  `Papers.arxiv_1705_07011.inducedBitErrorProb_qarySymmetricChannel`.
* `Papers.arxiv_1705_07011.parallelBSCChannel`,
  `Papers.arxiv_1705_07011.toReal_parallelBSCChannel_apply`,
  `Papers.arxiv_1705_07011.inducedBitErrorProb_parallelBSCChannel`,
  `Papers.arxiv_1705_07011.gmiHdChaDBW`,
  `Papers.arxiv_1705_07011.gmiHdChaDBW_eq_sum_channelMutualInfo`,
  `Papers.arxiv_1705_07011.gmiHdChaDBW_eq_channelMutualInfo_parallelBSCChannel`.
* `Papers.arxiv_1705_07011.bitWiseHDDMetric`,
  `Papers.arxiv_1705_07011.blockBitWiseHDDMetric`,
  `Papers.arxiv_1705_07011.isMaxBlockBitWiseHDDMetric_iff_isMinHammingDecoder_iff`,
  `Papers.arxiv_1705_07011.gmiHDDBW`, `Papers.arxiv_1705_07011.gmiHDDBWObjective`,
  `Papers.arxiv_1705_07011.gmiHDDBWObjective_one_eq_mismatchedMutualInfo`,
  `Papers.arxiv_1705_07011.gmiHDDBWObjective_le_gmiHDDBW`,
  `Papers.arxiv_1705_07011.isGreatest_gmiHDDBWObjective_self`,
  `Papers.arxiv_1705_07011.gmiHDDBW_le_gmiHdChaDBW`,
  `Papers.arxiv_1705_07011.gmiHDDBW_lt_gmiHdChaDBW_of_ne`,
  `Papers.arxiv_1705_07011.gmiHDDBW_eq_gmiHdChaDBW_iff`.
* `Papers.arxiv_1705_07011.gmiHDDBW_sub_gmiHDDSWClosedForm`,
  `Papers.arxiv_1705_07011.gmiHDDSWClosedForm_lt_gmiHDDBW_iff`,
  `Papers.arxiv_1705_07011.gmiHDDSWClosedForm_two_pow_half_lt_gmiHDDBW_of_le_one_tenth`,
  `Papers.arxiv_1705_07011.gmiHDDSWClosedForm_sixteen_lt_gmiHDDBW_of_le_one_eighth`.

## Source correspondence

Corresponds to Section IV (lines 320–354; all displays unnumbered under
`\mathtoolsset{showonlyrefs}`) of `CMH_finalversion_v02_arxive.tex` (`arXiv:1705.07011v1`):
* Section IV, lines 322–323: `inducedBitErrorProb`.
* Section IV, unnumbered HdChaD-BW GMI display (lines 325–327): `gmiHdChaDBW`,
  `gmiHdChaDBW_eq_sum_channelMutualInfo`, `gmiHdChaDBW_eq_channelMutualInfo_parallelBSCChannel`.
* Section IV, unnumbered parallel-BSC displays (lines 329–340): `parallelBSCChannel`,
  `toReal_parallelBSCChannel_apply`, `inducedBitErrorProb_parallelBSCChannel`.
* Section IV, unnumbered HDD-BW GMI and average BER displays (lines 347–353): `bitWiseHDDMetric`,
  `blockBitWiseHDDMetric`, `isMaxBlockBitWiseHDDMetric_iff_isMinHammingDecoder_iff`,
  `avgBitErrorProb`, `gmiHDDBW`, `gmiHDDBWObjective`,
  `gmiHDDBWObjective_one_eq_mismatchedMutualInfo`, `isGreatest_gmiHDDBWObjective_self`,
  `gmiHDDBW_le_gmiHdChaDBW`, `gmiHDDBW_eq_gmiHdChaDBW_iff`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset Set

namespace Papers.arxiv_1705_07011

/-! ### 1. $m$-Bit Labelings and Induced Bit-Level Error Probabilities -/

section BitErrorProbabilities

variable {X : Type*} [Fintype X] {m : ℕ}

/-- If a symbol alphabet `X` admits an $m$-bit labeling `label : X ≃ (Fin m → Bool)`, then
`Fintype.card X = 2 ^ m` ($m = \log_2 M$). -/
theorem card_eq_two_pow_of_bitLabeling (label : X ≃ (Fin m → Bool)) :
    Fintype.card X = 2 ^ m := by
  rw [Fintype.card_congr label, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Bit-level error probability $\epsilon_i = \Pr\{\hat{B}_i \neq B_i\}$ on the $i$-th bit position
(`i : Fin m`) induced by a symbol-level DMC `W : InformationTheory.DiscreteChannel X X` under
uniform input and an $m$-bit labeling `label : X ≃ (Fin m → Bool)`. -/
def inducedBitErrorProb (W : InformationTheory.DiscreteChannel X X)
    (label : X ≃ (Fin m → Bool)) (i : Fin m) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ *
    ∑ x : X, ∑ xHat ∈ Finset.univ.filter (fun xHat : X ↦ label xHat i ≠ label x i),
      (W x xHat).toReal

/-- Definitional unfolding of `inducedBitErrorProb`. -/
theorem inducedBitErrorProb_def (W : InformationTheory.DiscreteChannel X X)
    (label : X ≃ (Fin m → Bool)) (i : Fin m) :
    inducedBitErrorProb W label i =
      (Fintype.card X : ℝ)⁻¹ *
        ∑ x : X, ∑ xHat ∈ Finset.univ.filter (fun xHat : X ↦ label xHat i ≠ label x i),
          (W x xHat).toReal :=
  rfl

/-- Nonnegativity of `inducedBitErrorProb W label i`. -/
theorem inducedBitErrorProb_nonneg (W : InformationTheory.DiscreteChannel X X)
    (label : X ≃ (Fin m → Bool)) (i : Fin m) :
    0 ≤ inducedBitErrorProb W label i :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

/-- Each bit error probability $\epsilon_i = \Pr\{\hat{B}_i \neq B_i\}$ is bounded above by the
symbol error probability $\delta = \Pr\{\hat{X} \neq X\}$. -/
theorem inducedBitErrorProb_le_symbolErrorProb
    (W : InformationTheory.DiscreteChannel X X) (label : X ≃ (Fin m → Bool)) (i : Fin m) :
    inducedBitErrorProb W label i ≤ symbolErrorProb W := by
  classical
  have _ : Nonempty X := ⟨label.symm fun _ ↦ false⟩
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrow : ∀ x : X,
      (∑ xHat ∈ Finset.univ.filter (fun xHat : X ↦ label xHat i ≠ label x i),
        (W x xHat).toReal) ≤ 1 - (W x x).toReal := fun x ↦ by
    have hsub : Finset.univ.filter (fun xHat : X ↦ label xHat i ≠ label x i) ⊆
        Finset.univ.erase x := fun xHat hxHat ↦ by
      rw [Finset.mem_filter] at hxHat
      exact Finset.mem_erase.mpr ⟨fun h ↦ hxHat.2 (by rw [h]), Finset.mem_univ xHat⟩
    have h1 := PMF.sum_toReal_eq_one (W x)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)] at h1
    calc ∑ xHat ∈ Finset.univ.filter (fun xHat : X ↦ label xHat i ≠ label x i),
          (W x xHat).toReal
        ≤ ∑ xHat ∈ Finset.univ.erase x, (W x xHat).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg
      _ = 1 - (W x x).toReal := by linarith
  rw [inducedBitErrorProb_def, symbolErrorProb_def]
  calc (Fintype.card X : ℝ)⁻¹ *
        ∑ x : X, ∑ xHat ∈ Finset.univ.filter (fun xHat : X ↦ label xHat i ≠ label x i),
          (W x xHat).toReal
      ≤ (Fintype.card X : ℝ)⁻¹ * ∑ x : X, (1 - (W x x).toReal) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hrow x)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = 1 - (Fintype.card X : ℝ)⁻¹ * ∑ x : X, (W x x).toReal := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          mul_sub, inv_mul_cancel₀ hcard]

/-- Each bit error probability `inducedBitErrorProb W label i` is at most `1`. -/
theorem inducedBitErrorProb_le_one (W : InformationTheory.DiscreteChannel X X)
    (label : X ≃ (Fin m → Bool)) (i : Fin m) :
    inducedBitErrorProb W label i ≤ 1 :=
  (inducedBitErrorProb_le_symbolErrorProb W label i).trans (symbolErrorProb_le_one W)

/-- Union bound relating symbol error probability and bit error probabilities:
$\delta \le \sum_{i=1}^m \epsilon_i$. -/
theorem symbolErrorProb_le_sum_inducedBitErrorProb
    (W : InformationTheory.DiscreteChannel X X) (label : X ≃ (Fin m → Bool)) :
    symbolErrorProb W ≤ ∑ i : Fin m, inducedBitErrorProb W label i := by
  classical
  have _ : Nonempty X := ⟨label.symm fun _ ↦ false⟩
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrow : ∀ x : X,
      1 - (W x x).toReal ≤
        ∑ xHat : X, ∑ i : Fin m,
          if label xHat i ≠ label x i then (W x xHat).toReal else 0 := fun x ↦ by
    have h1 := PMF.sum_toReal_eq_one (W x)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)] at h1
    have hoff : 1 - (W x x).toReal = ∑ xHat ∈ Finset.univ.erase x, (W x xHat).toReal := by
      linarith
    rw [hoff]
    calc ∑ xHat ∈ Finset.univ.erase x, (W x xHat).toReal
        ≤ ∑ xHat ∈ Finset.univ.erase x,
            ∑ i : Fin m, if label xHat i ≠ label x i then (W x xHat).toReal else 0 := by
          refine Finset.sum_le_sum fun xHat hxHat ↦ ?_
          have hne : label xHat ≠ label x :=
            label.injective.ne (Finset.ne_of_mem_erase hxHat)
          obtain ⟨i₀, hi₀⟩ : ∃ i : Fin m, label xHat i ≠ label x i := by
            by_contra! hall
            exact hne (funext hall)
          calc (W x xHat).toReal
              = if label xHat i₀ ≠ label x i₀ then (W x xHat).toReal else 0 := by
                rw [ite_eq_left hi₀]
            _ ≤ ∑ i : Fin m, if label xHat i ≠ label x i then (W x xHat).toReal else 0 :=
                Finset.single_le_sum
                  (f := fun i : Fin m ↦ if label xHat i ≠ label x i then (W x xHat).toReal else 0)
                  (fun i _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
                  (Finset.mem_univ i₀)
      _ ≤ ∑ xHat : X,
            ∑ i : Fin m, if label xHat i ≠ label x i then (W x xHat).toReal else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hrew :
      (∑ x : X, ∑ i : Fin m,
        ∑ xHat ∈ Finset.univ.filter (fun xHat : X ↦ label xHat i ≠ label x i),
          (W x xHat).toReal) =
        ∑ x : X, ∑ xHat : X, ∑ i : Fin m,
          if label xHat i ≠ label x i then (W x xHat).toReal else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  simp_rw [inducedBitErrorProb_def, ← Finset.mul_sum]
  rw [Finset.sum_comm, hrew]
  have hsym : symbolErrorProb W = (Fintype.card X : ℝ)⁻¹ * ∑ x : X, (1 - (W x x).toReal) := by
    rw [symbolErrorProb_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hcard]
  rw [hsym]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hrow x)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Average bit error probability $\bar{\epsilon} = \frac{1}{m} \sum_{i=1}^m \epsilon_i$ across the
$m$ bit levels (Section IV, line 352). -/
def avgBitErrorProb (m : ℕ) (ε : Fin m → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, ε i

/-- Definitional unfolding of `avgBitErrorProb`. -/
theorem avgBitErrorProb_def (m : ℕ) (ε : Fin m → ℝ) :
    avgBitErrorProb m ε = (m : ℝ)⁻¹ * ∑ i : Fin m, ε i :=
  rfl

/-- If every bit level has constant error probability $c$, then `avgBitErrorProb m (fun _ ↦ c) = c`
for `1 ≤ m`. -/
@[simp]
theorem avgBitErrorProb_const {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    avgBitErrorProb m (fun _ ↦ c) = c := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [avgBitErrorProb_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hm_ne]

/-- Nonnegativity of `avgBitErrorProb m ε` when each `ε i ≥ 0`. -/
theorem avgBitErrorProb_nonneg {m : ℕ} {ε : Fin m → ℝ} (hε0 : ∀ i, 0 ≤ ε i) :
    0 ≤ avgBitErrorProb m ε :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ hε0 i)

/-- Upper bound `avgBitErrorProb m ε ≤ 1` when `1 ≤ m` and each `ε i ≤ 1`. -/
theorem avgBitErrorProb_le_one {m : ℕ} (hm : 1 ≤ m) {ε : Fin m → ℝ} (hε1 : ∀ i, ε i ≤ 1) :
    avgBitErrorProb m ε ≤ 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [avgBitErrorProb_def]
  calc (m : ℝ)⁻¹ * ∑ i : Fin m, ε i
      ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hε1 i) (inv_nonneg.mpr hm_pos.le)
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ hm_pos.ne']

/-- Membership `avgBitErrorProb m ε ∈ Set.Icc 0 1` when `1 ≤ m` and `∀ i, ε i ∈ Set.Icc 0 1`. -/
theorem avgBitErrorProb_mem_Icc {m : ℕ} (hm : 1 ≤ m) {ε : Fin m → ℝ}
    (hε : ∀ i, ε i ∈ Set.Icc (0 : ℝ) 1) :
    avgBitErrorProb m ε ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨avgBitErrorProb_nonneg fun i ↦ (hε i).1, avgBitErrorProb_le_one hm fun i ↦ (hε i).2⟩

/-- For any symbol-level DMC `W` and $m$-bit labeling `label` (`1 ≤ m`), the average bit error
probability satisfies $\bar{\epsilon} \le \delta$. -/
theorem avgBitErrorProb_inducedBitErrorProb_le_symbolErrorProb {m : ℕ}
    (hm : 1 ≤ m) (W : InformationTheory.DiscreteChannel X X) (label : X ≃ (Fin m → Bool)) :
    avgBitErrorProb m (inducedBitErrorProb W label) ≤ symbolErrorProb W := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [avgBitErrorProb_def]
  calc (m : ℝ)⁻¹ * ∑ i : Fin m, inducedBitErrorProb W label i
      ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, symbolErrorProb W :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ inducedBitErrorProb_le_symbolErrorProb W label i)
          (inv_nonneg.mpr hm_pos.le)
    _ = symbolErrorProb W := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hm_pos.ne']

/-- For any symbol-level DMC `W` and $m$-bit labeling `label` (`1 ≤ m`), the symbol error
probability satisfies $\delta \le m \bar{\epsilon}$. -/
theorem symbolErrorProb_le_mul_avgBitErrorProb_inducedBitErrorProb {m : ℕ}
    (hm : 1 ≤ m) (W : InformationTheory.DiscreteChannel X X) (label : X ≃ (Fin m → Bool)) :
    symbolErrorProb W ≤ (m : ℝ) * avgBitErrorProb m (inducedBitErrorProb W label) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [avgBitErrorProb_def, mul_inv_cancel_left₀ hm_ne]
  exact symbolErrorProb_le_sum_inducedBitErrorProb W label

private lemma card_filter_bit_ne (label : X ≃ (Fin m → Bool)) (x : X) (i : Fin m) :
    (Finset.univ.filter fun xHat : X ↦ label xHat i ≠ label x i).card = 2 ^ (m - 1) := by
  have hm : 1 ≤ m := Fin.pos i
  let flipBits : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun b ↦ Function.update b i (!b i)
      invFun := fun b ↦ Function.update b i (!b i)
      left_inv := fun b ↦ by ext j; by_cases hji : j = i <;> simp [hji]
      right_inv := fun b ↦ by ext j; by_cases hji : j = i <;> simp [hji] }
  let flip : X ≃ X := label.trans (flipBits.trans label.symm)
  have hflip_i : ∀ y : X, label (flip y) i = !(label y i) := fun y ↦ by
    dsimp [flip, flipBits]
    rw [label.apply_symm_apply, Function.update_self]
  let S_ne := Finset.univ.filter fun xHat : X ↦ label xHat i ≠ label x i
  let S_eq := Finset.univ.filter fun xHat : X ↦ ¬ label xHat i ≠ label x i
  have hbij : S_ne.card = S_eq.card := by
    refine Finset.card_bij (fun y _ ↦ flip y) ?_ (fun _ _ _ _ h ↦ flip.injective h) ?_
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      rw [hflip_i, not_ne_iff]
      cases h1 : label y i <;> cases h2 : label x i <;> simp_all
    · intro z hz
      rw [Finset.mem_filter, not_ne_iff] at hz
      refine ⟨flip.symm z, ?_, flip.apply_symm_apply z⟩
      rw [Finset.mem_filter]
      have h := hflip_i (flip.symm z)
      rw [flip.apply_symm_apply, hz.2] at h
      exact ⟨Finset.mem_univ _, by intro heq; rw [heq] at h; cases label x i <;> simp at h⟩
  have hpart : S_ne.card + S_eq.card = (Finset.univ : Finset X).card :=
    Finset.card_filter_add_card_filter_not (fun xHat : X ↦ label xHat i ≠ label x i)
  have hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_two]
  rw [Finset.card_univ, card_eq_two_pow_of_bitLabeling label, ← hbij, hpow] at hpart
  change S_ne.card = 2 ^ (m - 1)
  omega

/-- On the $2^m$-ary symmetric channel `qarySymmetricChannel X p hp0 hp1 hq` with any $m$-bit
labeling `label : X ≃ (Fin m → Bool)`, every bit level `i : Fin m` has exact bit error probability
$$\epsilon_i = \frac{2^{m - 1}}{2^m - 1} p.$$ -/
theorem inducedBitErrorProb_qarySymmetricChannel [DecidableEq X] (label : X ≃ (Fin m → Bool))
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 2 ≤ Fintype.card X) (i : Fin m) :
    inducedBitErrorProb (qarySymmetricChannel X p hp0 hp1 hq) label i =
      ((2 : ℝ) ^ (m - 1) / ((2 : ℝ) ^ m - 1)) * p := by
  have hm : 1 ≤ m := Fin.pos i
  have hcard : Fintype.card X = 2 ^ m := card_eq_two_pow_of_bitLabeling label
  have hcard_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq1_cast : ((Fintype.card X - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m - 1 := by
    rw [hcard, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [inducedBitErrorProb_def]
  have hrow : ∀ x : X,
      (∑ xHat ∈ Finset.univ.filter (fun xHat : X ↦ label xHat i ≠ label x i),
        (qarySymmetricChannel X p hp0 hp1 hq x xHat).toReal) =
        (2 : ℝ) ^ (m - 1) * (p / ((2 : ℝ) ^ m - 1)) := fun x ↦ by
    have hcongr :
        (∑ xHat ∈ Finset.univ.filter (fun xHat : X ↦ label xHat i ≠ label x i),
          (qarySymmetricChannel X p hp0 hp1 hq x xHat).toReal) =
          ∑ _xHat ∈ Finset.univ.filter (fun xHat : X ↦ label xHat i ≠ label x i),
            p / ((2 : ℝ) ^ m - 1) :=
      Finset.sum_congr rfl fun xHat hxHat ↦ by
        have hne : xHat ≠ x := fun h ↦ (Finset.mem_filter.mp hxHat).2 (by rw [h])
        rw [toReal_qarySymmetricChannel_apply_ne X p hp0 hp1 hq hne, hq1_cast]
    rw [hcongr, Finset.sum_const, card_filter_bit_ne label x i, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ hcard_pos.ne']
  ring

end BitErrorProbabilities

/-! ### 2. Parallel Independent BSC Model and Bit-Wise HdChaD GMI (Section IV) -/

section ParallelBSCAndHdChaDBW

/-- Product channel $P_{\hat{\mathbf{B}}|\mathbf{B}}(\hat{\mathbf{b}} \mid \mathbf{b}) =
\prod_{i=1}^m P_{\hat{B}_i|B_i}(\hat{b}_i \mid b_i)$ of $m$ parallel independent binary symmetric
channels with bit-level error probabilities $\epsilon_i \in [0, 1]$ (Section IV, unnumbered
parallel-BSC displays, lines 329–340). -/
def parallelBSCChannel (m : ℕ) (ε : Fin m → ℝ) (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) :
    InformationTheory.DiscreteChannel (Fin m → Bool) (Fin m → Bool) :=
  fun b ↦ PMF.pi fun i ↦ InformationTheory.binarySymmetricChannel (ε i) (hε0 i) (hε1 i) (b i)

/-- Definitional unfolding of `parallelBSCChannel`. -/
theorem parallelBSCChannel_def (m : ℕ) (ε : Fin m → ℝ) (hε0 : ∀ i, 0 ≤ ε i)
    (hε1 : ∀ i, ε i ≤ 1) (b : Fin m → Bool) :
    parallelBSCChannel m ε hε0 hε1 b =
      PMF.pi fun i ↦ InformationTheory.binarySymmetricChannel (ε i) (hε0 i) (hε1 i) (b i) :=
  rfl

/-- Pointwise transition probability of `parallelBSCChannel` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem parallelBSCChannel_apply (m : ℕ) (ε : Fin m → ℝ) (hε0 : ∀ i, 0 ≤ ε i)
    (hε1 : ∀ i, ε i ≤ 1) (b bHat : Fin m → Bool) :
    parallelBSCChannel m ε hε0 hε1 b bHat =
      ∏ i : Fin m, ENNReal.ofReal (if bHat i = b i then 1 - ε i else ε i) := by
  rw [parallelBSCChannel_def, PMF.pi_apply]
  rfl

/-- Real-valued transition probability of `parallelBSCChannel` matching the Section IV unnumbered
parallel-BSC transition displays (lines 329–340):
$$P_{\hat{\mathbf{B}}|\mathbf{B}}(\hat{\mathbf{b}} \mid \mathbf{b}) =
  \prod_{i=1}^m \begin{cases} 1 - \epsilon_i & \text{if } \hat{b}_i = b_i, \\
  \epsilon_i & \text{otherwise}. \end{cases}$$ -/
theorem toReal_parallelBSCChannel_apply (m : ℕ) (ε : Fin m → ℝ) (hε0 : ∀ i, 0 ≤ ε i)
    (hε1 : ∀ i, ε i ≤ 1) (b bHat : Fin m → Bool) :
    (parallelBSCChannel m ε hε0 hε1 b bHat).toReal =
      ∏ i : Fin m, (if bHat i = b i then 1 - ε i else ε i) := by
  rw [parallelBSCChannel_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_ofReal]
  split_ifs
  · linarith [hε1 i]
  · exact hε0 i

/-- Generalized mutual information $I_{\mathsf{HdChaD-BW}}^{\mathsf{gmi}} = m - \sum_{i=1}^m
h_{\mathrm{b}}(\epsilon_i)$ for bit-wise hard-detection channel-aware decoding (Section IV,
unnumbered display, lines 325–327). -/
def gmiHdChaDBW (m : ℕ) (ε : Fin m → ℝ) : ℝ :=
  (m : ℝ) - ∑ i : Fin m, binaryEntropy2 (ε i)

/-- Definitional unfolding of `gmiHdChaDBW`. -/
theorem gmiHdChaDBW_def (m : ℕ) (ε : Fin m → ℝ) :
    gmiHdChaDBW m ε = (m : ℝ) - ∑ i : Fin m, binaryEntropy2 (ε i) :=
  rfl

/-- Bit-level additive expansion
$I_{\mathsf{HdChaD-BW}}^{\mathsf{gmi}} = \sum_{i=1}^m (1 - h_{\mathrm{b}}(\epsilon_i))$. -/
theorem gmiHdChaDBW_eq_sum_sub (m : ℕ) (ε : Fin m → ℝ) :
    gmiHdChaDBW m ε = ∑ i : Fin m, (1 - binaryEntropy2 (ε i)) := by
  rw [gmiHdChaDBW_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- `gmiHdChaDBW m ε` equals the sum of the mutual informations of the $m$ parallel bit-level BSCs
under uniform input `PMF.uniformFintype Bool`. -/
theorem gmiHdChaDBW_eq_sum_channelMutualInfo (m : ℕ) (ε : Fin m → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) :
    gmiHdChaDBW m ε =
      ∑ i : Fin m,
        InformationTheory.channelMutualInfo (PMF.uniformFintype Bool)
          (InformationTheory.binarySymmetricChannel (ε i) (hε0 i) (hε1 i)) := by
  rw [gmiHdChaDBW_eq_sum_sub]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [InformationTheory.channelMutualInfo_uniformFintype_binarySymmetricChannel (ε i)
    (hε0 i) (hε1 i), binaryEntropy2_eq_qaryEntropyBase]

/-- Nonnegativity `0 ≤ gmiHdChaDBW m ε` when each `ε i ∈ [0, 1]`. -/
theorem gmiHdChaDBW_nonneg (m : ℕ) {ε : Fin m → ℝ}
    (hε : ∀ i, ε i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ gmiHdChaDBW m ε := by
  rw [gmiHdChaDBW_eq_sum_sub]
  refine Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr ?_
  exact binaryEntropy2_le_one (hε i).1 (hε i).2

/-- Upper bound `gmiHdChaDBW m ε ≤ m` when each `ε i ∈ [0, 1]`. -/
theorem gmiHdChaDBW_le (m : ℕ) {ε : Fin m → ℝ}
    (hε : ∀ i, ε i ∈ Set.Icc (0 : ℝ) 1) :
    gmiHdChaDBW m ε ≤ (m : ℝ) := by
  rw [gmiHdChaDBW_def]
  have hnn : 0 ≤ ∑ i : Fin m, binaryEntropy2 (ε i) :=
    Finset.sum_nonneg fun i _ ↦ binaryEntropy2_nonneg (hε i).1 (hε i).2
  linarith

private def boolPiSplitEquiv {m : ℕ} (i : Fin m) :
    (Fin m → Bool) ≃ Bool × ({j : Fin m // j ≠ i} → Bool) where
  toFun b := (b i, fun j ↦ b j.1)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  left_inv b := funext fun j ↦ by dsimp; split_ifs with h <;> simp [h]
  right_inv p := Prod.ext (by simp) (funext fun j ↦ by simp [j.2])

private lemma prod_boolPiSplitEquiv_symm {m : ℕ} (i : Fin m)
    (f : Fin m → Bool → ℝ) (c : Bool) (t : {j : Fin m // j ≠ i} → Bool) :
    (∏ j : Fin m, f j ((boolPiSplitEquiv i).symm (c, t) j)) =
      f i c * ∏ j : {j : Fin m // j ≠ i}, f j.1 (t j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simp [boolPiSplitEquiv]
  · refine Finset.prod_bij (fun j hj ↦ ⟨j, Finset.ne_of_mem_erase hj⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
      (fun j hj ↦ by simp [boolPiSplitEquiv, Finset.ne_of_mem_erase hj])

private lemma card_subtype_ne_fin {m : ℕ} (i : Fin m) :
    Fintype.card {j : Fin m // j ≠ i} = m - 1 := by
  have h : (Finset.univ : Finset {j : Fin m // j ≠ i}).card = (Finset.univ.erase i).card :=
    Finset.card_bij (fun b _ ↦ b.1)
      (fun b _ ↦ Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, Finset.ne_of_mem_erase hj⟩, Finset.mem_univ _, rfl⟩)
  rw [← Finset.card_univ, h, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]

private lemma parallelBSC_sum_split {m : ℕ} (g q : Fin m → Bool → Bool → ℝ)
    (hg_sum : ∀ j (x y : Bool), g j x y + g j x (!y) = 1)
    (hq_supp : ∀ j x y, g j x y ≠ 0 → q j x y ≠ 0) :
    ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Bool, ∑ bHat : Fin m → Bool,
      (∏ j : Fin m, g j (b j) (bHat j)) *
        Real.logb 2 (∏ j : Fin m, 2 * q j (b j) (bHat j)) =
    ∑ i : Fin m, (2 : ℝ)⁻¹ * ∑ c : Bool, ∑ cHat : Bool,
      g i c cHat * Real.logb 2 (2 * q i c cHat) := by
  have hterm : ∀ b bHat : Fin m → Bool,
      (∏ j : Fin m, g j (b j) (bHat j)) *
        Real.logb 2 (∏ j : Fin m, 2 * q j (b j) (bHat j)) =
      ∑ i : Fin m, (∏ j : Fin m, g j (b j) (bHat j)) * Real.logb 2 (2 * q i (b i) (bHat i)) := by
    intro b bHat
    by_cases h0 : ∃ j : Fin m, g j (b j) (bHat j) = 0
    · obtain ⟨j₀, hj₀⟩ := h0
      have hprod : (∏ j : Fin m, g j (b j) (bHat j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) hj₀
      simp [hprod]
    · push Not at h0
      rw [Real.logb_prod Finset.univ _ fun j _ ↦ mul_ne_zero (by norm_num) (hq_supp j _ _ (h0 j)),
        Finset.mul_sum]
  simp_rw [hterm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m → Bool)))
    (t := (Finset.univ : Finset (Fin m)))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hreidx :
      (∑ b : Fin m → Bool, ∑ bHat : Fin m → Bool,
        (∏ j : Fin m, g j (b j) (bHat j)) * Real.logb 2 (2 * q i (b i) (bHat i))) =
      ∑ p : Bool × ({j : Fin m // j ≠ i} → Bool), ∑ pHat : Bool × ({j : Fin m // j ≠ i} → Bool),
        (g i p.1 pHat.1 * Real.logb 2 (2 * q i p.1 pHat.1)) *
          ∏ j : {j : Fin m // j ≠ i}, g j.1 (p.2 j) (pHat.2 j) := by
    rw [← Equiv.sum_comp (boolPiSplitEquiv i).symm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Equiv.sum_comp (boolPiSplitEquiv i).symm]
    refine Finset.sum_congr rfl fun pHat _ ↦ ?_
    have hbi : ((boolPiSplitEquiv i).symm p) i = p.1 := by simp [boolPiSplitEquiv]
    have hbHi : ((boolPiSplitEquiv i).symm pHat) i = pHat.1 := by simp [boolPiSplitEquiv]
    rw [prod_boolPiSplitEquiv_symm i
      (fun j x ↦ g j x ((boolPiSplitEquiv i).symm pHat j))]
    have hprod_rhs :
        (∏ j : {j : Fin m // j ≠ i}, g j.1 (p.2 j) (((boolPiSplitEquiv i).symm pHat) j.1)) =
          ∏ j : {j : Fin m // j ≠ i}, g j.1 (p.2 j) (pHat.2 j) :=
      Finset.prod_congr rfl fun j _ ↦ by simp [boolPiSplitEquiv, j.2]
    simp_rw [hbi, hbHi, hprod_rhs]
    ring
  have htail :
      (∑ t : {j : Fin m // j ≠ i} → Bool, ∑ tHat : {j : Fin m // j ≠ i} → Bool,
        ∏ j : {j : Fin m // j ≠ i}, g j.1 (t j) (tHat j)) = (2 : ℝ) ^ (m - 1) := by
    calc (∑ t : {j : Fin m // j ≠ i} → Bool, ∑ tHat : {j : Fin m // j ≠ i} → Bool,
          ∏ j : {j : Fin m // j ≠ i}, g j.1 (t j) (tHat j))
        = ∑ t : {j : Fin m // j ≠ i} → Bool,
            ∏ j : {j : Fin m // j ≠ i}, ∑ y : Bool, g j.1 (t j) y :=
          Finset.sum_congr rfl fun t _ ↦ (Fintype.prod_sum fun j y ↦ g j.1 (t j) y).symm
      _ = ∑ _t : {j : Fin m // j ≠ i} → Bool, (1 : ℝ) :=
          Finset.sum_congr rfl fun t _ ↦ Finset.prod_eq_one fun j _ ↦ by
            simpa [Fintype.sum_bool] using hg_sum j.1 (t j) true
      _ = (2 : ℝ) ^ (m - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            card_subtype_ne_fin i, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [hreidx]
  have hfact :
      (∑ p : Bool × ({j : Fin m // j ≠ i} → Bool), ∑ pHat : Bool × ({j : Fin m // j ≠ i} → Bool),
        (g i p.1 pHat.1 * Real.logb 2 (2 * q i p.1 pHat.1)) *
          ∏ j : {j : Fin m // j ≠ i}, g j.1 (p.2 j) (pHat.2 j)) =
      (∑ c : Bool, ∑ cHat : Bool, g i c cHat * Real.logb 2 (2 * q i c cHat)) *
        (2 : ℝ) ^ (m - 1) := by
    simp only [Fintype.sum_prod_type]
    calc (∑ c : Bool, ∑ t : {j : Fin m // j ≠ i} → Bool, ∑ cHat : Bool,
          ∑ tHat : {j : Fin m // j ≠ i} → Bool,
            (g i c cHat * Real.logb 2 (2 * q i c cHat)) *
              ∏ j : {j : Fin m // j ≠ i}, g j.1 (t j) (tHat j))
        = ∑ c : Bool, ∑ cHat : Bool, ∑ t : {j : Fin m // j ≠ i} → Bool,
            ∑ tHat : {j : Fin m // j ≠ i} → Bool,
              (g i c cHat * Real.logb 2 (2 * q i c cHat)) *
                ∏ j : {j : Fin m // j ≠ i}, g j.1 (t j) (tHat j) :=
          Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
      _ = ∑ c : Bool, ∑ cHat : Bool,
            (g i c cHat * Real.logb 2 (2 * q i c cHat)) * (2 : ℝ) ^ (m - 1) := by
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun cHat _ ↦ ?_
          simp_rw [← Finset.mul_sum, htail]
      _ = (∑ c : Bool, ∑ cHat : Bool, g i c cHat * Real.logb 2 (2 * q i c cHat)) *
            (2 : ℝ) ^ (m - 1) := by simp_rw [← Finset.sum_mul]
  have hm : 1 ≤ m := Fin.pos i
  have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  rw [hfact, hpow]
  field_simp

/-- Marginalizing `parallelBSCChannel m ε hε0 hε1` recovers the bit-level error probability `ε i`
on coordinate `i : Fin m`. -/
@[simp]
theorem inducedBitErrorProb_parallelBSCChannel (m : ℕ) (ε : Fin m → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) (i : Fin m) :
    inducedBitErrorProb (parallelBSCChannel m ε hε0 hε1) (Equiv.refl (Fin m → Bool)) i = ε i := by
  let g : Fin m → Bool → Bool → ℝ := fun j x y ↦ if y = x then 1 - ε j else ε j
  have hg_sum : ∀ j (x y : Bool), g j x y + g j x (!y) = 1 := fun j x y ↦ by
    cases x <;> cases y <;> simp [g]
  have hrow : ∀ b : Fin m → Bool,
      (∑ bHat ∈ Finset.univ.filter (fun bHat : Fin m → Bool ↦ bHat i ≠ b i),
        (parallelBSCChannel m ε hε0 hε1 b bHat).toReal) = ε i := fun b ↦ by
    simp only [toReal_parallelBSCChannel_apply]
    change (∑ bHat ∈ Finset.univ.filter (fun bHat : Fin m → Bool ↦ bHat i ≠ b i),
        ∏ j : Fin m, g j (b j) (bHat j)) = ε i
    rw [Finset.sum_filter, ← Equiv.sum_comp (boolPiSplitEquiv i).symm]
    simp only [Fintype.sum_prod_type]
    have hsplit : ∀ (c : Bool) (t : {j : Fin m // j ≠ i} → Bool),
        (if ((boolPiSplitEquiv i).symm (c, t)) i ≠ b i then
          ∏ j : Fin m, g j (b j) (((boolPiSplitEquiv i).symm (c, t)) j) else 0) =
        (if c = !(b i) then g i (b i) c else 0) *
          ∏ j : {j : Fin m // j ≠ i}, g j.1 (b j.1) (t j) := fun c t ↦ by
      have hi_eq : ((boolPiSplitEquiv i).symm (c, t)) i = c := by simp [boolPiSplitEquiv]
      rw [hi_eq, prod_boolPiSplitEquiv_symm i (fun j y ↦ g j (b j) y)]
      cases c <;> cases b i <;> simp
    simp_rw [hsplit]
    rw [Finset.sum_eq_single (!(b i))]
    · simp only [← Finset.mul_sum]
      have hsum_eq :
          (∑ t : {j : Fin m // j ≠ i} → Bool,
            ∏ j : {j : Fin m // j ≠ i}, g j.1 (b j.1) (t j)) =
          ∏ j : {j : Fin m // j ≠ i}, ∑ y : Bool, g j.1 (b j.1) y :=
        (Fintype.prod_sum fun (j : {j : Fin m // j ≠ i}) (y : Bool) ↦ g j.1 (b j.1) y).symm
      have hprod1 : (∏ j : {j : Fin m // j ≠ i}, ∑ y : Bool, g j.1 (b j.1) y) = 1 :=
        Finset.prod_eq_one fun j _ ↦ by
          simpa [Fintype.sum_bool] using hg_sum j.1 (b j.1) true
      rw [hsum_eq, hprod1, mul_one]
      cases b i <;> simp [g]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [inducedBitErrorProb_def]
  have hsum_row :
      (∑ x : Fin m → Bool,
        ∑ xHat ∈ Finset.univ.filter (fun xHat : Fin m → Bool ↦
          Equiv.refl (Fin m → Bool) xHat i ≠ Equiv.refl (Fin m → Bool) x i),
          (parallelBSCChannel m ε hε0 hε1 x xHat).toReal) =
      (Fintype.card (Fin m → Bool) : ℝ) * ε i := by
    calc (∑ x : Fin m → Bool,
          ∑ xHat ∈ Finset.univ.filter (fun xHat : Fin m → Bool ↦
            Equiv.refl (Fin m → Bool) xHat i ≠ Equiv.refl (Fin m → Bool) x i),
            (parallelBSCChannel m ε hε0 hε1 x xHat).toReal)
        = ∑ x : Fin m → Bool, ε i := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          convert hrow b using 2
          ext xHat
          exact Iff.rfl
      _ = (Fintype.card (Fin m → Bool) : ℝ) * ε i := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum_row]
  have hcard : (Fintype.card (Fin m → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact inv_mul_cancel_left₀ hcard (ε i)

/-- Under uniform `m`-bit input, the output distribution of `parallelBSCChannel` is uniform. -/
theorem channelOutputPMF_uniformFintype_parallelBSCChannel (m : ℕ) (ε : Fin m → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) :
    InformationTheory.channelOutputPMF (PMF.uniformFintype (Fin m → Bool))
        (parallelBSCChannel m ε hε0 hε1) = PMF.uniformFintype (Fin m → Bool) := by
  ext bHat
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    InformationTheory.toReal_channelOutputPMF_apply, PMF.uniformFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hunif : ∀ b : Fin m → Bool,
      (PMF.uniformFintype (Fin m → Bool) b).toReal = (Fintype.card (Fin m → Bool) : ℝ)⁻¹ :=
    fun _ ↦ by rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hunif, ← Finset.mul_sum, toReal_parallelBSCChannel_apply]
  have hsum1 :
      (∑ b : Fin m → Bool, ∏ i : Fin m, (if bHat i = b i then 1 - ε i else ε i)) = 1 := by
    rw [← Fintype.prod_sum (fun i c ↦ if bHat i = c then 1 - ε i else ε i)]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [Fintype.sum_bool]
    cases bHat i <;> simp
  rw [hsum1, mul_one]

/-- Exact identification of `gmiHdChaDBW m ε` with `InformationTheory.channelMutualInfo` of
`parallelBSCChannel m ε hε0 hε1` under uniform `m`-bit input. -/
theorem gmiHdChaDBW_eq_channelMutualInfo_parallelBSCChannel (m : ℕ) (ε : Fin m → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) :
    gmiHdChaDBW m ε =
      InformationTheory.channelMutualInfo (PMF.uniformFintype (Fin m → Bool))
        (parallelBSCChannel m ε hε0 hε1) := by
  let g : Fin m → Bool → Bool → ℝ := fun j x y ↦ if y = x then 1 - ε j else ε j
  have hg_sum : ∀ j (x y : Bool), g j x y + g j x (!y) = 1 := fun j x y ↦ by
    cases x <;> cases y <;> simp [g]
  have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hunif : ∀ b : Fin m → Bool,
      (PMF.uniformFintype (Fin m → Bool) b).toReal = ((2 : ℝ) ^ m)⁻¹ := fun b ↦ by
    rw [PMF.uniformFintype_apply, hcard, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [InformationTheory.channelMutualInfo_eq_sum,
    channelOutputPMF_uniformFintype_parallelBSCChannel]
  have hrew :
      (∑ b : Fin m → Bool, ∑ bHat : Fin m → Bool,
        (PMF.uniformFintype (Fin m → Bool) b).toReal *
          (parallelBSCChannel m ε hε0 hε1 b bHat).toReal *
          Real.logb 2 ((parallelBSCChannel m ε hε0 hε1 b bHat).toReal /
            (PMF.uniformFintype (Fin m → Bool) bHat).toReal)) =
      ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Bool, ∑ bHat : Fin m → Bool,
        (∏ j : Fin m, g j (b j) (bHat j)) * Real.logb 2 (∏ j : Fin m, 2 * g j (b j) (bHat j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun bHat _ ↦ ?_
    rw [hunif b, hunif bHat, toReal_parallelBSCChannel_apply, mul_assoc]
    congr 2
    rw [div_inv_eq_mul, mul_comm _ ((2 : ℝ) ^ m),
      show (2 : ℝ) ^ m = ∏ _j : Fin m, (2 : ℝ) by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
      ← Finset.prod_mul_distrib]
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  rw [hrew, parallelBSC_sum_split g g hg_sum (fun _ _ _ h ↦ h), gmiHdChaDBW_eq_sum_sub]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [g, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  rw [binaryEntropy2_eq_neg_mul_logb_sub]
  rcases eq_or_lt_of_le (hε0 i) with hi0 | hi0
  · rw [← hi0]; simp; norm_num
  · rcases eq_or_lt_of_le (hε1 i) with hi1 | hi1
    · rw [hi1]; simp; norm_num
    · have h1m : 0 < 1 - ε i := sub_pos.mpr hi1
      rw [Real.logb_mul (by norm_num) h1m.ne', Real.logb_mul (by norm_num) hi0.ne', hlog2]
      ring

/-- Uncoded symbol (bit-vector) error probability of `parallelBSCChannel m ε hε0 hε1`:
$\Pr\{\hat{\mathbf{B}} \neq \mathbf{B}\} = 1 - \prod_{i=1}^m (1 - \epsilon_i)$. -/
theorem symbolErrorProb_parallelBSCChannel (m : ℕ) (ε : Fin m → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) :
    symbolErrorProb (parallelBSCChannel m ε hε0 hε1) = 1 - ∏ i : Fin m, (1 - ε i) := by
  have hdiag : ∀ b : Fin m → Bool,
      (parallelBSCChannel m ε hε0 hε1 b b).toReal = ∏ i : Fin m, (1 - ε i) := fun b ↦ by
    rw [toReal_parallelBSCChannel_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ite_eq_left rfl
  have hcard : (Fintype.card (Fin m → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [symbolErrorProb_def]
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard]

end ParallelBSCAndHdChaDBW

/-! ### 3. Bit-Wise Mismatched Hamming Metric and HDD GMI (Section IV) -/

section BitWiseHDDMetric

/-- Bit-level binary symmetric mismatched decoding metric
$\mathrm{q}(\hat{b}, b) = \begin{cases} 1 - \epsilon & \text{if } \hat{b} = b, \\
\epsilon & \text{otherwise}. \end{cases}$ -/
def bitWiseHDDMetric (ε : ℝ) (bHat b : Bool) : ℝ :=
  if bHat = b then 1 - ε else ε

/-- Definitional unfolding of `bitWiseHDDMetric`. -/
theorem bitWiseHDDMetric_def (ε : ℝ) (bHat b : Bool) :
    bitWiseHDDMetric ε bHat b = if bHat = b then 1 - ε else ε :=
  rfl

/-- `bitWiseHDDMetric ε` coincides with the binary (`M = 2`) symbol-wise metric
`hddSWMetric 2 ε`. -/
theorem bitWiseHDDMetric_eq_hddSWMetric (ε : ℝ) (bHat b : Bool) :
    bitWiseHDDMetric ε bHat b = hddSWMetric 2 ε bHat b := by
  simp only [bitWiseHDDMetric_def, hddSWMetric_def]
  split_ifs <;> norm_num

/-- Diagonal evaluation `bitWiseHDDMetric ε b b = 1 - ε`. -/
@[simp, grind =]
theorem bitWiseHDDMetric_self (ε : ℝ) (b : Bool) :
    bitWiseHDDMetric ε b b = 1 - ε := by
  simp [bitWiseHDDMetric_def]

/-- Off-diagonal evaluation `bitWiseHDDMetric ε bHat b = ε` when `bHat ≠ b`. -/
@[simp, grind =]
theorem bitWiseHDDMetric_ne (ε : ℝ) {bHat b : Bool} (hne : bHat ≠ b) :
    bitWiseHDDMetric ε bHat b = ε := by
  simp [bitWiseHDDMetric_def, hne]

/-- Symmetry of `bitWiseHDDMetric` in `bHat` and `b`. -/
theorem bitWiseHDDMetric_comm (ε : ℝ) (bHat b : Bool) :
    bitWiseHDDMetric ε bHat b = bitWiseHDDMetric ε b bHat := by
  simp only [bitWiseHDDMetric_def, eq_comm]

/-- Strict positivity of `bitWiseHDDMetric ε bHat b` for `0 < ε < 1`. -/
theorem bitWiseHDDMetric_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (bHat b : Bool) :
    0 < bitWiseHDDMetric ε bHat b := by
  rw [bitWiseHDDMetric_def]
  split_ifs <;> linarith

/-- Block bit-wise mismatched decoding metric
$\prod_{k=1}^K \mathrm{q}(\hat{b}_k, b_k)$ for length-`K` binary words `bHat b : Fin K → Bool`. -/
def blockBitWiseHDDMetric {K : ℕ} (ε : ℝ) (bHat b : Fin K → Bool) : ℝ :=
  ∏ k : Fin K, bitWiseHDDMetric ε (bHat k) (b k)

/-- Definitional unfolding of `blockBitWiseHDDMetric`. -/
theorem blockBitWiseHDDMetric_def {K : ℕ} (ε : ℝ) (bHat b : Fin K → Bool) :
    blockBitWiseHDDMetric ε bHat b = ∏ k : Fin K, bitWiseHDDMetric ε (bHat k) (b k) :=
  rfl

/-- `blockBitWiseHDDMetric` agrees with the binary (`M = 2`) symbol-wise `blockHDDSWMetric`. -/
theorem blockBitWiseHDDMetric_eq_blockHDDSWMetric {K : ℕ} (ε : ℝ) (bHat b : Fin K → Bool) :
    blockBitWiseHDDMetric ε bHat b = blockHDDSWMetric 2 ε bHat b := by
  simp only [blockBitWiseHDDMetric_def, blockHDDSWMetric_def, bitWiseHDDMetric_eq_hddSWMetric]

/-- Unconditional Hamming-distance factorization of `blockBitWiseHDDMetric`:
$$\prod_{k=1}^K \mathrm{q}(\hat{b}_k, b_k) =
  (1 - \epsilon)^{K - d_{\mathrm{H}}(\hat{\mathbf{b}}, \mathbf{b})}
  \epsilon^{d_{\mathrm{H}}(\hat{\mathbf{b}}, \mathbf{b})}.$$ -/
theorem blockBitWiseHDDMetric_eq_pow_mul_pow_hammingDist {K : ℕ} (ε : ℝ)
    (bHat b : Fin K → Bool) :
    blockBitWiseHDDMetric ε bHat b =
      (1 - ε) ^ (K - hammingDist bHat b) * ε ^ hammingDist bHat b := by
  rw [blockBitWiseHDDMetric_eq_blockHDDSWMetric, blockHDDSWMetric_eq_pow_mul_pow_hammingDist]
  norm_num

/-- For `0 < ε < 1 / 2`, maximizing `blockBitWiseHDDMetric ε` over any binary code `C` is
equivalent to minimum Hamming-distance decoding (`IsMinHammingDecoder C dec`). -/
theorem isMaxBlockBitWiseHDDMetric_iff_isMinHammingDecoder {K : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (C : Set (Fin K → Bool))
    (dec : (Fin K → Bool) → Fin K → Bool) :
    (∀ bHat : Fin K → Bool, dec bHat ∈ C ∧
      ∀ c ∈ C, blockBitWiseHDDMetric ε bHat c ≤ blockBitWiseHDDMetric ε bHat (dec bHat)) ↔
      IsMinHammingDecoder C dec := by
  have hε2 : ε < ((2 : ℝ) - 1) / (2 : ℝ) := by linarith
  simpa only [blockBitWiseHDDMetric_eq_blockHDDSWMetric] using
    isMaxBlockHDDSWMetric_iff_isMinHammingDecoder (M := 2) (by decide) hε0 hε2 C dec

/-- **Full bidirectional equivalence for bit-wise HDD vs. minimum Hamming-distance decoding**: for
nontrivial binary block length `2 ≤ K`, maximizing `blockBitWiseHDDMetric ε` over every binary
code `C` is equivalent to `IsMinHammingDecoder C` if and only if $0 < \epsilon < 1 / 2$. -/
theorem isMaxBlockBitWiseHDDMetric_iff_isMinHammingDecoder_iff {K : ℕ} (hK : 2 ≤ K) (ε : ℝ) :
    (∀ (C : Set (Fin K → Bool)) (dec : (Fin K → Bool) → Fin K → Bool),
      (∀ bHat : Fin K → Bool, dec bHat ∈ C ∧
        ∀ c ∈ C, blockBitWiseHDDMetric ε bHat c ≤ blockBitWiseHDDMetric ε bHat (dec bHat)) ↔
        IsMinHammingDecoder C dec) ↔
      0 < ε ∧ ε < 1 / 2 := by
  have hcard : 2 ≤ Fintype.card Bool := by decide
  have heq := isMaxBlockHDDSWMetric_iff_isMinHammingDecoder_iff
    (X := Bool) hK (M := 2) (by decide) hcard ε
  simp only [← blockBitWiseHDDMetric_eq_blockHDDSWMetric, Nat.cast_ofNat] at heq
  rw [heq]
  norm_num

end BitWiseHDDMetric

section BitWiseHDDAndJensen

/-- Generalized mutual information $I_{\mathsf{HDD-BW}}^{\mathsf{gmi}} =
m [1 - h_{\mathrm{b}}(\bar{\epsilon})]$ for bit-wise standard hard decision decoding (Section IV,
unnumbered display, lines 347–349). -/
def gmiHDDBW (m : ℕ) (ε : Fin m → ℝ) : ℝ :=
  (m : ℝ) * (1 - binaryEntropy2 (avgBitErrorProb m ε))

/-- Definitional unfolding of `gmiHDDBW`. -/
theorem gmiHDDBW_def (m : ℕ) (ε : Fin m → ℝ) :
    gmiHDDBW m ε = (m : ℝ) * (1 - binaryEntropy2 (avgBitErrorProb m ε)) :=
  rfl

/-- Nonnegativity `0 ≤ gmiHDDBW m ε` when `1 ≤ m` and `∀ i, ε i ∈ Set.Icc 0 1`. -/
theorem gmiHDDBW_nonneg {m : ℕ} (hm : 1 ≤ m) {ε : Fin m → ℝ}
    (hε : ∀ i, ε i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ gmiHDDBW m ε := by
  have havg := avgBitErrorProb_mem_Icc hm hε
  rw [gmiHDDBW_def]
  exact mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr (binaryEntropy2_le_one havg.1 havg.2))

/-- Upper bound `gmiHDDBW m ε ≤ m` when `1 ≤ m` and `∀ i, ε i ∈ Set.Icc 0 1`. -/
theorem gmiHDDBW_le {m : ℕ} (hm : 1 ≤ m) {ε : Fin m → ℝ}
    (hε : ∀ i, ε i ∈ Set.Icc (0 : ℝ) 1) :
    gmiHDDBW m ε ≤ (m : ℝ) := by
  have havg := avgBitErrorProb_mem_Icc hm hε
  have hent_nn : 0 ≤ binaryEntropy2 (avgBitErrorProb m ε) := binaryEntropy2_nonneg havg.1 havg.2
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rw [gmiHDDBW_def]
  nlinarith

/-- Bit-wise Hamming mismatched GMI objective across the $m$ bit levels at exponent `s : ℝ` and
binary symmetric metric crossover parameter `εMetric : ℝ`:
$$I_{\mathsf{HDD-BW}}^{\mathsf{gmi}}(s) = \sum_{i=1}^m \left(
  (1 - \epsilon_i) \log_2 \frac{2 (1 - \epsilon_{\mathrm{m}})^s}{(1 - \epsilon_{\mathrm{m}})^s +
  \epsilon_{\mathrm{m}}^s} +
  \epsilon_i \log_2 \frac{2 \epsilon_{\mathrm{m}}^s}{(1 - \epsilon_{\mathrm{m}})^s +
  \epsilon_{\mathrm{m}}^s}\right).$$ -/
def gmiHDDBWObjective (m : ℕ) (ε : Fin m → ℝ) (εMetric s : ℝ) : ℝ :=
  let D : ℝ := (1 - εMetric) ^ s + εMetric ^ s
  ∑ i : Fin m,
    ((1 - ε i) * Real.logb 2 (2 * (1 - εMetric) ^ s / D) +
      ε i * Real.logb 2 (2 * εMetric ^ s / D))

/-- Definitional unfolding of `gmiHDDBWObjective`. -/
theorem gmiHDDBWObjective_def (m : ℕ) (ε : Fin m → ℝ) (εMetric s : ℝ) :
    gmiHDDBWObjective m ε εMetric s =
      let D : ℝ := (1 - εMetric) ^ s + εMetric ^ s
      ∑ i : Fin m,
        ((1 - ε i) * Real.logb 2 (2 * (1 - εMetric) ^ s / D) +
          ε i * Real.logb 2 (2 * εMetric ^ s / D)) :=
  rfl

/-- Reduction of `gmiHDDBWObjective m ε εMetric s` to the average bit error probability
$\bar{\epsilon} = \frac{1}{m}\sum_{i=1}^m \epsilon_i$. -/
theorem gmiHDDBWObjective_eq_avgBitErrorProb {m : ℕ} (hm : 1 ≤ m) (ε : Fin m → ℝ)
    (εMetric s : ℝ) :
    let D : ℝ := (1 - εMetric) ^ s + εMetric ^ s
    let εBar : ℝ := avgBitErrorProb m ε
    gmiHDDBWObjective m ε εMetric s =
      (m : ℝ) * ((1 - εBar) * Real.logb 2 (2 * (1 - εMetric) ^ s / D) +
        εBar * Real.logb 2 (2 * εMetric ^ s / D)) := by
  intro D εBar
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_eps : (∑ i : Fin m, ε i) = (m : ℝ) * εBar := by
    dsimp [εBar]; rw [avgBitErrorProb_def, mul_inv_cancel_left₀ hm_ne]
  have hsum_one_sub : (∑ i : Fin m, (1 - ε i)) = (m : ℝ) * (1 - εBar) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, hsum_eps]
    ring
  rw [gmiHDDBWObjective_def]
  dsimp only [D]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsum_one_sub, hsum_eps]
  ring

private lemma logb_two_two : Real.logb 2 2 = 1 :=
  div_self (Real.log_pos (by norm_num)).ne'

private lemma mul_log_sub_mul_log_ge_sub {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p - q ≤ p * Real.log p - p * Real.log q := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp [hq.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp_pos)
    have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
    rw [Real.log_div hq.ne' hp_pos.ne'] at hmul
    have hrhs : p * (q / p - 1) = q - p := by
      field_simp [hp_pos.ne']
    linarith

/-- Evaluating `gmiHDDBWObjective m ε (avgBitErrorProb m ε) s` at $s = 1$ yields
`gmiHDDBW m ε = m * (1 - binaryEntropy2 (avgBitErrorProb m ε))`. -/
theorem gmiHDDBWObjective_self_one {m : ℕ} (hm : 1 ≤ m) (ε : Fin m → ℝ)
    (h0 : 0 < avgBitErrorProb m ε) (h1 : avgBitErrorProb m ε < 1) :
    gmiHDDBWObjective m ε (avgBitErrorProb m ε) 1 = gmiHDDBW m ε := by
  set εBar : ℝ := avgBitErrorProb m ε
  have h1m : 0 < 1 - εBar := sub_pos.mpr h1
  rw [gmiHDDBWObjective_eq_avgBitErrorProb hm, gmiHDDBW_def, binaryEntropy2_eq_neg_mul_logb_sub]
  change (m : ℝ) * ((1 - εBar) * Real.logb 2 (2 * (1 - εBar) ^ (1 : ℝ) /
      ((1 - εBar) ^ (1 : ℝ) + εBar ^ (1 : ℝ))) +
    εBar * Real.logb 2 (2 * εBar ^ (1 : ℝ) / ((1 - εBar) ^ (1 : ℝ) + εBar ^ (1 : ℝ)))) =
    (m : ℝ) * (1 - (-εBar * Real.logb 2 εBar - (1 - εBar) * Real.logb 2 (1 - εBar)))
  rw [Real.rpow_one, Real.rpow_one, sub_add_cancel, div_one, div_one,
    Real.logb_mul (by norm_num) h1m.ne', Real.logb_mul (by norm_num) h0.ne',
    logb_two_two]
  ring

/-- For every `s : ℝ` and `0 < εMetric < 1` (with `1 ≤ m` and `∀ i, ε i ∈ Set.Icc 0 1`),
`gmiHDDBWObjective m ε εMetric s ≤ gmiHDDBW m ε`. -/
theorem gmiHDDBWObjective_le_gmiHDDBW {m : ℕ} (hm : 1 ≤ m) {ε : Fin m → ℝ}
    (hε : ∀ i, ε i ∈ Set.Icc (0 : ℝ) 1) {εMetric : ℝ} (hε0 : 0 < εMetric) (hε1 : εMetric < 1)
    (s : ℝ) :
    gmiHDDBWObjective m ε εMetric s ≤ gmiHDDBW m ε := by
  set εBar : ℝ := avgBitErrorProb m ε
  have havg := avgBitErrorProb_mem_Icc hm hε
  have h1m_avg : 0 ≤ 1 - εBar := sub_nonneg.mpr havg.2
  have h1m_pos : 0 < 1 - εMetric := sub_pos.mpr hε1
  have ha_pos : 0 < (1 - εMetric) ^ s := Real.rpow_pos_of_pos h1m_pos s
  have hb_pos : 0 < εMetric ^ s := Real.rpow_pos_of_pos hε0 s
  set D : ℝ := (1 - εMetric) ^ s + εMetric ^ s
  have hD_pos : 0 < D := by dsimp [D]; positivity
  set q₀ : ℝ := (1 - εMetric) ^ s / D
  set q₁ : ℝ := εMetric ^ s / D
  have hq₀_pos : 0 < q₀ := div_pos ha_pos hD_pos
  have hq₁_pos : 0 < q₁ := div_pos hb_pos hD_pos
  have hq_sum : q₀ + q₁ = 1 := by dsimp [q₀, q₁, D]; rw [← add_div, div_self hD_pos.ne']
  have hkl0 := mul_log_sub_mul_log_ge_sub h1m_avg hq₀_pos
  have hkl1 := mul_log_sub_mul_log_ge_sub havg.1 hq₁_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkl_sum : 0 ≤ ((1 - εBar) * Real.log (1 - εBar) - (1 - εBar) * Real.log q₀) +
      (εBar * Real.log εBar - εBar * Real.log q₁) := by linarith
  have hdiff :
      gmiHDDBW m ε - gmiHDDBWObjective m ε εMetric s =
        (m : ℝ) * ((((1 - εBar) * Real.log (1 - εBar) - (1 - εBar) * Real.log q₀) +
          (εBar * Real.log εBar - εBar * Real.log q₁)) / Real.log 2) := by
    rw [gmiHDDBW_def, binaryEntropy2_eq_neg_mul_logb_sub,
      gmiHDDBWObjective_eq_avgBitErrorProb hm]
    have hlog0 : Real.logb 2 (2 * (1 - εMetric) ^ s / D) = 1 + Real.log q₀ / Real.log 2 := by
      rw [mul_div_assoc, Real.logb_mul (by norm_num) hq₀_pos.ne', logb_two_two]
      rfl
    have hlog1 : Real.logb 2 (2 * εMetric ^ s / D) = 1 + Real.log q₁ / Real.log 2 := by
      rw [mul_div_assoc, Real.logb_mul (by norm_num) hq₁_pos.ne', logb_two_two]
      rfl
    change (m : ℝ) * (1 - (-εBar * Real.logb 2 εBar - (1 - εBar) * Real.logb 2 (1 - εBar))) -
      (m : ℝ) * ((1 - εBar) * Real.logb 2 (2 * (1 - εMetric) ^ s / D) +
        εBar * Real.logb 2 (2 * εMetric ^ s / D)) = _
    rw [hlog0, hlog1]
    dsimp [Real.logb]
    ring
  have hnonneg : 0 ≤ gmiHDDBW m ε - gmiHDDBWObjective m ε εMetric s := by
    rw [hdiff]
    exact mul_nonneg (Nat.cast_nonneg m) (div_nonneg hkl_sum hlog2_pos.le)
  linarith

/-- At $\epsilon_{\mathrm{m}} = \bar{\epsilon} \in (0, 1)$, `gmiHDDBW m ε` is the maximum value of
`gmiHDDBWObjective m ε (avgBitErrorProb m ε) s` over $s \in (0, \infty)$, attained at $s = 1$
(proving the Section IV bit-wise HDD GMI display, lines 347–349). -/
theorem isGreatest_gmiHDDBWObjective_self {m : ℕ} (hm : 1 ≤ m) {ε : Fin m → ℝ}
    (hε : ∀ i, ε i ∈ Set.Icc (0 : ℝ) 1) (h0 : 0 < avgBitErrorProb m ε)
    (h1 : avgBitErrorProb m ε < 1) :
    IsGreatest (gmiHDDBWObjective m ε (avgBitErrorProb m ε) '' Set.Ioi (0 : ℝ))
      (gmiHDDBW m ε) := by
  refine ⟨⟨1, Set.mem_Ioi.mpr zero_lt_one, gmiHDDBWObjective_self_one hm ε h0 h1⟩, ?_⟩
  rintro _ ⟨s, _, rfl⟩
  exact gmiHDDBWObjective_le_gmiHDDBW hm hε h0 h1 s

section
open PaperLib

/-- At $s = 1$, `gmiHDDBWObjective m ε εMetric 1` coincides with
`InformationTheory.mismatchedMutualInfo` under uniform `m`-bit input between
`parallelBSCChannel m ε` and the symmetric binary-metric channel
`parallelBSCChannel m (fun _ ↦ εMetric)`. -/
theorem gmiHDDBWObjective_one_eq_mismatchedMutualInfo (m : ℕ) (ε : Fin m → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) {εMetric : ℝ} (hεm0 : 0 < εMetric)
    (hεm1 : εMetric < 1) :
    gmiHDDBWObjective m ε εMetric 1 =
      InformationTheory.mismatchedMutualInfo (PMF.uniformFintype (Fin m → Bool))
        (parallelBSCChannel m ε hε0 hε1)
        (parallelBSCChannel m (fun _ ↦ εMetric)
          (fun _ ↦ hεm0.le) (fun _ ↦ hεm1.le)) := by
  let g : Fin m → Bool → Bool → ℝ := fun j x y ↦ if y = x then 1 - ε j else ε j
  let q : Fin m → Bool → Bool → ℝ := fun _ x y ↦ if y = x then 1 - εMetric else εMetric
  have hg_sum : ∀ j (x y : Bool), g j x y + g j x (!y) = 1 := fun j x y ↦ by
    cases x <;> cases y <;> simp [g]
  have hq_supp : ∀ j (x y : Bool), g j x y ≠ 0 → q j x y ≠ 0 := fun _ x y _ ↦ by
    dsimp [q]; split_ifs <;> linarith
  let W := parallelBSCChannel m ε hε0 hε1
  let W_hat := parallelBSCChannel m (fun _ ↦ εMetric) (fun _ ↦ hεm0.le) (fun _ ↦ hεm1.le)
  have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hunif : ∀ b : Fin m → Bool,
      (PMF.uniformFintype (Fin m → Bool) b).toReal = ((2 : ℝ) ^ m)⁻¹ := fun b ↦ by
    rw [PMF.uniformFintype_apply, hcard, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow,
      Nat.cast_ofNat]
  have hout : ∀ bHat : Fin m → Bool,
      (InformationTheory.channelOutputPMF (PMF.uniformFintype (Fin m → Bool)) W_hat bHat).toReal =
        ((2 : ℝ) ^ m)⁻¹ := fun bHat ↦ by
    rw [channelOutputPMF_uniformFintype_parallelBSCChannel, hunif]
  have hrew :
      InformationTheory.mismatchedMutualInfo (PMF.uniformFintype (Fin m → Bool)) W W_hat =
        ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Bool, ∑ bHat : Fin m → Bool,
          (∏ j : Fin m, g j (b j) (bHat j)) *
            Real.logb 2 (∏ j : Fin m, 2 * q j (b j) (bHat j)) := by
    rw [InformationTheory.mismatchedMutualInfo_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun bHat _ ↦ ?_
    rw [hunif b, hout bHat, show (W b bHat).toReal = ∏ j : Fin m, g j (b j) (bHat j) from
      toReal_parallelBSCChannel_apply m ε hε0 hε1 b bHat,
      show (W_hat b bHat).toReal = ∏ j : Fin m, q j (b j) (bHat j) from
      toReal_parallelBSCChannel_apply m (fun _ ↦ εMetric) _ _ b bHat,
      mul_assoc]
    congr 2
    rw [div_inv_eq_mul, mul_comm _ ((2 : ℝ) ^ m),
      show (2 : ℝ) ^ m = ∏ _j : Fin m, (2 : ℝ) by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
      ← Finset.prod_mul_distrib]
  rw [hrew, parallelBSC_sum_split g q hg_sum hq_supp, gmiHDDBWObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [g, q, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  rw [Real.rpow_one, Real.rpow_one, sub_add_cancel, div_one, div_one]
  ring

end

/-- **Jensen inequality for bit-wise binary entropies**: for `1 ≤ m` and `∀ i, ε i ∈ Set.Icc 0 1`,
$$\frac{1}{m} \sum_{i=1}^m h_{\mathrm{b}}(\epsilon_i) \le h_{\mathrm{b}}(\bar{\epsilon}).$$ -/
theorem avg_binaryEntropy2_le_binaryEntropy2_avgBitErrorProb {m : ℕ} (hm : 1 ≤ m)
    {ε : Fin m → ℝ} (hε : ∀ i, ε i ∈ Set.Icc (0 : ℝ) 1) :
    (m : ℝ)⁻¹ * (∑ i : Fin m, binaryEntropy2 (ε i)) ≤
      binaryEntropy2 (avgBitErrorProb m ε) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ (m : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr hm_pos.le
  have hw1 : (∑ _i : Fin m, (m : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hm_pos.ne']
  have hjen := concaveOn_binaryEntropy2.le_map_sum hw0 hw1 fun i _ ↦ hε i
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjen
  exact hjen

/-- **Jensen comparison theorem between bit-wise HDD and bit-wise HdChaD GMI**: for `1 ≤ m` and
`∀ i, ε i ∈ Set.Icc 0 1`,
$$I_{\mathsf{HDD-BW}}^{\mathsf{gmi}} = m [1 - h_{\mathrm{b}}(\bar{\epsilon})] \le
  m - \sum_{i=1}^m h_{\mathrm{b}}(\epsilon_i) = I_{\mathsf{HdChaD-BW}}^{\mathsf{gmi}}.$$ -/
theorem gmiHDDBW_le_gmiHdChaDBW {m : ℕ} (hm : 1 ≤ m) {ε : Fin m → ℝ}
    (hε : ∀ i, ε i ∈ Set.Icc (0 : ℝ) 1) :
    gmiHDDBW m ε ≤ gmiHdChaDBW m ε := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hjen := mul_le_mul_of_nonneg_left
    (avg_binaryEntropy2_le_binaryEntropy2_avgBitErrorProb hm hε) hm_pos.le
  rw [mul_inv_cancel_left₀ hm_pos.ne'] at hjen
  rw [gmiHDDBW_def, gmiHdChaDBW_def]
  linarith

/-- **Strict Jensen inequality between bit-wise HDD and bit-wise HdChaD GMI**: if two bit levels
have distinct error probabilities `ε j ≠ ε k`, then
$$I_{\mathsf{HDD-BW}}^{\mathsf{gmi}} < I_{\mathsf{HdChaD-BW}}^{\mathsf{gmi}}.$$ -/
theorem gmiHDDBW_lt_gmiHdChaDBW_of_ne {m : ℕ} {ε : Fin m → ℝ}
    (hε : ∀ i, ε i ∈ Set.Icc (0 : ℝ) 1) {j k : Fin m} (hjk : ε j ≠ ε k) :
    gmiHDDBW m ε < gmiHdChaDBW m ε := by
  have hm : 1 ≤ m := Fin.pos j
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 < (m : ℝ)⁻¹ :=
    fun _ _ ↦ inv_pos.mpr hm_pos
  have hw1 : (∑ _i : Fin m, (m : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hm_pos.ne']
  have hjen := strictConcaveOn_binaryEntropy2.lt_map_sum hw0 hw1 (fun i _ ↦ hε i)
    ⟨j, Finset.mem_univ j, k, Finset.mem_univ k, hjk⟩
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjen
  have hmul := mul_lt_mul_of_pos_left hjen hm_pos
  rw [mul_inv_cancel_left₀ hm_pos.ne', ← avgBitErrorProb_def] at hmul
  rw [gmiHDDBW_def, gmiHdChaDBW_def]
  linarith

/-- **Equality characterization for bit-wise HDD vs. HdChaD GMI**: for `1 ≤ m` and
`∀ i, ε i ∈ Set.Icc 0 1`, $I_{\mathsf{HDD-BW}}^{\mathsf{gmi}} =
I_{\mathsf{HdChaD-BW}}^{\mathsf{gmi}}$ if and only if all $m$ bit levels share the same bit error
probability ($\forall j\, k,\, \epsilon_j = \epsilon_k$). -/
theorem gmiHDDBW_eq_gmiHdChaDBW_iff {m : ℕ} (hm : 1 ≤ m) {ε : Fin m → ℝ}
    (hε : ∀ i, ε i ∈ Set.Icc (0 : ℝ) 1) :
    gmiHDDBW m ε = gmiHdChaDBW m ε ↔ ∀ j k : Fin m, ε j = ε k := by
  constructor
  · intro heq j k
    by_contra hne
    exact (gmiHDDBW_lt_gmiHdChaDBW_of_ne hε hne).ne heq
  · intro hall
    let i₀ : Fin m := ⟨0, hm⟩
    have hconst : ε = fun _ ↦ ε i₀ := funext fun j ↦ hall j i₀
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hconst, gmiHDDBW_def, gmiHdChaDBW_def, avgBitErrorProb_const hm,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

end BitWiseHDDAndJensen

/-! ### 4. Bit-Wise vs. Symbol-Wise Hard Decision Decoding Comparison and QAM Benchmarks -/

section BitWiseVsSymbolWiseHDD

/-- Exact difference between bit-wise HDD GMI and symbol-wise HDD GMI for an $M = 2^m$
constellation:
$$I_{\mathsf{HDD-BW}}^{\mathsf{gmi}} - I_{\mathsf{HDD-SW}}^{\mathsf{gmi}} =
  h_{\mathrm{b}}(\delta) + \delta \log_2 (2^m - 1) - m h_{\mathrm{b}}(\bar{\epsilon}).$$ -/
theorem gmiHDDBW_sub_gmiHDDSWClosedForm (m : ℕ) (ε : Fin m → ℝ) (δ : ℝ) :
    gmiHDDBW m ε - gmiHDDSWClosedForm (2 ^ m) δ =
      binaryEntropy2 δ + δ * Real.logb 2 ((2 : ℝ) ^ m - 1) -
        (m : ℝ) * binaryEntropy2 (avgBitErrorProb m ε) := by
  have hlog2m : Real.logb 2 ((2 ^ m : ℕ) : ℝ) = (m : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, logb_two_two, mul_one]
  rw [gmiHDDBW_def, gmiHDDSWClosedForm_def, hlog2m, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- Equivalence criterion for bit-wise HDD GMI to strictly exceed symbol-wise HDD GMI on an
$M = 2^m$ constellation:
$$I_{\mathsf{HDD-SW}}^{\mathsf{gmi}} < I_{\mathsf{HDD-BW}}^{\mathsf{gmi}} \iff
  m h_{\mathrm{b}}(\bar{\epsilon}) < h_{\mathrm{b}}(\delta) + \delta \log_2 (2^m - 1).$$ -/
theorem gmiHDDSWClosedForm_lt_gmiHDDBW_iff (m : ℕ) (ε : Fin m → ℝ) (δ : ℝ) :
    gmiHDDSWClosedForm (2 ^ m) δ < gmiHDDBW m ε ↔
      (m : ℝ) * binaryEntropy2 (avgBitErrorProb m ε) <
        binaryEntropy2 δ + δ * Real.logb 2 ((2 : ℝ) ^ m - 1) := by
  rw [← sub_pos, gmiHDDBW_sub_gmiHDDSWClosedForm, sub_pos]

/-- On `[0, (M - 1) / M]` (`2 ≤ M`), `gmiHDDSWClosedForm M` is strictly decreasing. -/
theorem gmiHDDSWClosedForm_strictAntiOn {M : ℕ} (hM : 2 ≤ M) :
    StrictAntiOn (gmiHDDSWClosedForm M) (Set.Icc (0 : ℝ) (((M : ℝ) - 1) / (M : ℝ))) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM; linarith
  have hMM_lt : ((M : ℝ) - 1) / (M : ℝ) < 1 := (div_lt_one hM_pos).mpr (by linarith)
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
  · rw [show gmiHDDSWClosedForm M = fun δ : ℝ ↦
        Real.logb 2 (M : ℝ) - binaryEntropy2 δ - δ * Real.logb 2 ((M : ℝ) - 1) from rfl]
    exact ((continuous_const.sub continuous_binaryEntropy2).sub
      (continuous_id.mul continuous_const)).continuousOn
  · intro δ hδ
    rw [interior_Icc] at hδ
    have hδ0 : 0 < δ := hδ.1
    have hδM : δ < ((M : ℝ) - 1) / (M : ℝ) := hδ.2
    have hδ1 : δ < 1 := hδM.trans hMM_lt
    have hd_ent := hasDerivAt_binaryEntropy2 hδ0.ne' hδ1.ne
    have hd_lin : HasDerivAt (fun x : ℝ ↦ x * Real.logb 2 ((M : ℝ) - 1))
        (Real.logb 2 ((M : ℝ) - 1)) δ := by
      simpa using (hasDerivAt_id δ).mul_const (Real.logb 2 ((M : ℝ) - 1))
    have hd : HasDerivAt (gmiHDDSWClosedForm M)
        (-Real.logb 2 ((1 - δ) / δ) - Real.logb 2 ((M : ℝ) - 1)) δ := by
      have hd1 : HasDerivAt (fun x : ℝ ↦ Real.logb 2 (M : ℝ) - binaryEntropy2 x -
          x * Real.logb 2 ((M : ℝ) - 1))
          (0 - Real.logb 2 ((1 - δ) / δ) - Real.logb 2 ((M : ℝ) - 1)) δ :=
        ((hasDerivAt_const δ (Real.logb 2 (M : ℝ))).fun_sub hd_ent).fun_sub hd_lin
      rw [show gmiHDDSWClosedForm M = fun x : ℝ ↦
          Real.logb 2 (M : ℝ) - binaryEntropy2 x - x * Real.logb 2 ((M : ℝ) - 1) from rfl]
      simpa only [zero_sub] using hd1
    rw [hd.deriv]
    have hratio_pos : 0 < δ / ((1 - δ) * ((M : ℝ) - 1)) :=
      div_pos hδ0 (mul_pos (sub_pos.mpr hδ1) hM1_pos)
    have hratio_lt : δ / ((1 - δ) * ((M : ℝ) - 1)) < 1 :=
      (hddSWRatio_lt_one_iff hM hδ1).mpr hδM
    have hlog_neg : Real.logb 2 (δ / ((1 - δ) * ((M : ℝ) - 1))) < 0 := by
      dsimp only [Real.logb]
      exact div_neg_of_neg_of_pos (Real.log_neg hratio_pos hratio_lt) (Real.log_pos (by norm_num))
    have hlog_eq : -Real.logb 2 ((1 - δ) / δ) - Real.logb 2 ((M : ℝ) - 1) =
        Real.logb 2 (δ / ((1 - δ) * ((M : ℝ) - 1))) := by
      rw [Real.logb_div (sub_pos.mpr hδ1).ne' hδ0.ne',
        Real.logb_div hδ0.ne' (mul_pos (sub_pos.mpr hδ1) hM1_pos).ne',
        Real.logb_mul (sub_pos.mpr hδ1).ne' hM1_pos.ne']
      ring
    rwa [hlog_eq]

private lemma binaryEntropy2_one_tenth_lt :
    binaryEntropy2 (1 / 10) < 29 / 60 := by
  have h3_pow : (2 : ℝ) ^ (19 : ℕ) < (3 : ℝ) ^ (12 : ℕ) := by norm_num
  have h5_pow : (5 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (7 : ℕ) := by norm_num
  have hlog3_pow := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) h3_pow
  have hlog5_pow := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) h5_pow
  rw [Real.logb_pow, Real.logb_pow, logb_two_two, mul_one] at hlog3_pow hlog5_pow
  have hlog3 : (19 : ℝ) / 12 < Real.logb 2 3 := by norm_num at hlog3_pow; linarith
  have hlog5 : Real.logb 2 5 < 7 / 3 := by norm_num at hlog5_pow; linarith
  have hlog10 : Real.logb 2 10 = 1 + Real.logb 2 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.logb_mul (by norm_num) (by norm_num), logb_two_two]
  have hlog9 : Real.logb 2 9 = 2 * Real.logb 2 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]; norm_num
  have h1 : Real.logb 2 (1 / 10 : ℝ) = -(1 + Real.logb 2 5) := by
    rw [one_div, Real.logb_inv, hlog10]
  have h2 : Real.logb 2 (1 - (1 / 10 : ℝ)) = 2 * Real.logb 2 3 - (1 + Real.logb 2 5) := by
    rw [show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num,
      Real.logb_div (by norm_num) (by norm_num), hlog9, hlog10]
  rw [binaryEntropy2_eq_neg_mul_logb_sub, h1, h2]
  linarith

private lemma binaryEntropy2_lt_half_of_le_one_tenth {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 10) :
    binaryEntropy2 p < 29 / 60 := by
  have hmono := Real.qaryEntropyBase_strictMonoOn (q := 2) (by decide)
  have hle : binaryEntropy2 p ≤ binaryEntropy2 (1 / 10) := by
    simp_rw [binaryEntropy2_eq_qaryEntropyBase]
    rcases eq_or_lt_of_le hp with rfl | hlt
    · exact le_rfl
    · exact (hmono ⟨hp0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hlt).le
  linarith [binaryEntropy2_one_tenth_lt]

private lemma binaryEntropy2_one_eighth_lt :
    binaryEntropy2 (1 / 8) < 11 / 20 := by
  have h7_pow : (2 : ℝ) ^ (14 : ℕ) < (7 : ℝ) ^ (5 : ℕ) := by norm_num
  have hlog7_pow := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) h7_pow
  rw [Real.logb_pow, Real.logb_pow, logb_two_two, mul_one] at hlog7_pow
  have hlog7 : (14 : ℝ) / 5 < Real.logb 2 7 := by norm_num at hlog7_pow; linarith
  have h1 : Real.logb 2 (1 / 8 : ℝ) = -3 := by
    rw [one_div, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_inv, Real.logb_pow,
      logb_two_two, mul_one]
    norm_num
  have h2 : Real.logb 2 (1 - (1 / 8 : ℝ)) = Real.logb 2 7 - 3 := by
    rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num, Real.logb_div (by norm_num) (by norm_num),
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow, logb_two_two, mul_one]
    norm_num
  rw [binaryEntropy2_eq_neg_mul_logb_sub, h1, h2]
  linarith

private lemma binaryEntropy2_le_of_le_one_eighth {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 8) :
    binaryEntropy2 p < 11 / 20 := by
  have hmono := Real.qaryEntropyBase_strictMonoOn (q := 2) (by decide)
  have hle : binaryEntropy2 p ≤ binaryEntropy2 (1 / 8) := by
    simp_rw [binaryEntropy2_eq_qaryEntropyBase]
    rcases eq_or_lt_of_le hp with rfl | hlt
    · exact le_rfl
    · exact (hmono ⟨hp0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hlt).le
  linarith [binaryEntropy2_one_eighth_lt]

private lemma binaryEntropy2_two_fifths_gt :
    (162 : ℝ) / 175 < binaryEntropy2 (2 / 5) := by
  have h5_pow : (2 : ℝ) ^ (16 : ℕ) < (5 : ℝ) ^ (7 : ℕ) := by norm_num
  have h3_pow : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ) := by norm_num
  have hlog5_pow := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) h5_pow
  have hlog3_pow := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) h3_pow
  rw [Real.logb_pow, Real.logb_pow, logb_two_two, mul_one] at hlog5_pow hlog3_pow
  have hlog5 : (16 : ℝ) / 7 < Real.logb 2 5 := by norm_num at hlog5_pow; linarith
  have hlog3 : Real.logb 2 3 < 8 / 5 := by norm_num at hlog3_pow; linarith
  have h1 : Real.logb 2 (2 / 5 : ℝ) = 1 - Real.logb 2 5 := by
    rw [Real.logb_div (by norm_num) (by norm_num), logb_two_two]
  have h2 : Real.logb 2 (1 - (2 / 5 : ℝ)) = Real.logb 2 3 - Real.logb 2 5 := by
    rw [show (1 : ℝ) - 2 / 5 = 3 / 5 by norm_num, Real.logb_div (by norm_num) (by norm_num)]
  rw [binaryEntropy2_eq_neg_mul_logb_sub, h1, h2]
  linarith

private lemma gmiHDDSWClosedForm_two_pow_half_bounds {m : ℕ} (hm : 3 ≤ m) :
    ((m : ℝ) / 2 - 1 < gmiHDDSWClosedForm (2 ^ m) (1 / 2)) ∧
      (gmiHDDSWClosedForm (2 ^ m) (1 / 2) ≤ ((m : ℝ) - 1) / 2) := by
  have hm1 : 1 ≤ m := by omega
  have hpow_ge : (2 : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ m - 1 := by
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ m - 1)
    have h2 : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
    linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
  have h2m1_pos : (0 : ℝ) < (2 : ℝ) ^ m - 1 := lt_of_lt_of_le hpow_pos hpow_ge
  have hlog2m : Real.logb 2 ((2 ^ m : ℕ) : ℝ) = (m : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, logb_two_two, mul_one]
  have hlog_ub : Real.logb 2 ((2 : ℝ) ^ m - 1) < (m : ℝ) := by
    have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) h2m1_pos
      (by linarith : (2 : ℝ) ^ m - 1 < (2 : ℝ) ^ m)
    rwa [Real.logb_pow, logb_two_two, mul_one] at hlt
  have hlog_lb : (m : ℝ) - 1 ≤ Real.logb 2 ((2 : ℝ) ^ m - 1) := by
    have hle := (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).monotoneOn
      (Set.mem_Ioi.mpr hpow_pos) (Set.mem_Ioi.mpr h2m1_pos) hpow_ge
    rw [Real.logb_pow, logb_two_two, mul_one, Nat.cast_sub hm1, Nat.cast_one] at hle
    exact hle
  rw [gmiHDDSWClosedForm_def, hlog2m, binaryEntropy2_half, Nat.cast_pow, Nat.cast_ofNat]
  constructor <;> linarith

/-- **Realizable bit-wise vs. symbol-wise HDD ordering theorem (`5 ≤ m`)**: for any $2^m$-ary
constellation with `5 ≤ m` and any bit-error profile `ε : Fin m → ℝ` in `[0, 1]` with
`avgBitErrorProb m ε ≤ 1 / 10` at symbol error probability $\delta = 1 / 2$ (which satisfies
$\delta \le m \bar{\epsilon}$ at $\bar{\epsilon} = 1 / 10$),
$$0 < I_{\mathsf{HDD-SW}}^{\mathsf{gmi}}(2^m, 1 / 2) <
  I_{\mathsf{HDD-BW}}^{\mathsf{gmi}}(m, \epsilon) \le
  I_{\mathsf{HdChaD-BW}}^{\mathsf{gmi}}(m, \epsilon).$$ -/
theorem gmiHDDSWClosedForm_two_pow_half_lt_gmiHDDBW_of_le_one_tenth {m : ℕ} (hm : 5 ≤ m)
    {ε : Fin m → ℝ} (hε : ∀ i, ε i ∈ Set.Icc (0 : ℝ) 1)
    (havg : avgBitErrorProb m ε ≤ 1 / 10) :
    0 < gmiHDDSWClosedForm (2 ^ m) (1 / 2) ∧
      gmiHDDSWClosedForm (2 ^ m) (1 / 2) < gmiHDDBW m ε ∧
      gmiHDDBW m ε ≤ gmiHdChaDBW m ε := by
  have hm1 : 1 ≤ m := by omega
  have hm_ge5 : (5 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  obtain ⟨hsw_lb, hsw_ub⟩ := gmiHDDSWClosedForm_two_pow_half_bounds (by omega : 3 ≤ m)
  have hent_lt : binaryEntropy2 (avgBitErrorProb m ε) < 29 / 60 :=
    binaryEntropy2_lt_half_of_le_one_tenth (avgBitErrorProb_nonneg fun i ↦ (hε i).1) havg
  have hbw_lb : (m : ℝ) * (31 / 60) < gmiHDDBW m ε := by
    rw [gmiHDDBW_def]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    nlinarith
  refine ⟨by linarith, by linarith, gmiHDDBW_le_gmiHdChaDBW hm1 hε⟩

/-- Joint realizability witness for `gmiHDDSWClosedForm_two_pow_half_lt_gmiHDDBW_of_le_one_tenth`:
for every `5 ≤ m`, there exists a discrete memoryless channel `W` on `Fin m → Bool` attaining
`symbolErrorProb W = 1 / 2` and `avgBitErrorProb m (inducedBitErrorProb W Equiv.refl) ≤ 1 / 10`,
with strict inequality `I_HDD-SW < I_HDD-BW < I_HdChaD-BW`. -/
theorem exists_parallelBSCChannel_half_avg_le_one_tenth {m : ℕ} (hm : 5 ≤ m) :
    ∃ W : InformationTheory.DiscreteChannel (Fin m → Bool) (Fin m → Bool),
      let ε := inducedBitErrorProb W (Equiv.refl (Fin m → Bool))
      symbolErrorProb W = 1 / 2 ∧
        avgBitErrorProb m ε ≤ 1 / 10 ∧
        0 < gmiHDDSWClosedForm (2 ^ m) (1 / 2) ∧
        gmiHDDSWClosedForm (2 ^ m) (1 / 2) < gmiHDDBW m ε ∧
        gmiHDDBW m ε < gmiHdChaDBW m ε := by
  let p : Fin m → ℝ := fun i ↦ if (i : ℕ) = 0 then 1 / 2 else 0
  have hp0 : ∀ i, 0 ≤ p i := fun i ↦ by dsimp [p]; split_ifs <;> norm_num
  have hp1 : ∀ i, p i ≤ 1 := fun i ↦ by dsimp [p]; split_ifs <;> norm_num
  let W := parallelBSCChannel m p hp0 hp1
  refine ⟨W, ?_⟩
  dsimp only
  have hε_eq : inducedBitErrorProb W (Equiv.refl (Fin m → Bool)) = p :=
    funext fun i ↦ inducedBitErrorProb_parallelBSCChannel m p hp0 hp1 i
  have hsym : symbolErrorProb W = 1 / 2 := by
    rw [symbolErrorProb_parallelBSCChannel]
    let i₀ : Fin m := ⟨0, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hi₀ : 1 - p i₀ = 1 / 2 := by simp [p, i₀]; norm_num
    have hrest : (∏ i ∈ Finset.univ.erase i₀, (1 - p i)) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        have hne : (i : ℕ) ≠ 0 := fun h0 ↦
          (Finset.mem_erase.mp hi).1 (Fin.ext h0)
        simp [p, hne]
    rw [hi₀, hrest, mul_one]
    norm_num
  have havg : avgBitErrorProb m (inducedBitErrorProb W (Equiv.refl (Fin m → Bool))) ≤ 1 / 10 := by
    rw [hε_eq, avgBitErrorProb_def]
    let i₀ : Fin m := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hsum0 : (∑ i ∈ Finset.univ.erase i₀, p i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hne : (i : ℕ) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
        simp [p, hne]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm5 : (5 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    rw [hsum0, add_zero, show p i₀ = 1 / 2 by simp [p, i₀]]
    rw [inv_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 10)]
    linarith
  have hε_mem : ∀ i, inducedBitErrorProb W (Equiv.refl (Fin m → Bool)) i ∈ Set.Icc (0 : ℝ) 1 :=
    fun i ↦ ⟨inducedBitErrorProb_nonneg _ _ _, inducedBitErrorProb_le_one _ _ _⟩
  obtain ⟨hpos, hlt, _⟩ :=
    gmiHDDSWClosedForm_two_pow_half_lt_gmiHDDBW_of_le_one_tenth hm hε_mem havg
  have hstrict := gmiHDDBW_lt_gmiHdChaDBW_of_ne hε_mem (j := ⟨0, by omega⟩) (k := ⟨1, by omega⟩)
    (by rw [hε_eq]; simp [p])
  exact ⟨hsym, havg, hpos, hlt, hstrict⟩

/-- **Realizable bit-wise vs. symbol-wise HDD ordering theorem for $M = 16$ (`m = 4`)**: for any
`δ ∈ [2 / 5, 1 / 2]` and any $4$-bit error profile `ε : Fin 4 → ℝ` in `[0, 1]` with
`avgBitErrorProb 4 ε ≤ 1 / 8` (realizable since $\delta \le 4 \bar{\epsilon}$ at $\bar{\epsilon} =
1 / 8$),
$$0 < I_{\mathsf{HDD-SW}}^{\mathsf{gmi}}(16, \delta) <
  I_{\mathsf{HDD-BW}}^{\mathsf{gmi}}(4, \epsilon) \le
  I_{\mathsf{HdChaD-BW}}^{\mathsf{gmi}}(4, \epsilon).$$ -/
theorem gmiHDDSWClosedForm_sixteen_lt_gmiHDDBW_of_le_one_eighth {δ : ℝ} (hδ0 : 2 / 5 ≤ δ)
    (hδ1 : δ ≤ 1 / 2) {ε : Fin 4 → ℝ} (hε : ∀ i, ε i ∈ Set.Icc (0 : ℝ) 1)
    (havg : avgBitErrorProb 4 ε ≤ 1 / 8) :
    0 < gmiHDDSWClosedForm 16 δ ∧
      gmiHDDSWClosedForm 16 δ < gmiHDDBW 4 ε ∧
      gmiHDDBW 4 ε ≤ gmiHdChaDBW 4 ε := by
  have hM16 : 2 ≤ 16 := by decide
  have hanti := gmiHDDSWClosedForm_strictAntiOn hM16
  have hM_eq : (((16 : ℕ) : ℝ) - 1) / ((16 : ℕ) : ℝ) = 15 / 16 := by norm_num
  rw [hM_eq] at hanti
  have hsw_pos : 0 < gmiHDDSWClosedForm 16 δ := by
    have hmax := gmiHDDSWClosedForm_max_error hM16
    norm_num at hmax
    have hlt := hanti ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩
      (by linarith : δ < 15 / 16)
    linarith
  have hsw_le : gmiHDDSWClosedForm 16 δ ≤ gmiHDDSWClosedForm 16 (2 / 5) := by
    rcases eq_or_lt_of_le hδ0 with rfl | hlt
    · exact le_rfl
    · exact (hanti ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hlt).le
  have hsw_ub : gmiHDDSWClosedForm 16 (2 / 5) < 551 / 350 := by
    have h15_pow : (2 : ℝ) ^ (15 : ℕ) < (15 : ℝ) ^ (4 : ℕ) := by norm_num
    have hlog15_pow := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) h15_pow
    rw [Real.logb_pow, Real.logb_pow, logb_two_two, mul_one] at hlog15_pow
    have hlog15 : (15 : ℝ) / 4 < Real.logb 2 15 := by norm_num at hlog15_pow; linarith
    have hlog16 : Real.logb 2 ((16 : ℕ) : ℝ) = 4 := by
      rw [Nat.cast_ofNat, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
        logb_two_two, mul_one]
      norm_num
    rw [gmiHDDSWClosedForm_def, hlog16]
    norm_num
    linarith [binaryEntropy2_two_fifths_gt]
  have hent_lt : binaryEntropy2 (avgBitErrorProb 4 ε) < 11 / 20 :=
    binaryEntropy2_le_of_le_one_eighth (avgBitErrorProb_nonneg fun i ↦ (hε i).1) havg
  have hbw_lb : (9 : ℝ) / 5 < gmiHDDBW 4 ε := by
    rw [gmiHDDBW_def]; norm_num; linarith
  exact ⟨hsw_pos, by linarith, gmiHDDBW_le_gmiHdChaDBW (by decide) hε⟩

/-- Joint realizability witness for `gmiHDDSWClosedForm_sixteen_lt_gmiHDDBW_of_le_one_eighth`:
there exists a discrete memoryless channel `W` on `Fin 4 → Bool` attaining
`symbolErrorProb W = 1 / 2` and `avgBitErrorProb 4 (inducedBitErrorProb W Equiv.refl) = 1 / 8`,
with strict inequality `0 < I_HDD-SW < I_HDD-BW < I_HdChaD-BW`. -/
theorem exists_parallelBSCChannel_sixteen_half_one_eighth :
    ∃ W : InformationTheory.DiscreteChannel (Fin 4 → Bool) (Fin 4 → Bool),
      let ε := inducedBitErrorProb W (Equiv.refl (Fin 4 → Bool))
      symbolErrorProb W = 1 / 2 ∧
        avgBitErrorProb 4 ε = 1 / 8 ∧
        0 < gmiHDDSWClosedForm 16 (symbolErrorProb W) ∧
        gmiHDDSWClosedForm 16 (symbolErrorProb W) < gmiHDDBW 4 ε ∧
        gmiHDDBW 4 ε < gmiHdChaDBW 4 ε := by
  let p : Fin 4 → ℝ := fun i ↦ if (i : ℕ) = 0 then 1 / 2 else 0
  have hp0 : ∀ i, 0 ≤ p i := fun i ↦ by dsimp [p]; split_ifs <;> norm_num
  have hp1 : ∀ i, p i ≤ 1 := fun i ↦ by dsimp [p]; split_ifs <;> norm_num
  let W := parallelBSCChannel 4 p hp0 hp1
  refine ⟨W, ?_⟩
  dsimp only
  have hε_eq : inducedBitErrorProb W (Equiv.refl (Fin 4 → Bool)) = p :=
    funext fun i ↦ inducedBitErrorProb_parallelBSCChannel 4 p hp0 hp1 i
  have hsym : symbolErrorProb W = 1 / 2 := by
    rw [symbolErrorProb_parallelBSCChannel, Fin.prod_univ_four]
    norm_num [p]
  have havg : avgBitErrorProb 4 (inducedBitErrorProb W (Equiv.refl (Fin 4 → Bool))) = 1 / 8 := by
    rw [hε_eq, avgBitErrorProb_def, Fin.sum_univ_four]
    norm_num [p]
  have hε_mem : ∀ i, inducedBitErrorProb W (Equiv.refl (Fin 4 → Bool)) i ∈ Set.Icc (0 : ℝ) 1 :=
    fun i ↦ ⟨inducedBitErrorProb_nonneg _ _ _, inducedBitErrorProb_le_one _ _ _⟩
  obtain ⟨hpos, hlt, _⟩ :=
    gmiHDDSWClosedForm_sixteen_lt_gmiHDDBW_of_le_one_eighth (δ := symbolErrorProb W)
      (by rw [hsym]; norm_num) hsym.le hε_mem havg.le
  have hstrict := gmiHDDBW_lt_gmiHdChaDBW_of_ne hε_mem (j := ⟨0, by decide⟩) (k := ⟨1, by decide⟩)
    (by rw [hε_eq]; simp [p])
  exact ⟨hsym, havg, hpos, hlt, hstrict⟩

end BitWiseVsSymbolWiseHDD

end Papers.arxiv_1705_07011
