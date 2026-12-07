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

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_1705_07011.DensityEvolution

/-!
# Counterexample to the Literal Appendix A MDS Weight Distribution Display of `arXiv:1705.07011v7`

This module formalizes a concrete counterexample to the literal unnumbered Reed–Solomon / MDS
weight distribution display in Appendix A of `CMH_finalversion_v02_arxive.tex`
(`arXiv:1705.07011v7`, lines 629–641; unnumbered in the compiled TeX under
`\mathtoolsset{showonlyrefs}` because it is not cross-referenced and its trailing `\yesnumber`
macro is undefined in the preamble; citing Kasami–Lin (1984), eq. (8)):

1. **`paperLiteralEq30`**: reproduces the literal Appendix A MDS weight distribution display of
   `CMH_finalversion_v02_arxive.tex` (lines 629–641), where `(q - 1)^i`, `(-1)^(i + j)`, and
   `\binom{i}{j}` appear with the density-evolution error count `i` in place of the codeword weight
   `\alpha`.
2. **Concrete `[3, 1, 3]_4` Reed–Solomon witness (`rsCodeGF4`)**: constructs the `[3, 1, 3]_4`
   Reed–Solomon evaluation code over `GaloisField 2 2` (`q = 4`, `t = 1`, length `q - 1 = 3`,
   dimension `1`, minimum Hamming distance `3`), verifies `TauCeti.IsMDS rsCodeGF4`, and proves:
   * `paperLiteralEq30_counterexample`: for `q = 4`, `t = 1`, `\alpha = 3`, `i = 1`,
     `paperLiteralEq30 4 1 3 1 = 0`, whereas the actual count of weight-`3` codewords in
     `rsCodeGF4` is `3`.
   * `mdsWeightDistribution_repaired_example`: the repaired formula `mdsWeightDistribution 4 1 3`
     evaluates to `3`, matching the exact weight-`3` codeword count of `rsCodeGF4`.

## Main declarations

* `Papers.arxiv_1705_07011.paperLiteralEq30`,
  `Papers.arxiv_1705_07011.paperLiteralEq30_def`.
* `Papers.arxiv_1705_07011.gf4EvalLocus`,
  `Papers.arxiv_1705_07011.injective_gf4EvalLocus`,
  `Papers.arxiv_1705_07011.rsCodeGF4`,
  `Papers.arxiv_1705_07011.isMDS_rsCodeGF4`,
  `Papers.arxiv_1705_07011.finrank_rsCodeGF4`,
  `Papers.arxiv_1705_07011.hammingMinDist_rsCodeGF4`.
* `Papers.arxiv_1705_07011.paperLiteralEq30_counterexample`,
  `Papers.arxiv_1705_07011.mdsWeightDistribution_repaired_example`.

## Source correspondence

* `CMH_finalversion_v02_arxive.tex`, Appendix A, unnumbered MDS weight distribution display
  (lines 629–641): `paperLiteralEq30`.

## Formalization notes

* Appendix A, unnumbered MDS weight distribution display (lines 629–641 of
  `CMH_finalversion_v02_arxive.tex`, `arXiv:1705.07011v7`): replacing `\alpha` by `i` in
  `(q - 1)^i`, `(-1)^(i + j)`, and `\binom{i}{j}` yields `0` at `(q, t, \alpha, i) = (4, 1, 3, 1)`
  instead of `3`. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset

namespace Papers.arxiv_1705_07011

/-- Literal reproduction of the misprinted weight-distribution formula in the source text,
where `(q - 1)^i`, `(-1)^(i + j)`, and `i.choose j` appear in place of `\alpha`. -/
def paperLiteralEq30 (q t alpha i : ℕ) : ℝ :=
  ((q - 1).choose alpha : ℝ) * (q : ℝ) ^ (-(2 * (t : ℤ))) * (((q - 1 : ℝ) ^ i)) +
    ((q - 1).choose alpha : ℝ) * (q : ℝ) ^ (-(2 * (t : ℤ))) *
      ∑ j ∈ Finset.range (2 * t + 1),
        ((-1 : ℝ) ^ (i + j)) * (i.choose j : ℝ) * ((q : ℝ) ^ (2 * t) - (q : ℝ) ^ j)

/-- Definitional unfolding of `paperLiteralEq30`. -/
theorem paperLiteralEq30_def (q t alpha i : ℕ) :
    paperLiteralEq30 q t alpha i =
      ((q - 1).choose alpha : ℝ) * (q : ℝ) ^ (-(2 * (t : ℤ))) * (((q - 1 : ℝ) ^ i)) +
        ((q - 1).choose alpha : ℝ) * (q : ℝ) ^ (-(2 * (t : ℤ))) *
          ∑ j ∈ Finset.range (2 * t + 1),
            ((-1 : ℝ) ^ (i + j)) * (i.choose j : ℝ) * ((q : ℝ) ^ (2 * t) - (q : ℝ) ^ j) :=
  rfl

/-- Finite type instance on `GaloisField 2 2` ($\mathrm{GF}(4)$). -/
local instance instFintypeGaloisFieldTwoTwo : Fintype (GaloisField 2 2) :=
  Fintype.ofFinite (GaloisField 2 2)

/-- Decidable equality instance on `GaloisField 2 2` ($\mathrm{GF}(4)$). -/
local instance instDecidableEqGaloisFieldTwoTwo : DecidableEq (GaloisField 2 2) :=
  Classical.decEq _

private theorem card_galoisField_two_two :
    Fintype.card (GaloisField 2 2) = 4 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card (p := 2) (n := 2) (by norm_num)]
  norm_num

/-- Existence of an injective 3-point evaluation locus in `GaloisField 2 2`. -/
theorem exists_injective_fin_three_galoisField_two_two :
    ∃ α : Fin 3 → GaloisField 2 2, Function.Injective α := by
  have hle : Fintype.card (Fin 3) ≤ Fintype.card (GaloisField 2 2) := by
    rw [Fintype.card_fin, card_galoisField_two_two]
    norm_num
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hle
  exact ⟨emb, emb.injective⟩

/-- An injective 3-point evaluation locus in `GaloisField 2 2` (of length `q - 1 = 3`). -/
def gf4EvalLocus : Fin 3 → GaloisField 2 2 :=
  Classical.choose exists_injective_fin_three_galoisField_two_two

/-- Injectivity of `gf4EvalLocus`. -/
theorem injective_gf4EvalLocus : Function.Injective gf4EvalLocus :=
  Classical.choose_spec exists_injective_fin_three_galoisField_two_two

/-- The `[3, 1, 3]_4` Reed–Solomon evaluation code over `GaloisField 2 2` (`q = 4`, `t = 1`). -/
def rsCodeGF4 : TauCeti.LinearCode (GaloisField 2 2) (Fin 3) :=
  TauCeti.reedSolomonCode gf4EvalLocus 1

/-- `rsCodeGF4` is Maximum Distance Separable (`IsMDS`). -/
theorem isMDS_rsCodeGF4 : TauCeti.IsMDS rsCodeGF4 :=
  TauCeti.isMDS_reedSolomonCode injective_gf4EvalLocus (by norm_num) (by simp)

/-- `rsCodeGF4` has dimension `1`. -/
theorem finrank_rsCodeGF4 : Module.finrank (GaloisField 2 2) rsCodeGF4 = 1 :=
  TauCeti.finrank_reedSolomonCode injective_gf4EvalLocus (by simp)

/-- `rsCodeGF4` has minimum Hamming distance `3`. -/
theorem hammingMinDist_rsCodeGF4 :
    (rsCodeGF4 : Set (Fin 3 → GaloisField 2 2)).hammingMinDist = 3 := by
  rw [rsCodeGF4, TauCeti.hammingMinDist_reedSolomonCode injective_gf4EvalLocus (by norm_num)
    (by simp)]
  simp

/-- **Counterexample to the literal source formula**: for `q = 4`, `t = 1`, `\alpha = 3`, `i = 1`,
`paperLiteralEq30 4 1 3 1 = 0`, whereas the `[3, 1, 3]_4` Reed–Solomon code `rsCodeGF4` over
`GaloisField 2 2` contains `3` codewords of Hamming weight `3`. -/
theorem paperLiteralEq30_counterexample :
    paperLiteralEq30 4 1 3 1 = 0 ∧
      ∀ [DecidablePred (· ∈ rsCodeGF4)],
        (((TauCeti.weightShell (Fin 3) (GaloisField 2 2) 3).filter (· ∈ rsCodeGF4)).card : ℝ) =
          3 := by
  constructor
  · rw [paperLiteralEq30_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  · intro _
    have hmds := card_weightShell_inter_mds_eq_mdsWeightDistribution
      (q := 4) (t := 1) (alpha := 3) (C := rsCodeGF4)
      card_galoisField_two_two (by norm_num) isMDS_rsCodeGF4
      (by rw [finrank_rsCodeGF4]) (by norm_num)
    rw [hmds, mdsWeightDistribution_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num

/-- **Verification of the repaired formula**: `mdsWeightDistribution 4 1 3 = 3`, matching the
exact weight-`3` codeword count of the `[3, 1, 3]_4` Reed–Solomon code `rsCodeGF4` over
`GaloisField 2 2`. -/
theorem mdsWeightDistribution_repaired_example :
    mdsWeightDistribution 4 1 3 = 3 ∧
      ∀ [DecidablePred (· ∈ rsCodeGF4)],
        (((TauCeti.weightShell (Fin 3) (GaloisField 2 2) 3).filter (· ∈ rsCodeGF4)).card : ℝ) =
          mdsWeightDistribution 4 1 3 := by
  constructor
  · rw [mdsWeightDistribution_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  · intro _
    exact card_weightShell_inter_mds_eq_mdsWeightDistribution
      (q := 4) (t := 1) (alpha := 3) (C := rsCodeGF4)
      card_galoisField_two_two (by norm_num) isMDS_rsCodeGF4
      (by rw [finrank_rsCodeGF4]) (by norm_num)

end Papers.arxiv_1705_07011
