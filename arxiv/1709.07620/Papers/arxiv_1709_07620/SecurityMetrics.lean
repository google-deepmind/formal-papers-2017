module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Musheer Ahmad, Akshay Chopra, "Chaotic
   Dynamic S Boxes Based Substitution Approach for Digital Images", arXiv:1709.07620v1,
   https://arxiv.org/abs/1709.07620. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.Real.Sqrt
public import PaperLib.Statistics.Dependence.Correlation
public import Papers.arxiv_1709_07620.ImageCipher
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cryptographic Security Metrics for `arXiv:1709.07620v1`

Formalization of the mathematical definitions and properties in Section 5 of Musheer Ahmad and
Akshay Chopra, *Chaotic Dynamic S Boxes Based Substitution Approach for Digital Images*
(`arXiv:1709.07620v1`):

- **Section 5.1 (Key Space, line 297)**: exact integer size
  `6 × 256 × 1000 × 10 × 2²⁵⁶ × (10¹⁴)⁴`, proved to satisfy `2⁴⁶⁵ < keySpaceSize < 2⁴⁶⁶`.
- **Section 5.2 (Pixels Auto-Correlation, Eqn. 3)**: Pearson correlation coefficient `ρ(x, y)`
  instantiated via `ProbabilityTheory.pearsonCorr` (`PaperLib.Statistics.Dependence.Correlation`)
  on the uniform empirical measure `uniformFinMeasure`, bridged to Eqn. (3) via
  `pearsonCorr_eq_eqn3`, with `pearsonVarNum x ≥ 0`, `pearsonVarNum x = 0 ↔ ∀ i j, x i = x j`
  (noting the zero-variance boundary for the constant Black image in Table 1), `[-1, 1]` bounds,
  symmetry, and `ρ(x, x) = 1` / `ρ(x, -x) = -1` for non-constant signals.
- **Section 5.3 (Image Entropy, Eqn. 4)**: empirical pixel distribution `imagePixelPMF` and
  Shannon entropy `imageEntropy` built directly on `Cslib.Probability.PMF.entropy`
  (`CslibFrontier.Probability.Entropy`), proving exact agreement with Eqn. (4), ideal uniform
  entropy `H(uniform) = 8` (`paper.md`, line 330), global bounds `0 ≤ H(p) ≤ 8`, uniqueness of
  the maximizer `H(p) = 8 ↔ p = PMF.uniformOfFintype (BitVec 8)`, zero entropy on constant
  images (Table 2, Black), and invariance of single-pixel entropy under bijective S-boxes.
- **Section 5.4 (Net Pixels Change Rate — NPCR, Eqn. 5)**: `npcr c₁ c₂ ∈ [0, 100]`, symmetry,
  exact characterizations `npcr = 0 ↔ c₁ = c₂` and `npcr = 100 ↔ ∀ i j, c₁ i j ≠ c₂ i j`,
  triangle inequality, and strict positivity after encrypting any two distinct plain-images.

## Main definitions

- `Papers.arxiv_1709_07620.keySpaceSize`: Section 5.1 key space cardinality.
- `Papers.arxiv_1709_07620.pearsonCovNum`, `pearsonVarNum`, `pearsonCorr`: Eqn. (3).
- `Papers.arxiv_1709_07620.imagePixelPMF`, `imageEntropy`: Eqn. (4) via `Cslib` entropy.
- `Papers.arxiv_1709_07620.pixelDiffIndicator`, `npcr`: Eqn. (5).

## Main results

- `Papers.arxiv_1709_07620.keySpaceSize_bounds`: `2⁴⁶⁵ < keySpaceSize < 2⁴⁶⁶`.
- `Papers.arxiv_1709_07620.pearsonCorr_mem_Icc`: `-1 ≤ pearsonCorr x y ≤ 1`.
- `Papers.arxiv_1709_07620.byteEntropy_uniform`, `byteEntropy_eq_eight_iff`: ideal entropy `8`
  achieved uniquely by the uniform distribution on `BitVec 8`.
- `Papers.arxiv_1709_07620.npcr_eq_zero_iff`, `npcr_triangle`, `npcr_encryptRound_pos_of_ne`:
  metric properties and encryption sensitivity of NPCR.
-/

public section

namespace Papers.arxiv_1709_07620

/-! ### Section 5.1: Key Space Size (Line 297) -/

/-- The secret key space size `6 × 256 × 1000 × 10 × 2²⁵⁶ × (10¹⁴)⁴` reported in `paper.md`,
Section 5.1, line 297. -/
def keySpaceSize : ℕ :=
  6 * 256 * 1000 * 10 * 2 ^ 256 * (10 ^ 14) ^ 4

/-- Exact dyadic bounds `2⁴⁶⁵ < keySpaceSize < 2⁴⁶⁶`, confirming `keySpaceSize ≈ 2⁴⁶⁵` (and
strictly exceeding `2⁴⁶⁵`, `paper.md`, Section 5.1, line 297). -/
theorem keySpaceSize_bounds : 2 ^ 465 < keySpaceSize ∧ keySpaceSize < 2 ^ 466 := by
  have hlow : 2 ^ 209 < 6 * 256 * 1000 * 10 * (10 ^ 14) ^ 4 := by norm_num
  have hhigh : 6 * 256 * 1000 * 10 * (10 ^ 14) ^ 4 < 2 ^ 210 := by norm_num
  have hpos : 0 < 2 ^ 256 := by positivity
  have hks : keySpaceSize = (6 * 256 * 1000 * 10 * (10 ^ 14) ^ 4) * 2 ^ 256 := by
    unfold keySpaceSize; ring
  rw [hks]
  constructor
  · calc
      2 ^ 465 = 2 ^ 209 * 2 ^ 256 := by rw [← pow_add]
      _ < (6 * 256 * 1000 * 10 * (10 ^ 14) ^ 4) * 2 ^ 256 :=
        Nat.mul_lt_mul_of_pos_right hlow hpos
  · calc
      (6 * 256 * 1000 * 10 * (10 ^ 14) ^ 4) * 2 ^ 256 < 2 ^ 210 * 2 ^ 256 :=
        Nat.mul_lt_mul_of_pos_right hhigh hpos
      _ = 2 ^ 466 := by rw [← pow_add]

/-! ### Section 5.2: Pixels Auto-Correlation (Eqn. 3) -/

/-- Numerator `N ∑ xᵢ yᵢ - (∑ xᵢ)(∑ yᵢ)` of the Pearson correlation formula (`paper.md`, Eqn. 3). -/
def pearsonCovNum {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  (N : ℝ) * (∑ i : Fin N, x i * y i) - (∑ i : Fin N, x i) * (∑ i : Fin N, y i)

/-- Unnormalized variance `N ∑ xᵢ² - (∑ xᵢ)²` appearing inside the square root of Eqn. (3). -/
def pearsonVarNum {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (N : ℝ) * (∑ i : Fin N, (x i) ^ 2) - (∑ i : Fin N, x i) ^ 2

/-- Uniform empirical probability measure on `Fin N` for `[NeZero N]`. -/
noncomputable def uniformFinMeasure (N : ℕ) [NeZero N] : MeasureTheory.Measure (Fin N) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin N)).toMeasure

private lemma isProbabilityMeasure_uniformFinMeasure (N : ℕ) [NeZero N] :
    MeasureTheory.IsProbabilityMeasure (uniformFinMeasure N) :=
  PMF.toMeasure.isProbabilityMeasure _

private lemma memLp_uniformFinMeasure {N : ℕ} [NeZero N] (f : Fin N → ℝ) :
    MeasureTheory.MemLp f 2 (uniformFinMeasure N) := by
  have : MeasureTheory.IsProbabilityMeasure (uniformFinMeasure N) :=
    isProbabilityMeasure_uniformFinMeasure N
  have hmeas : MeasureTheory.AEStronglyMeasurable f (uniformFinMeasure N) :=
    (measurable_of_finite f).aestronglyMeasurable
  refine MeasureTheory.MemLp.of_bound hmeas (∑ i : Fin N, ‖f i‖)
    (Filter.Eventually.of_forall fun i ↦ ?_)
  exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (f j)) (Finset.mem_univ i)

private lemma integral_uniformFinMeasure {N : ℕ} [NeZero N] (f : Fin N → ℝ) :
    ∫ i, f i ∂(uniformFinMeasure N) = (∑ i : Fin N, f i) / (N : ℝ) := by
  have : MeasureTheory.IsProbabilityMeasure (uniformFinMeasure N) :=
    isProbabilityMeasure_uniformFinMeasure N
  rw [MeasureTheory.integral_fintype ((memLp_uniformFinMeasure f).integrable (by norm_num))]
  have hreal : ∀ i : Fin N, (uniformFinMeasure N).real {i} = (N : ℝ)⁻¹ := by
    intro i
    rw [MeasureTheory.Measure.real, uniformFinMeasure,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
    simp [ENNReal.toReal_inv]
  simp only [hreal, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]

private lemma covariance_uniformFinMeasure {N : ℕ} [NeZero N] (x y : Fin N → ℝ) :
    ProbabilityTheory.covariance x y (uniformFinMeasure N) =
      pearsonCovNum x y / (N : ℝ) ^ 2 := by
  have : MeasureTheory.IsProbabilityMeasure (uniformFinMeasure N) :=
    isProbabilityMeasure_uniformFinMeasure N
  rw [ProbabilityTheory.covariance_eq_sub
    (memLp_uniformFinMeasure x) (memLp_uniformFinMeasure y)]
  rw [show ∫ i, (x * y) i ∂uniformFinMeasure N = (∑ i : Fin N, x i * y i) / (N : ℝ) from
    integral_uniformFinMeasure (fun i ↦ x i * y i)]
  rw [integral_uniformFinMeasure x, integral_uniformFinMeasure y]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold pearsonCovNum
  field_simp

private lemma variance_uniformFinMeasure {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    ProbabilityTheory.variance x (uniformFinMeasure N) =
      pearsonVarNum x / (N : ℝ) ^ 2 := by
  rw [← ProbabilityTheory.covariance_self (memLp_uniformFinMeasure x).aemeasurable,
    covariance_uniformFinMeasure]
  unfold pearsonCovNum pearsonVarNum
  simp_rw [sq]

/-- Pearson correlation coefficient `ρ(x, y)` (`paper.md`, Section 5.2, Eqn. 3),
instantiated via `ProbabilityTheory.pearsonCorr` (`PaperLib.Statistics.Dependence.Correlation`)
on the uniform empirical measure over `Fin N` (and `0` when `N = 0`). -/
noncomputable def pearsonCorr {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  if h : 0 < N then
    have : NeZero N := ⟨h.ne'⟩
    ProbabilityTheory.pearsonCorr x y (uniformFinMeasure N)
  else 0

private theorem two_mul_pearsonCovNum {N : ℕ} (x y : Fin N → ℝ) :
    2 * pearsonCovNum x y = ∑ i : Fin N, ∑ j : Fin N, (x i - x j) * (y i - y j) := by
  have hexpand : ∀ i j : Fin N,
      (x i - x j) * (y i - y j) = x i * y i - x i * y j - x j * y i + x j * y j :=
    fun i j ↦ by ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin N, ∑ _j : Fin N, x i * y i) = (N : ℝ) * ∑ i : Fin N, x i * y i := by
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, mul_comm]
  have h2 : (∑ i : Fin N, ∑ j : Fin N, x i * y j) =
      (∑ i : Fin N, x i) * (∑ j : Fin N, y j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]
  have h3 : (∑ i : Fin N, ∑ j : Fin N, x j * y i) =
      (∑ j : Fin N, x j) * (∑ i : Fin N, y i) := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
  have h4 : (∑ _i : Fin N, ∑ j : Fin N, x j * y j) = (N : ℝ) * ∑ j : Fin N, x j * y j := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2, h3, h4]
  unfold pearsonCovNum
  ring

private theorem two_mul_pearsonVarNum {N : ℕ} (x : Fin N → ℝ) :
    2 * pearsonVarNum x = ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 2 := by
  have hcov : pearsonVarNum x = pearsonCovNum x x := by
    unfold pearsonVarNum pearsonCovNum
    simp only [sq]
  rw [hcov, two_mul_pearsonCovNum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The variance factor `N ∑ xᵢ² - (∑ xᵢ)²` in Eqn. (3) is always nonnegative. -/
theorem pearsonVarNum_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ pearsonVarNum x := by
  have h := two_mul_pearsonVarNum x
  have hsum : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Formalization note for Table 1 (Black image): `pearsonVarNum x = 0` holds if and only if
`x` is constant (in which case the denominator of Eqn. 3 vanishes). -/
theorem pearsonVarNum_eq_zero_iff {N : ℕ} (x : Fin N → ℝ) :
    pearsonVarNum x = 0 ↔ ∀ i j : Fin N, x i = x j := by
  constructor
  · intro h0 i j
    have hsum : (∑ a : Fin N, ∑ b : Fin N, (x a - x b) ^ 2) = 0 := by
      rw [← two_mul_pearsonVarNum, h0, mul_zero]
    have hi : (∑ b : Fin N, (x i - x b) ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
    have hij : (x i - x j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · intro hconst
    have hsum : (∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [hconst i j, sub_self]; norm_num
    linarith [two_mul_pearsonVarNum x]

/-- Cauchy–Schwarz inequality for Pearson covariance and variance numerators. -/
theorem pearsonCovNum_sq_le {N : ℕ} (x y : Fin N → ℝ) :
    (pearsonCovNum x y) ^ 2 ≤ pearsonVarNum x * pearsonVarNum y := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin N × Fin N)))
    (f := fun p : Fin N × Fin N ↦ x p.1 - x p.2)
    (g := fun p : Fin N × Fin N ↦ y p.1 - y p.2)
  have hprod : ∀ f : Fin N × Fin N → ℝ,
      (∑ p : Fin N × Fin N, f p) = ∑ i : Fin N, ∑ j : Fin N, f (i, j) := fun f ↦
    Fintype.sum_prod_type f
  rw [hprod, hprod, hprod, ← two_mul_pearsonCovNum, ← two_mul_pearsonVarNum,
    ← two_mul_pearsonVarNum] at hcs
  nlinarith

/-- Exact equivalence between `pearsonCorr` (defined via `ProbabilityTheory.pearsonCorr`) and the
explicit sum formula of Eqn. (3) (`paper.md`, Section 5.2). -/
theorem pearsonCorr_eq_eqn3 {N : ℕ} (x y : Fin N → ℝ) :
    pearsonCorr x y = pearsonCovNum x y / Real.sqrt (pearsonVarNum x * pearsonVarNum y) := by
  by_cases hN : 0 < N
  · have : NeZero N := ⟨hN.ne'⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    simp only [pearsonCorr, hN, ↓reduceDIte, ProbabilityTheory.pearsonCorr_def,
      covariance_uniformFinMeasure, variance_uniformFinMeasure]
    rw [Real.sqrt_div (pearsonVarNum_nonneg x), Real.sqrt_div (pearsonVarNum_nonneg y),
      Real.sqrt_sq hN_pos.le]
    have hmul : (Real.sqrt (pearsonVarNum x) / (N : ℝ)) *
        (Real.sqrt (pearsonVarNum y) / (N : ℝ)) =
        Real.sqrt (pearsonVarNum x * pearsonVarNum y) / (N : ℝ) ^ 2 := by
      rw [div_mul_div_comm, ← Real.sqrt_mul (pearsonVarNum_nonneg x), sq]
    rw [hmul, div_div_div_cancel_right₀ (pow_ne_zero 2 hN_pos.ne')]
  · have hN0 : N = 0 := Nat.eq_zero_of_not_pos hN
    subst hN0
    simp [pearsonCorr, pearsonCovNum]

/-- Pearson correlation is symmetric: `ρ(x, y) = ρ(y, x)`. -/
theorem pearsonCorr_symm {N : ℕ} (x y : Fin N → ℝ) : pearsonCorr x y = pearsonCorr y x := by
  by_cases hN : 0 < N
  · simp only [pearsonCorr, hN, ↓reduceDIte, ProbabilityTheory.pearsonCorr_comm]
  · simp [pearsonCorr, hN]

/-- Pearson correlation always lies in `[-1, 1]` (`paper.md`, Section 5.2, Eqn. 3). -/
theorem pearsonCorr_mem_Icc {N : ℕ} (x y : Fin N → ℝ) :
    pearsonCorr x y ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases hN : 0 < N
  · have : NeZero N := ⟨hN.ne'⟩
    have : MeasureTheory.IsProbabilityMeasure (uniformFinMeasure N) :=
      isProbabilityMeasure_uniformFinMeasure N
    simpa [pearsonCorr, hN] using
      ProbabilityTheory.pearsonCorr_mem_Icc
        (memLp_uniformFinMeasure x) (memLp_uniformFinMeasure y)
  · simp [pearsonCorr, hN]

/-- Any non-constant signal has self-correlation `ρ(x, x) = 1`. -/
theorem pearsonCorr_self {N : ℕ} {x : Fin N → ℝ} (hnc : ∃ i j : Fin N, x i ≠ x j) :
    pearsonCorr x x = 1 := by
  have hN : 0 < N := by obtain ⟨i, _⟩ := hnc; exact Fin.pos i
  have : NeZero N := ⟨hN.ne'⟩
  have hv_ne : pearsonVarNum x ≠ 0 := by
    intro h0
    obtain ⟨i, j, hij⟩ := hnc
    exact hij ((pearsonVarNum_eq_zero_iff x).mp h0 i j)
  have hv_pos : 0 < pearsonVarNum x := lt_of_le_of_ne (pearsonVarNum_nonneg x) hv_ne.symm
  have hVar_pos : 0 < ProbabilityTheory.variance x (uniformFinMeasure N) := by
    rw [variance_uniformFinMeasure]
    exact div_pos hv_pos (by positivity)
  simpa [pearsonCorr, hN] using
    ProbabilityTheory.pearsonCorr_self (memLp_uniformFinMeasure x) hVar_pos

/-- Any non-constant signal satisfies `ρ(x, -x) = -1`. -/
theorem pearsonCorr_neg_self {N : ℕ} {x : Fin N → ℝ} (hnc : ∃ i j : Fin N, x i ≠ x j) :
    pearsonCorr x (-x) = -1 := by
  have hN : 0 < N := by obtain ⟨i, _⟩ := hnc; exact Fin.pos i
  have : NeZero N := ⟨hN.ne'⟩
  have hv_ne : pearsonVarNum x ≠ 0 := by
    intro h0
    obtain ⟨i, j, hij⟩ := hnc
    exact hij ((pearsonVarNum_eq_zero_iff x).mp h0 i j)
  have hv_pos : 0 < pearsonVarNum x := lt_of_le_of_ne (pearsonVarNum_nonneg x) hv_ne.symm
  have hVar_pos : 0 < ProbabilityTheory.variance x (uniformFinMeasure N) := by
    rw [variance_uniformFinMeasure]
    exact div_pos hv_pos (by positivity)
  simpa [pearsonCorr, hN] using
    ProbabilityTheory.pearsonCorr_neg_self (memLp_uniformFinMeasure x) hVar_pos

/-! ### Section 5.3: Image Shannon Entropy (Eqn. 4, via `Cslib.Probability.PMF.entropy`) -/

/-- Empirical gray-level probability distribution of a nonempty `M × N` 8-bit image. -/
noncomputable def imagePixelPMF {M N : ℕ} [NeZero M] [NeZero N] (img : Image M N) :
    PMF (BitVec 8) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin M × Fin N)).map (fun rc ↦ img rc.1 rc.2)

/-- Image Shannon entropy `H(S)` in bits (`paper.md`, Section 5.3, Eqn. 4), instantiated directly
via `Cslib.Probability.PMF.entropy`. -/
noncomputable def imageEntropy {M N : ℕ} [NeZero M] [NeZero N] (img : Image M N) : ℝ :=
  Cslib.Probability.PMF.entropy (imagePixelPMF img)

/-- Exact equivalence with Eqn. (4) (`paper.md`, line 326):
`H(p) = - ∑_{s : BitVec 8} p(s) log₂ p(s)`. -/
theorem byteEntropy_eq_neg_sum (p : PMF (BitVec 8)) :
    Cslib.Probability.PMF.entropy p =
      -∑ s : BitVec 8, (p s).toReal * Real.logb 2 (p s).toReal := by
  rw [Cslib.Probability.PMF.entropy_eq_sum_surprisal]
  simp only [Cslib.Probability.PMF.surprisal, mul_neg, Finset.sum_neg_distrib]

/-- Ideal uniform entropy (`paper.md`, Section 5.3, line 330): a uniform 8-bit source over
`2⁸ = 256` gray levels has exact Shannon entropy `H = 8` bits. -/
theorem byteEntropy_uniform :
    Cslib.Probability.PMF.entropy (Cslib.Probability.PMF.uniformOfFintype (BitVec 8)) = 8 := by
  rw [Cslib.Probability.PMF.entropy_uniform]
  have hcard : (Fintype.card (BitVec 8) : ℝ) = (2 : ℝ) ^ (8 : ℝ) := by
    rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]; norm_num
  rw [hcard, Real.logb_rpow (by norm_num) (by norm_num)]

/-- Every 8-bit distribution has Shannon entropy in `[0, 8]` bits. -/
theorem byteEntropy_mem_Icc (p : PMF (BitVec 8)) :
    Cslib.Probability.PMF.entropy p ∈ Set.Icc (0 : ℝ) 8 := by
  refine ⟨Cslib.Probability.PMF.entropy_nonneg p, ?_⟩
  have hle := Cslib.Probability.PMF.entropy_le_log_card p
  have hcard : (Fintype.card (BitVec 8) : ℝ) = (2 : ℝ) ^ (8 : ℝ) := by
    rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]; norm_num
  rw [hcard, Real.logb_rpow (by norm_num) (by norm_num)] at hle
  exact hle

/-- Every nonempty `M × N` image has Shannon entropy in `[0, 8]` bits. -/
theorem imageEntropy_mem_Icc {M N : ℕ} [NeZero M] [NeZero N] (img : Image M N) :
    imageEntropy img ∈ Set.Icc (0 : ℝ) 8 :=
  byteEntropy_mem_Icc (imagePixelPMF img)

/-- A constant image (such as the all-black plain-image in `paper.md`, Table 2) has entropy `0`. -/
theorem imageEntropy_const {M N : ℕ} [NeZero M] [NeZero N] (c : BitVec 8) :
    imageEntropy (Matrix.of fun (_ : Fin M) (_ : Fin N) ↦ c) = 0 := by
  unfold imageEntropy imagePixelPMF
  have hmap : (Cslib.Probability.PMF.uniformOfFintype (Fin M × Fin N)).map (fun _ ↦ c) =
      PMF.pure c :=
    PMF.map_const _ c
  simpa [Matrix.of_apply] using congrArg Cslib.Probability.PMF.entropy hmap

/-- Applying any bijective S-box pixelwise preserves single-pixel histogram entropy (illustrating
why fixed S-box substitution alone cannot increase single-pixel entropy on constant regions). -/
theorem imageEntropy_map_bijective {M N : ℕ} [NeZero M] [NeZero N] (img : Image M N)
    {s : BitVec 8 → BitVec 8} (hs : Function.Bijective s) :
    imageEntropy (img.map s) = imageEntropy img := by
  unfold imageEntropy imagePixelPMF
  have hcomp : (fun rc : Fin M × Fin N ↦ (img.map s) rc.1 rc.2) =
      s ∘ (fun rc : Fin M × Fin N ↦ img rc.1 rc.2) := rfl
  rw [hcomp, ← PMF.map_comp]
  exact Cslib.Probability.PMF.entropy_map_of_injective _ hs.injective

/-- Strict maximality of ideal entropy `8`: an 8-bit distribution achieves `H(p) = 8` if and only
if it is the uniform distribution on all `256` gray levels (`paper.md`, Section 5.3, line 330). -/
theorem byteEntropy_eq_eight_iff (p : PMF (BitVec 8)) :
    Cslib.Probability.PMF.entropy p = 8 ↔
      p = Cslib.Probability.PMF.uniformOfFintype (BitVec 8) := by
  constructor
  · intro h8
    set u : ℝ := (256 : ℝ)⁻¹
    have hu_pos : 0 < u := by positivity
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsum_p : ∑ s : BitVec 8, (p s).toReal = 1 := Cslib.Probability.PMF.sum_toReal p
    have hsum_u : ∑ _s : BitVec 8, u = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec, u]
      norm_num
    -- Gibbs term `g s = (u - p s) - p s * log (u / p s)` is ≥ 0, with equality iff `p s = u`.
    let g (s : BitVec 8) : ℝ :=
      (u - (p s).toReal) - (p s).toReal * Real.log (u / (p s).toReal)
    have hg_nonneg : ∀ s : BitVec 8, 0 ≤ g s := by
      intro s
      dsimp only [g]
      by_cases hps : (p s).toReal = 0
      · simp only [hps, zero_mul, sub_zero]
        exact hu_pos.le
      · have hp_pos : 0 < (p s).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hps)
        have hlog_le : Real.log (u / (p s).toReal) ≤ u / (p s).toReal - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hu_pos hp_pos)
        have hmul := mul_le_mul_of_nonneg_left hlog_le hp_pos.le
        have hsimp : (p s).toReal * (u / (p s).toReal - 1) = u - (p s).toReal := by
          field_simp [hp_pos.ne']
        linarith
    have hsum_log : (∑ s : BitVec 8, (p s).toReal * Real.log (u / (p s).toReal)) =
        (Cslib.Probability.PMF.entropy p - 8) * Real.log 2 := by
      have hterm : ∀ s : BitVec 8,
          (p s).toReal * Real.log (u / (p s).toReal) =
            (p s).toReal * Real.log u + Real.negMulLog (p s).toReal := by
        intro s
        by_cases hps : (p s).toReal = 0
        · simp [hps, Real.negMulLog]
        · rw [Real.log_div hu_pos.ne' hps, Real.negMulLog]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_p, one_mul]
      have hlogu : Real.log u = -8 * Real.log 2 := by
        have hu_eq : u = ((2 : ℝ) ^ (8 : ℕ))⁻¹ := by norm_num [u]
        rw [hu_eq, Real.log_inv, Real.log_pow]
        ring
      have hent := Cslib.Probability.PMF.entropy_eq_sum p
      rw [hlogu, hent]
      field_simp [hlog2_pos.ne']
      ring
    have hsum_g : ∑ s : BitVec 8, g s = 0 := by
      simp only [g, Finset.sum_sub_distrib, hsum_u, hsum_p, hsum_log, h8]
      ring
    have hpt : ∀ s : BitVec 8, (p s).toReal = u := by
      intro s
      have hgs : g s = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hg_nonneg a).mp hsum_g s (Finset.mem_univ s)
      dsimp only [g] at hgs
      by_cases hps : (p s).toReal = 0
      · simp only [hps, zero_mul, sub_zero] at hgs
        linarith
      · have hp_pos : 0 < (p s).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hps)
        have hlog_eq : Real.log (u / (p s).toReal) = u / (p s).toReal - 1 := by
          have : (p s).toReal * Real.log (u / (p s).toReal) =
              (p s).toReal * (u / (p s).toReal - 1) := by
            have hsimp : (p s).toReal * (u / (p s).toReal - 1) = u - (p s).toReal := by
              field_simp [hp_pos.ne']
            linarith
          exact mul_left_cancel₀ hp_pos.ne' this
        have hdiv1 : u / (p s).toReal = 1 := by
          by_contra hne
          have hlt := Real.log_lt_sub_one_of_pos (div_pos hu_pos hp_pos) hne
          linarith
        exact ((div_eq_one_iff_eq hp_pos.ne').mp hdiv1).symm
    ext s
    have htop : p s ≠ ⊤ := PMF.apply_ne_top p s
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, ← FinEnum.card_eq_fintypeCard,
      FinEnum.card_bitVec]
    have hu_enn : ENNReal.ofReal u = ((2 ^ 8 : ℕ) : ENNReal)⁻¹ := by
      rw [show u = ((2 ^ 8 : ℕ) : ℝ)⁻¹ by norm_num [u],
        ENNReal.ofReal_inv_of_pos (by positivity)]
      simp
    rw [← hu_enn, ← hpt s, ENNReal.ofReal_toReal htop]
  · rintro rfl
    exact byteEntropy_uniform

/-! ### Section 5.4: Net Pixels Change Rate — NPCR (Eqn. 5) -/

/-- Binary pixel difference indicator `D(i, j)` (`1` if `c₁ i j ≠ c₂ i j`, else `0`, `paper.md`,
Section 5.4, line 346). -/
def pixelDiffIndicator {M N : ℕ} (c₁ c₂ : Image M N) (i : Fin M) (j : Fin N) : ℕ :=
  if c₁ i j ≠ c₂ i j then 1 else 0

/-- Net Pixels Change Rate `NPCR(c₁, c₂) = (∑ D(i, j) / (M × N)) × 100` (`paper.md`, Section 5.4,
Eqn. 5). -/
noncomputable def npcr {M N : ℕ} (c₁ c₂ : Image M N) : ℝ :=
  ((∑ i : Fin M, ∑ j : Fin N, (pixelDiffIndicator c₁ c₂ i j : ℝ)) / ((M * N : ℕ) : ℝ)) * 100

/-- NPCR is symmetric in the two cipher-images. -/
theorem npcr_symm {M N : ℕ} (c₁ c₂ : Image M N) : npcr c₁ c₂ = npcr c₂ c₁ := by
  unfold npcr pixelDiffIndicator
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : c₁ i j = c₂ i j
  · simp [h]
  · simp [h, Ne.symm h]

/-- NPCR is always nonnegative. -/
theorem npcr_nonneg {M N : ℕ} (c₁ c₂ : Image M N) : 0 ≤ npcr c₁ c₂ := by
  unfold npcr
  apply mul_nonneg _ (by norm_num)
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- NPCR is always at most `100` percent. -/
theorem npcr_le_hundred {M N : ℕ} (c₁ c₂ : Image M N) : npcr c₁ c₂ ≤ 100 := by
  unfold npcr
  by_cases hMN : M * N = 0
  · rw [hMN]; norm_num
  · have hpos : (0 : ℝ) < ((M * N : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hMN)
    have hsum_le : (∑ i : Fin M, ∑ j : Fin N, (pixelDiffIndicator c₁ c₂ i j : ℝ)) ≤
        ((M * N : ℕ) : ℝ) := by
      have h1 : ∀ i : Fin M, (∑ j : Fin N, (pixelDiffIndicator c₁ c₂ i j : ℝ)) ≤ (N : ℝ) := by
        intro i
        calc
          (∑ j : Fin N, (pixelDiffIndicator c₁ c₂ i j : ℝ)) ≤ ∑ _j : Fin N, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ by unfold pixelDiffIndicator; split_ifs <;> norm_num
          _ = (N : ℝ) := by simp
      calc
        (∑ i : Fin M, ∑ j : Fin N, (pixelDiffIndicator c₁ c₂ i j : ℝ)) ≤
            ∑ _i : Fin M, (N : ℝ) := Finset.sum_le_sum fun i _ ↦ h1 i
        _ = ((M * N : ℕ) : ℝ) := by simp [Nat.cast_mul]
    have hdiv : (∑ i : Fin M, ∑ j : Fin N, (pixelDiffIndicator c₁ c₂ i j : ℝ)) /
        ((M * N : ℕ) : ℝ) ≤ 1 := (div_le_one hpos).mpr hsum_le
    linarith

/-- On nonempty `M × N` images, `NPCR(c₁, c₂) = 0` if and only if `c₁ = c₂`. -/
theorem npcr_eq_zero_iff {M N : ℕ} [NeZero M] [NeZero N] (c₁ c₂ : Image M N) :
    npcr c₁ c₂ = 0 ↔ c₁ = c₂ := by
  have hMN : (0 : ℝ) < ((M * N : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos M) (NeZero.pos N))
  unfold npcr
  constructor
  · intro h0
    have hsum : (∑ i : Fin M, ∑ j : Fin N, (pixelDiffIndicator c₁ c₂ i j : ℝ)) = 0 := by
      have hdiv : (∑ i : Fin M, ∑ j : Fin N, (pixelDiffIndicator c₁ c₂ i j : ℝ)) /
          ((M * N : ℕ) : ℝ) = 0 := by linarith
      exact (div_eq_zero_iff.mp hdiv).resolve_right hMN.ne'
    funext i j
    have hi : (∑ b : Fin N, (pixelDiffIndicator c₁ c₂ i b : ℝ)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ Nat.cast_nonneg _).mp hsum i (Finset.mem_univ i)
    have hij : (pixelDiffIndicator c₁ c₂ i j : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ Nat.cast_nonneg _).mp hi j (Finset.mem_univ j)
    unfold pixelDiffIndicator at hij
    by_contra hne
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte] at hij
    norm_num at hij
  · rintro rfl
    have hsum : (∑ i : Fin M, ∑ j : Fin N, (pixelDiffIndicator c₁ c₁ i j : ℝ)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        simp [pixelDiffIndicator]
    rw [hsum, zero_div, zero_mul]

/-- On nonempty `M × N` images, `NPCR(c₁, c₂) = 100` if and only if every pixel differs. -/
theorem npcr_eq_hundred_iff {M N : ℕ} [NeZero M] [NeZero N] (c₁ c₂ : Image M N) :
    npcr c₁ c₂ = 100 ↔ ∀ i j, c₁ i j ≠ c₂ i j := by
  have hMN : (0 : ℝ) < ((M * N : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos M) (NeZero.pos N))
  unfold npcr
  constructor
  · intro h100 i j
    have hsum : (∑ a : Fin M, ∑ b : Fin N, (pixelDiffIndicator c₁ c₂ a b : ℝ)) =
        ((M * N : ℕ) : ℝ) := by
      have hdiv : (∑ a : Fin M, ∑ b : Fin N, (pixelDiffIndicator c₁ c₂ a b : ℝ)) /
          ((M * N : ℕ) : ℝ) = 1 := by linarith
      exact (div_eq_one_iff_eq hMN.ne').mp hdiv
    have hdiff : (∑ a : Fin M, ∑ b : Fin N, (1 - (pixelDiffIndicator c₁ c₂ a b : ℝ))) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsum, Nat.cast_mul, sub_self]
    have hnn : ∀ a : Fin M, ∀ b : Fin N, 0 ≤ 1 - (pixelDiffIndicator c₁ c₂ a b : ℝ) := by
      intro a b; unfold pixelDiffIndicator; split_ifs <;> norm_num
    have hi : (∑ b : Fin N, (1 - (pixelDiffIndicator c₁ c₂ i b : ℝ))) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ hnn a b).mp hdiff i (Finset.mem_univ i)
    have hij : 1 - (pixelDiffIndicator c₁ c₂ i j : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hnn i b).mp hi j (Finset.mem_univ j)
    unfold pixelDiffIndicator at hij
    by_contra heq
    have hnot : ¬ (c₁ i j ≠ c₂ i j) := not_not.mpr heq
    simp only [hnot, ↓reduceIte] at hij
    norm_num at hij
  · intro hall
    have hsum : (∑ i : Fin M, ∑ j : Fin N, (pixelDiffIndicator c₁ c₂ i j : ℝ)) =
        ((M * N : ℕ) : ℝ) := by
      have h1 : ∀ i j, (pixelDiffIndicator c₁ c₂ i j : ℝ) = 1 := fun i j ↦ by
        unfold pixelDiffIndicator; simp only [hall i j, ne_eq, not_false_eq_true, ↓reduceIte]
        norm_num
      simp [h1, Nat.cast_mul]
    rw [hsum, div_self hMN.ne', one_mul]

/-- NPCR satisfies the triangle inequality (being proportional to normalized Hamming distance). -/
theorem npcr_triangle {M N : ℕ} (c₁ c₂ c₃ : Image M N) :
    npcr c₁ c₃ ≤ npcr c₁ c₂ + npcr c₂ c₃ := by
  unfold npcr
  rw [← add_mul, ← add_div]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  unfold pixelDiffIndicator
  by_cases h12 : c₁ i j = c₂ i j
  · by_cases h23 : c₂ i j = c₃ i j
    · simp [h12, h23]
    · simp [h12, h23]
  · simp only [h12, ne_eq, not_false_eq_true, ↓reduceIte, Nat.cast_one]
    split_ifs <;> norm_num

/-- Encrypting any two distinct `M × N` plain-images (e.g., differing in a single pixel) produces
cipher-images with strictly positive NPCR `≥ 100 / (M · N)` after a single round. -/
theorem npcr_encryptRound_pos_of_ne {M N : ℕ} [NeZero M] [NeZero N]
    (key : CipherKey) (r : ℕ) {p₁ p₂ : Image M N} (hne : p₁ ≠ p₂) :
    100 / ((N * M : ℕ) : ℝ) ≤ npcr (encryptRound key r p₁) (encryptRound key r p₂) ∧
      0 < npcr (encryptRound key r p₁) (encryptRound key r p₂) := by
  have hcne : encryptRound key r p₁ ≠ encryptRound key r p₂ := by
    intro heq
    apply hne
    have h := congrArg (decryptRound key r) heq
    rwa [decryptRound_encryptRound, decryptRound_encryptRound] at h
  have hex : ∃ i : Fin N, ∃ j : Fin M,
      encryptRound key r p₁ i j ≠ encryptRound key r p₂ i j := by
    by_contra hall
    push Not at hall
    apply hcne
    funext i j
    exact hall i j
  obtain ⟨i₀, j₀, hij⟩ := hex
  have hsum_ge : (1 : ℝ) ≤
      ∑ i : Fin N, ∑ j : Fin M,
        (pixelDiffIndicator (encryptRound key r p₁) (encryptRound key r p₂) i j : ℝ) := by
    have hinner : (1 : ℝ) ≤
        ∑ j : Fin M,
          (pixelDiffIndicator (encryptRound key r p₁) (encryptRound key r p₂) i₀ j : ℝ) := by
      have hsingle := Finset.single_le_sum
        (f := fun j : Fin M ↦
          (pixelDiffIndicator (encryptRound key r p₁) (encryptRound key r p₂) i₀ j : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j₀)
      have h1 : (pixelDiffIndicator (encryptRound key r p₁)
          (encryptRound key r p₂) i₀ j₀ : ℝ) = 1 := by
        unfold pixelDiffIndicator; simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]; norm_num
      linarith
    have houter := Finset.single_le_sum
      (f := fun i : Fin N ↦ ∑ j : Fin M,
        (pixelDiffIndicator (encryptRound key r p₁) (encryptRound key r p₂) i j : ℝ))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i₀)
    linarith
  have hNM : (0 : ℝ) < ((N * M : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos N) (NeZero.pos M))
  have hge : 100 / ((N * M : ℕ) : ℝ) ≤ npcr (encryptRound key r p₁) (encryptRound key r p₂) := by
    unfold npcr
    rw [div_mul_eq_mul_div]
    have hmul : (100 : ℝ) ≤
        (∑ i : Fin N, ∑ j : Fin M,
          (pixelDiffIndicator (encryptRound key r p₁) (encryptRound key r p₂) i j : ℝ)) * 100 := by
      linarith
    exact div_le_div_of_nonneg_right hmul hNM.le
  exact ⟨hge, lt_of_lt_of_le (div_pos (by norm_num) hNM) hge⟩

end Papers.arxiv_1709_07620
