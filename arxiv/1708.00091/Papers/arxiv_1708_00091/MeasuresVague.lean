module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Arthur J. Parzygnat, "Discrete probabilistic and algebraic
dynamics: a stochastic commutative Gelfand-Naimark Theorem", arXiv:1708.00091
(v2), https://arxiv.org/abs/1708.00091. Original paper copyright (c) 2017 Arthur
J. Parzygnat, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.Fourier.IdempotentMeasure.ComplexRadon
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Analysis.CStarAlgebra.State.Space
public import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Complex Measures, Vague Topology, Regular Probability Measures, and Semicontinuity

Formalization of Sections 4.1–4.2 of Arthur J. Parzygnat, "Discrete probabilistic and algebraic
dynamics: a stochastic commutative Gelfand-Naimark Theorem" (`arXiv:1708.00091v2`).

## Main declarations

* `dyadicInterval`, `dyadicCoeff`, `dyadicLevelSet`, `dyadicSimpleFunc`: explicit dyadic
  simple-function approximation from below for nonnegative bounded measurable functions, with
  exact partition refinement and coefficient bounds.
* `PolarDecomp.tvNormSeminorm`, `PolarDecomp.tvNormSeminorm_eq_zero_iff`: total-variation norm
  `μ ↦ |μ|(Y)` making `ComplexMeasure Y` a normed complex vector space.
* `PolarDecomp.polarPhase`, `PolarDecomp.exists_polar_decomp`,
  `PolarDecomp.norm_integral_le_integral_norm_variation`: polar decomposition of an arbitrary
  complex Borel measure `μ : ComplexMeasure Y` with everywhere unit-modulus phase, and integral
  norm bound.
* `tvWeightedSeminorm`: total-variation weighted seminorm `μ ↦ ∫ y, ‖φ y‖ ∂|μ|` on
  `ComplexMeasure Y`.
* `unitIntervalErratumSeq`, `tendsto_unitIntervalErratumSeq_weakStar`,
  `tvWeightedSeminorm_unitIntervalErratumSeq_eq_two`, `tvWeightedTopology_ne_vagueTopology`:
  disproof of the paper's claim that `{tvWeightedSeminorm φ}` generates the vague (weak-*)
  topology on `ComplexMeasure unitInterval`.
* `complexMeasureToWeakDual`, `vagueSeminorm`, `vagueTopology`,
  `vagueTopology_eq_induced_weakDual`, `regularSubmodule_vagueTopology_eq_induced_weakDual`,
  `vague_tendsto_iff_forall_integral_tendsto`: repaired vague seminorm family `μ ↦ ‖∫ φ dμ‖` on
  `ComplexMeasure Y`, matching `WeakDual ℂ C(Y, ℂ)`, and characterization of vague convergence.
* `RegProbMeas`, `RegProbMeas.regProbMeasHomeomorphStateSpace`,
  `RegProbMeas.equivProbabilityMeasureOfFinite`: regular Borel probability measures, their
  canonical homeomorphism onto `TauCeti.stateSpace C(Y, ℂ)` (yielding `CompactSpace` and
  `T2Space`), and equality with all probability measures on finite discrete spaces.
* `exists_continuous_unitInterval_of_isClosed_subset_isOpen`,
  `lowerSemicontinuous_indicator_one_of_isOpen`, `upperSemicontinuous_indicator_one_of_isClosed`,
  `lowerSemicontinuous_eq_sSup_continuousMap`, `upperSemicontinuous_eq_sInf_continuousMap`,
  `lintegral_ofReal_eq_iSup_continuousMap`, `integral_eq_sSup_continuousMap`: Urysohn's lemma on
  compact Hausdorff spaces, semicontinuous approximation by continuous functions, and integral
  approximation for regular measures.

## Source correspondence

* `states_arXiv_v2.tex` (Sections 4.1–4.2):
  * Definition 4.2: `MeasureTheory.ComplexMeasure`,
    `MeasureTheory.VectorMeasure.regularSubmodule`, `RegProbMeas`
  * Definition 4.6: `MeasureTheory.SimpleFunc`, `MeasureTheory.lintegral`,
    `lintegral_dyadicSimpleFunc`, `integral_dyadicSimpleFunc`
  * Lemma 4.10: `dyadicSimpleFunc`, `dyadicSimpleFunc_nonneg`,
    `monotone_dyadicSimpleFunc`, `dyadicSimpleFunc_le`, `tendsto_dyadicSimpleFunc`
  * Equation (4.13): `dyadicLevelSet_eq_union`, `dyadicLevelSet_disjoint_split`
  * Equation (4.14): `dyadicCoeff_le_min`
  * Section 4.1 total-variation norm (lines 3831–3843): `PolarDecomp.tvNormSeminorm`,
    `PolarDecomp.tvNormSeminorm_eq_zero_iff`
  * Theorem 4.23: `PolarDecomp.exists_polar_decomp`
  * Lemma 4.26: `PolarDecomp.norm_integral_le_integral_norm_variation`
  * Proposition 4.29: `tvWeightedSeminorm`
  * Notation 4.47: `RegProbMeas`, `RegProbMeas.regProbMeasHomeomorphStateSpace`,
    `RegProbMeas.equivProbabilityMeasureOfFinite`
  * Lemma 4.49: `exists_continuous_unitInterval_of_isClosed_subset_isOpen`
  * Proposition 4.51: `lowerSemicontinuous_indicator_one_of_isOpen`,
    `upperSemicontinuous_indicator_one_of_isClosed`, `lowerSemicontinuous_eq_sSup_continuousMap`,
    `upperSemicontinuous_eq_sInf_continuousMap`
  * Corollary 4.54: `lintegral_ofReal_eq_iSup_continuousMap`,
    `integral_eq_sSup_continuousMap`

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexOrder ENNReal NNReal

namespace Papers.arxiv_1708_00091

/-! ### Dyadic simple-function approximation -/

section DyadicApprox

/-- Left child index `2 * i` in `Fin (2 ^ (n + 1))` for `i : Fin (2 ^ n)`. -/
abbrev dyadicLeftIdx {n : ℕ} (i : Fin (2 ^ n)) : Fin (2 ^ (n + 1)) :=
  ⟨2 * i.1, by have hi := i.isLt; rw [pow_succ']; omega⟩

/-- Right child index `2 * i + 1` in `Fin (2 ^ (n + 1))` for `i : Fin (2 ^ n)`. -/
abbrev dyadicRightIdx {n : ℕ} (i : Fin (2 ^ n)) : Fin (2 ^ (n + 1)) :=
  ⟨2 * i.1 + 1, by have hi := i.isLt; rw [pow_succ']; omega⟩

/-- The `i`-th dyadic subinterval `F_{n, i}` of `[0, M]` at level `n`. -/
def dyadicInterval (M : ℝ) (n : ℕ) (i : Fin (2 ^ n)) : Set ℝ :=
  if (i : ℕ) + 1 < 2 ^ n then
    Set.Ico ((i : ℝ) * M / 2 ^ n) (((i : ℕ) + 1 : ℝ) * M / 2 ^ n)
  else
    Set.Icc ((i : ℝ) * M / 2 ^ n) (((i : ℕ) + 1 : ℝ) * M / 2 ^ n)

/-- The `i`-th dyadic coefficient `s_{n, i} = i * M / 2^n` at level `n`. -/
def dyadicCoeff (M : ℝ) (n : ℕ) (i : Fin (2 ^ n)) : ℝ := (i : ℝ) * M / 2 ^ n

/-- The `i`-th dyadic level set `E_{n, i} = φ⁻¹(F_{n, i})` at level `n`. -/
def dyadicLevelSet {Z : Type*} (φ : Z → ℝ) (M : ℝ) (n : ℕ) (i : Fin (2 ^ n)) : Set Z :=
  φ ⁻¹' dyadicInterval M n i

theorem dyadicInterval_def (M : ℝ) (n : ℕ) (i : Fin (2 ^ n)) :
    dyadicInterval M n i =
      if (i : ℕ) + 1 < 2 ^ n then
        Set.Ico ((i : ℝ) * M / 2 ^ n) (((i : ℕ) + 1 : ℝ) * M / 2 ^ n)
      else
        Set.Icc ((i : ℝ) * M / 2 ^ n) (((i : ℕ) + 1 : ℝ) * M / 2 ^ n) := rfl

theorem dyadicCoeff_def (M : ℝ) (n : ℕ) (i : Fin (2 ^ n)) :
    dyadicCoeff M n i = (i : ℝ) * M / 2 ^ n := rfl

theorem dyadicLevelSet_def {Z : Type*} (φ : Z → ℝ) (M : ℝ) (n : ℕ) (i : Fin (2 ^ n)) :
    dyadicLevelSet φ M n i = φ ⁻¹' dyadicInterval M n i := rfl

@[simp]
theorem dyadicCoeff_nonneg {M : ℝ} (hM : 0 ≤ M) (n : ℕ) (i : Fin (2 ^ n)) :
    0 ≤ dyadicCoeff M n i := by
  rw [dyadicCoeff_def]; positivity

theorem measurableSet_dyadicInterval (M : ℝ) (n : ℕ) (i : Fin (2 ^ n)) :
    MeasurableSet (dyadicInterval M n i) := by
  rw [dyadicInterval_def]; split_ifs <;> simp

theorem measurableSet_dyadicLevelSet {Z : Type*} [MeasurableSpace Z]
    {φ : Z → ℝ} (hφ : Measurable φ) (M : ℝ) (n : ℕ) (i : Fin (2 ^ n)) :
    MeasurableSet (dyadicLevelSet φ M n i) :=
  hφ (measurableSet_dyadicInterval M n i)

private lemma dyadicEndpoint_mono (M : ℝ) (hM : 0 ≤ M) (n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (a : ℝ) * M / 2 ^ n ≤ (b : ℝ) * M / 2 ^ n := by gcongr

private lemma dyadicEndpoint_double (M : ℝ) (n k : ℕ) :
    ((2 * k : ℕ) : ℝ) * M / 2 ^ (n + 1) = (k : ℝ) * M / 2 ^ n := by
  push_cast; rw [pow_succ']; ring

theorem dyadicInterval_subset_Icc {M : ℝ} (hM : 0 ≤ M) (n : ℕ) (i : Fin (2 ^ n)) :
    dyadicInterval M n i ⊆ Set.Icc 0 M := fun x hx ↦ by
  have hle : ((i : ℕ) + 1 : ℝ) * M / 2 ^ n ≤ M := by
    have hi : ((i : ℕ) + 1 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast i.isLt
    calc ((i : ℕ) + 1 : ℝ) * M / 2 ^ n ≤ (2 ^ n : ℝ) * M / 2 ^ n := by gcongr
      _ = M := by field_simp
  have h0 : 0 ≤ (i : ℝ) * M / 2 ^ n := by positivity
  rw [dyadicInterval_def] at hx
  split_ifs at hx
  · exact ⟨h0.trans hx.1, hx.2.le.trans hle⟩
  · exact ⟨h0.trans hx.1, hx.2.trans hle⟩

theorem pairwiseDisjoint_dyadicInterval {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    Pairwise fun i j ↦ Disjoint (dyadicInterval M n i) (dyadicInterval M n j) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hi_lt : (i : ℕ) + 1 < 2 ^ n := lt_of_le_of_lt hlt j.isLt
  have hj_ge : ((i : ℕ) + 1 : ℝ) * M / 2 ^ n ≤ (j : ℝ) * M / 2 ^ n := by
    simpa [Nat.succ_eq_add_one] using dyadicEndpoint_mono M hM n (Nat.succ_le_of_lt hlt)
  rw [dyadicInterval_def] at hxi hxj
  split_ifs at hxi hxj <;> linarith [hxi.2, hxj.1]

theorem iUnion_dyadicInterval {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    (⋃ i : Fin (2 ^ n), dyadicInterval M n i) = Set.Icc 0 M := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun i ↦ dyadicInterval_subset_Icc hM n i) ?_
  intro x ⟨hx0, hxM⟩
  by_cases hx_eq : x = M
  · have hpow : 0 < 2 ^ n := pow_pos (by decide) n
    let i : Fin (2 ^ n) := ⟨2 ^ n - 1, Nat.sub_lt hpow zero_lt_one⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    have hi_top : ((i : ℕ) + 1 : ℝ) * M / 2 ^ n = M := by
      have : (i : ℕ) + 1 = 2 ^ n := Nat.sub_add_cancel hpow
      rw [← Nat.cast_add_one, this]; push_cast; field_simp
    have hi_bot : (i : ℝ) * M / 2 ^ n ≤ M := by
      have hi_le : (i : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast i.isLt.le
      calc (i : ℝ) * M / 2 ^ n ≤ (2 ^ n : ℝ) * M / 2 ^ n := by gcongr
        _ = M := by field_simp
    rw [dyadicInterval_def]; split_ifs with h
    · exfalso; simp [i] at h; omega
    · rw [hi_top, hx_eq]; exact ⟨hi_bot, le_rfl⟩
  · have hMpos : 0 < M := hx0.trans_lt (lt_of_le_of_ne hxM hx_eq)
    set y : ℝ := x * 2 ^ n / M
    have hy0 : 0 ≤ y := by positivity
    have hy_lt : y < ((2 ^ n : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hMpos, Nat.cast_pow]
      simpa [mul_comm] using mul_lt_mul_of_pos_right (lt_of_le_of_ne hxM hx_eq)
        (by positivity : (0 : ℝ) < 2 ^ n)
    let i : Fin (2 ^ n) := ⟨Nat.floor y, by
      rw [← Nat.cast_lt (α := ℝ)]; exact (Nat.floor_le hy0).trans_lt hy_lt⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    have hlow : (i : ℝ) * M / 2 ^ n ≤ x := by
      rw [div_le_iff₀ (by positivity)]
      simpa [i, y, mul_assoc, div_mul_cancel₀ _ hMpos.ne'] using
        (mul_le_mul_iff_of_pos_right hMpos).mpr (Nat.floor_le hy0)
    have hhigh : x < ((i : ℕ) + 1 : ℝ) * M / 2 ^ n := by
      rw [lt_div_iff₀ (by positivity)]
      simpa [i, y, mul_assoc, div_mul_cancel₀ _ hMpos.ne'] using
        (mul_lt_mul_iff_of_pos_right hMpos).mpr (Nat.lt_floor_add_one y)
    rw [dyadicInterval_def]; split_ifs <;> [exact ⟨hlow, hhigh⟩; exact ⟨hlow, hhigh.le⟩]

theorem dyadicInterval_eq_union {M : ℝ} (hM : 0 ≤ M) (n : ℕ) (i : Fin (2 ^ n)) :
    dyadicInterval M n i =
      dyadicInterval M (n + 1) (dyadicLeftIdx i) ∪
      dyadicInterval M (n + 1) (dyadicRightIdx i) := by
  have h01 := dyadicEndpoint_mono M hM (n + 1) (Nat.le_succ (2 * i.1))
  have h12 := dyadicEndpoint_mono M hM (n + 1) (Nat.le_succ (2 * i.1 + 1))
  have hL_eq := dyadicEndpoint_double M n i.1
  have hR_eq : ((2 * i.1 + 2 : ℕ) : ℝ) * M / 2 ^ (n + 1) = ((i : ℕ) + 1 : ℝ) * M / 2 ^ n := by
    rw [show 2 * i.1 + 2 = 2 * (i.1 + 1) by omega, dyadicEndpoint_double, Nat.cast_add,
      Nat.cast_one]
  have h01' := hL_eq ▸ h01
  have h12' := h12.trans_eq hR_eq
  have hL_lt : (dyadicLeftIdx i : ℕ) + 1 < 2 ^ (n + 1) := by
    change 2 * i.1 + 1 < 2 ^ (n + 1); have := i.isLt; rw [pow_succ']; omega
  have hcastR : (((dyadicRightIdx i : ℕ) + 1 : ℝ) * M / 2 ^ (n + 1)) =
      ((i : ℕ) + 1 : ℝ) * M / 2 ^ n := by
    rw [show ((dyadicRightIdx i : ℕ) + 1 : ℝ) = ((2 * i.1 + 2 : ℕ) : ℝ) by simp; ring, hR_eq]
  rw [dyadicInterval_def, dyadicInterval_def, dyadicInterval_def,
    show ((dyadicLeftIdx i : ℕ) : ℝ) * M / 2 ^ (n + 1) = (i : ℝ) * M / 2 ^ n from
      by simpa [dyadicLeftIdx] using hL_eq,
    show (((dyadicLeftIdx i : ℕ) + 1 : ℝ) * M / 2 ^ (n + 1)) =
      ((2 * i.1 + 1 : ℕ) : ℝ) * M / 2 ^ (n + 1) by simp [Nat.cast_add],
    show ((dyadicRightIdx i : ℕ) : ℝ) * M / 2 ^ (n + 1) =
      ((2 * i.1 + 1 : ℕ) : ℝ) * M / 2 ^ (n + 1) by simp [Nat.cast_add], hcastR]
  simp only [hL_lt, ↓reduceIte]
  by_cases hi : (i : ℕ) + 1 < 2 ^ n
  · have hR_lt : (dyadicRightIdx i : ℕ) + 1 < 2 ^ (n + 1) := by
      change 2 * i.1 + 1 + 1 < 2 ^ (n + 1); rw [pow_succ']; omega
    simp only [hi, hR_lt, ↓reduceIte]
    exact (Set.Ico_union_Ico_eq_Ico h01' h12').symm
  · have hR_not : ¬ ((dyadicRightIdx i : ℕ) + 1 < 2 ^ (n + 1)) := by
      change ¬ (2 * i.1 + 1 + 1 < 2 ^ (n + 1)); have := i.isLt; rw [pow_succ']; omega
    simp only [hi, hR_not, ↓reduceIte]
    exact (Set.Ico_union_Icc_eq_Icc h01' h12').symm

/-- Exact dyadic partition refinement identity (Equation (4.13)):
`E_{n, i} = E_{n+1, 2i} ∪ E_{n+1, 2i+1}`. -/
theorem dyadicLevelSet_eq_union {Z : Type*} (φ : Z → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (n : ℕ) (i : Fin (2 ^ n)) :
    dyadicLevelSet φ M n i =
      dyadicLevelSet φ M (n + 1) (dyadicLeftIdx i) ∪
      dyadicLevelSet φ M (n + 1) (dyadicRightIdx i) := by
  simp only [dyadicLevelSet_def, ← Set.preimage_union, dyadicInterval_eq_union hM n i]

/-- Disjointness of the two pieces in `E_{n, i} = E_{n+1, 2i} ∪ E_{n+1, 2i+1}`
(Equation (4.13)). -/
theorem dyadicLevelSet_disjoint_split {Z : Type*} (φ : Z → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (n : ℕ) (i : Fin (2 ^ n)) :
    Disjoint
      (dyadicLevelSet φ M (n + 1) (dyadicLeftIdx i))
      (dyadicLevelSet φ M (n + 1) (dyadicRightIdx i)) := by
  have hne : dyadicLeftIdx i ≠ dyadicRightIdx i := by
    intro h; have := congrArg Fin.val h; change 2 * i.1 = 2 * i.1 + 1 at this; omega
  exact (pairwiseDisjoint_dyadicInterval hM (n + 1) hne).preimage φ

theorem dyadicLevelSet_pairwiseDisjoint {Z : Type*} (φ : Z → ℝ) {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    Pairwise fun i j ↦ Disjoint (dyadicLevelSet φ M n i) (dyadicLevelSet φ M n j) := fun _ _ hij ↦
  (pairwiseDisjoint_dyadicInterval hM n hij).preimage φ

theorem dyadicLevelSet_iUnion {Z : Type*} {φ : Z → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ z, 0 ≤ φ z ∧ φ z ≤ M) (n : ℕ) :
    (⋃ i : Fin (2 ^ n), dyadicLevelSet φ M n i) = Set.univ := by
  ext z
  simp only [Set.mem_iUnion, dyadicLevelSet_def, Set.mem_preimage, Set.mem_univ, iff_true]
  have hz : φ z ∈ Set.Icc 0 M := hbound z
  rwa [← iUnion_dyadicInterval hM n, Set.mem_iUnion] at hz

/-- Coefficient refinement inequality (Equation (4.14)):
`s_{n, i} ≤ min s_{n+1, 2i} s_{n+1, 2i+1}`. -/
theorem dyadicCoeff_le_min {M : ℝ} (hM : 0 ≤ M) (n : ℕ) (i : Fin (2 ^ n)) :
    dyadicCoeff M n i ≤
      min (dyadicCoeff M (n + 1) (dyadicLeftIdx i))
          (dyadicCoeff M (n + 1) (dyadicRightIdx i)) := by
  have hleft : dyadicCoeff M (n + 1) (dyadicLeftIdx i) = dyadicCoeff M n i := by
    simpa [dyadicCoeff_def] using dyadicEndpoint_double M n i.1
  have hright : dyadicCoeff M n i ≤ dyadicCoeff M (n + 1) (dyadicRightIdx i) := by
    rw [← hleft, dyadicCoeff_def, dyadicCoeff_def]
    exact dyadicEndpoint_mono M hM (n + 1) (Nat.le_succ _)
  exact le_min hleft.ge hright

/-- Explicit `n`-th dyadic simple function `s_n = ∑ i, s_{n, i} χ_{E_{n, i}}` approximating a
nonnegative bounded measurable function `φ` (Lemma 4.10). -/
def dyadicSimpleFunc {Z : Type*} [MeasurableSpace Z]
    (φ : Z → ℝ) (hφ : Measurable φ) (M : ℝ) (n : ℕ) : SimpleFunc Z ℝ :=
  ∑ i : Fin (2 ^ n),
    dyadicCoeff M n i •
      SimpleFunc.piecewise (dyadicLevelSet φ M n i)
        (measurableSet_dyadicLevelSet hφ M n i)
        (SimpleFunc.const Z (1 : ℝ)) 0

private lemma simpleFunc_sum_apply {Z ι : Type*} [MeasurableSpace Z]
    (s : Finset ι) (f : ι → SimpleFunc Z ℝ) (z : Z) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem dyadicSimpleFunc_apply {Z : Type*} [MeasurableSpace Z]
    (φ : Z → ℝ) (hφ : Measurable φ) (M : ℝ) (n : ℕ) (z : Z) :
    dyadicSimpleFunc φ hφ M n z =
      ∑ i : Fin (2 ^ n),
        (dyadicLevelSet φ M n i).indicator (fun _ ↦ dyadicCoeff M n i) z := by
  classical
  rw [dyadicSimpleFunc, simpleFunc_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_apply, smul_eq_mul, SimpleFunc.piecewise_apply, SimpleFunc.const_apply,
    FunLike.coe_zero, Pi.zero_apply, Set.indicator_apply]
  split_ifs <;> simp

theorem dyadicSimpleFunc_apply_of_mem {Z : Type*} [MeasurableSpace Z]
    {φ : Z → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : 0 ≤ M) (n : ℕ)
    {i : Fin (2 ^ n)} {z : Z} (hz : z ∈ dyadicLevelSet φ M n i) :
    dyadicSimpleFunc φ hφ M n z = dyadicCoeff M n i := by
  rw [dyadicSimpleFunc_apply]
  rw [Finset.sum_eq_single i]
  · rw [Set.indicator_of_mem hz]
  · intro j _ hji
    rw [Set.indicator_of_notMem (Set.disjoint_right.mp
      (dyadicLevelSet_pairwiseDisjoint φ hM n hji) hz)]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma exists_mem_dyadicLevelSet {Z : Type*} {φ : Z → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ z, 0 ≤ φ z ∧ φ z ≤ M) (n : ℕ) (z : Z) :
    ∃ i : Fin (2 ^ n), z ∈ dyadicLevelSet φ M n i :=
  Set.mem_iUnion.mp ((dyadicLevelSet_iUnion hM hbound n).symm ▸ Set.mem_univ z)

/-- Nonnegativity of `dyadicSimpleFunc` when `0 ≤ M`. -/
theorem dyadicSimpleFunc_nonneg {Z : Type*} [MeasurableSpace Z]
    (φ : Z → ℝ) (hφ : Measurable φ) {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    0 ≤ dyadicSimpleFunc φ hφ M n := fun z ↦ by
  rw [dyadicSimpleFunc_apply]
  exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ dyadicCoeff_nonneg hM n i) _

/-- Pointwise lower-approximation bound `dyadicSimpleFunc φ hφ M n z ≤ φ z`. -/
theorem dyadicSimpleFunc_le {Z : Type*} [MeasurableSpace Z]
    {φ : Z → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ z, 0 ≤ φ z ∧ φ z ≤ M) (n : ℕ) (z : Z) :
    dyadicSimpleFunc φ hφ M n z ≤ φ z := by
  obtain ⟨i, hi⟩ := exists_mem_dyadicLevelSet hM hbound n z
  rw [dyadicSimpleFunc_apply_of_mem hφ hM n hi, dyadicCoeff_def]
  rw [dyadicLevelSet_def, Set.mem_preimage, dyadicInterval_def] at hi
  split_ifs at hi <;> exact hi.1

/-- Pointwise error bound `φ z - dyadicSimpleFunc φ hφ M n z ≤ M / 2 ^ n`. -/
theorem dyadicSimpleFunc_sub_le {Z : Type*} [MeasurableSpace Z]
    {φ : Z → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ z, 0 ≤ φ z ∧ φ z ≤ M) (n : ℕ) (z : Z) :
    φ z - dyadicSimpleFunc φ hφ M n z ≤ M / 2 ^ n := by
  obtain ⟨i, hi⟩ := exists_mem_dyadicLevelSet hM hbound n z
  rw [dyadicSimpleFunc_apply_of_mem hφ hM n hi, dyadicCoeff_def]
  rw [dyadicLevelSet_def, Set.mem_preimage, dyadicInterval_def] at hi
  have hle : φ z ≤ ((i : ℕ) + 1 : ℝ) * M / 2 ^ n := by
    split_ifs at hi
    · exact hi.2.le
    · exact hi.2
  have hdiff : ((i : ℕ) + 1 : ℝ) * M / 2 ^ n - (i : ℝ) * M / 2 ^ n = M / 2 ^ n := by ring
  linarith

/-- Monotonicity of the dyadic simple-function sequence
(Lemma 4.10). -/
theorem monotone_dyadicSimpleFunc {Z : Type*} [MeasurableSpace Z]
    {φ : Z → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ z, 0 ≤ φ z ∧ φ z ≤ M) :
    Monotone (dyadicSimpleFunc φ hφ M) := by
  refine monotone_nat_of_le_succ fun n z ↦ ?_
  obtain ⟨i, hi⟩ := exists_mem_dyadicLevelSet hM hbound n z
  rw [dyadicSimpleFunc_apply_of_mem hφ hM n hi]
  rw [dyadicLevelSet_eq_union φ hM n i] at hi
  rcases hi with hL | hR
  · rw [dyadicSimpleFunc_apply_of_mem hφ hM (n + 1) hL]
    exact (dyadicCoeff_le_min hM n i).trans (min_le_left _ _)
  · rw [dyadicSimpleFunc_apply_of_mem hφ hM (n + 1) hR]
    exact (dyadicCoeff_le_min hM n i).trans (min_le_right _ _)

/-- Pointwise convergence of the dyadic simple-function sequence to `φ`
(Lemma 4.10). -/
theorem tendsto_dyadicSimpleFunc {Z : Type*} [MeasurableSpace Z]
    {φ : Z → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ z, 0 ≤ φ z ∧ φ z ≤ M) (z : Z) :
    Tendsto (fun n ↦ dyadicSimpleFunc φ hφ M n z) atTop (𝓝 (φ z)) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have htend : Tendsto (fun n : ℕ ↦ M * ((2 : ℝ)⁻¹ ^ n)) atTop (𝓝 (M * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [mul_zero] at htend
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := dyadicSimpleFunc_le hφ hM hbound n z
  have h2 := dyadicSimpleFunc_sub_le hφ hM hbound n z
  have h3 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h3
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
  calc φ z - dyadicSimpleFunc φ hφ M n z ≤ M / 2 ^ n := h2
    _ = M * (2 : ℝ)⁻¹ ^ n := by rw [div_eq_mul_inv, inv_pow]
    _ < ε := h3

/-- Simple-function `lintegral` formula for `dyadicSimpleFunc` (Definition 4.6). -/
theorem lintegral_dyadicSimpleFunc {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) {φ : Z → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    ∫⁻ z, ENNReal.ofReal (dyadicSimpleFunc φ hφ M n z) ∂μ =
      ∑ i : Fin (2 ^ n), ENNReal.ofReal (dyadicCoeff M n i) * μ (dyadicLevelSet φ M n i) := by
  have h_eq : (fun z ↦ ENNReal.ofReal (dyadicSimpleFunc φ hφ M n z)) =
      fun z ↦ ∑ i : Fin (2 ^ n),
        (dyadicLevelSet φ M n i).indicator (fun _ ↦ ENNReal.ofReal (dyadicCoeff M n i)) z := by
    ext z; rw [dyadicSimpleFunc_apply, ENNReal.ofReal_sum_of_nonneg]
    · exact Finset.sum_congr rfl fun i _ ↦ by by_cases hz : z ∈ dyadicLevelSet φ M n i <;> simp [hz]
    · exact fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ dyadicCoeff_nonneg hM n i) _
  rw [h_eq, lintegral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lintegral_indicator (measurableSet_dyadicLevelSet hφ M n i), lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  · exact fun i _ ↦ measurable_const.indicator (measurableSet_dyadicLevelSet hφ M n i)

/-- Bochner integral formula for `dyadicSimpleFunc` (Definition 4.6). -/
theorem integral_dyadicSimpleFunc {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] {φ : Z → ℝ} (hφ : Measurable φ) (M : ℝ) (n : ℕ) :
    ∫ z, dyadicSimpleFunc φ hφ M n z ∂μ =
      ∑ i : Fin (2 ^ n), dyadicCoeff M n i * μ.real (dyadicLevelSet φ M n i) := by
  have h_eq : (fun z ↦ dyadicSimpleFunc φ hφ M n z) =
      fun z ↦ ∑ i : Fin (2 ^ n),
        (dyadicLevelSet φ M n i).indicator (fun _ ↦ dyadicCoeff M n i) z := by
    ext z; exact dyadicSimpleFunc_apply φ hφ M n z
  rw [h_eq, integral_finsetSum _ fun i _ ↦
    (integrable_const _).indicator (measurableSet_dyadicLevelSet hφ M n i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_dyadicLevelSet hφ M n i), smul_eq_mul, mul_comm]

end DyadicApprox

/-! ### Complex measures, total variation norm, polar decomposition, and integral bound -/

namespace PolarDecomp

section ArbitraryComplexMeasure

variable {Y : Type*} [MeasurableSpace Y]

/-- Total-variation norm on `ComplexMeasure Y` as a complex seminorm (`μ ↦ |μ|(Y)`,
Section 4.1, `states_arXiv_v2.tex`, lines 3831–3839). -/
def tvNormSeminorm : Seminorm ℂ (ComplexMeasure Y) :=
  Seminorm.of (fun μ ↦ μ.variation.real Set.univ)
    (fun μ ν ↦ by
      rw [measureReal_def, measureReal_def, measureReal_def,
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
        (VectorMeasure.variation_add_le Set.univ))
    (fun c μ ↦ by
      rw [measureReal_def, measureReal_def, VectorMeasure.variation_smul, smul_apply,
        ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm])

@[simp] theorem tvNormSeminorm_apply (μ : ComplexMeasure Y) :
    tvNormSeminorm μ = μ.variation.real Set.univ := rfl

/-- Definiteness of `tvNormSeminorm` on `ComplexMeasure Y`: `|μ|(Y) = 0 ↔ μ = 0`
(making `(ComplexMeasure Y, tvNormSeminorm)` a normed complex vector space). -/
theorem tvNormSeminorm_eq_zero_iff (μ : ComplexMeasure Y) :
    tvNormSeminorm μ = 0 ↔ μ = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp [tvNormSeminorm_apply]⟩
  rw [tvNormSeminorm_apply, measureReal_def, ENNReal.toReal_eq_zero_iff] at h
  exact VectorMeasure.variation_eq_zero.mp
    (Measure.measure_univ_eq_zero.mp (h.resolve_right (measure_ne_top _ _)))

/-- Everywhere unit-modulus polar phase `h : Y → ℂ` for an arbitrary complex measure
`μ : ComplexMeasure Y`, obtained by modifying `μ.scalarRNDeriv μ.variation` to `1` on the
`|μ|`-null measurable set `{y | ‖μ.scalarRNDeriv μ.variation y‖ ≠ 1}`
(Theorem 4.23). -/
def polarPhase (μ : ComplexMeasure Y) (y : Y) : ℂ := by
  classical
  exact if y ∈ {z | ‖μ.scalarRNDeriv μ.variation z‖ = 1} then μ.scalarRNDeriv μ.variation y else 1

/-- Measurability of the modified polar phase `polarPhase μ`. -/
theorem measurable_polarPhase (μ : ComplexMeasure Y) : Measurable (polarPhase μ) := by
  classical
  exact Measurable.ite
    ((VectorMeasure.measurable_scalarRNDeriv μ μ.variation).norm (measurableSet_singleton 1))
    (VectorMeasure.measurable_scalarRNDeriv μ μ.variation) measurable_const

/-- `polarPhase μ` has modulus `1` at every point `y : Y`. -/
theorem norm_polarPhase_eq_one (μ : ComplexMeasure Y) (y : Y) : ‖polarPhase μ y‖ = 1 := by
  classical
  rw [polarPhase]; split_ifs with h <;> [exact h; exact norm_one]

/-- `polarPhase μ` agrees with `μ.scalarRNDeriv μ.variation` almost everywhere with respect to
`μ.variation`. -/
theorem polarPhase_ae_eq_scalarRNDeriv (μ : ComplexMeasure Y) :
    polarPhase μ =ᵐ[μ.variation] μ.scalarRNDeriv μ.variation := by
  classical
  filter_upwards [VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one μ] with y hy
  exact ite_eq_left hy

/-- **Polar decomposition for complex measures** (Theorem 4.23):
for every complex measure `μ : ComplexMeasure Y`, there exists a measurable function `h : Y → ℂ`
with `‖h y‖ = 1` everywhere such that `μ(E) = ∫ y in E, h y ∂|μ|` for every measurable set `E`. -/
theorem exists_polar_decomp (μ : ComplexMeasure Y) :
    ∃ h : Y → ℂ, Measurable h ∧ (∀ y, ‖h y‖ = 1) ∧
      ∀ E : Set Y, MeasurableSet E → μ E = ∫ y in E, h y ∂μ.variation := by
  refine ⟨polarPhase μ, measurable_polarPhase μ, norm_polarPhase_eq_one μ, fun E hE ↦ ?_⟩
  have hwd : μ.variation.withDensityᵥ (μ.scalarRNDeriv μ.variation) = μ :=
    VectorMeasure.withDensityᵥ_scalarRNDeriv μ μ.variation Measure.AbsolutelyContinuous.rfl
  conv_lhs => rw [← hwd]
  rw [withDensityᵥ_apply (VectorMeasure.integrable_scalarRNDeriv μ μ.variation) hE]
  exact setIntegral_congr_ae hE ((polarPhase_ae_eq_scalarRNDeriv μ).symm.mono fun y hy _ ↦ hy)

end ArbitraryComplexMeasure

section IntegralBound

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]

/-- **Integral norm bound for complex Borel measures** (Lemma 4.26):
`‖∫ φ dμ‖ ≤ ∫ ‖φ‖ d|μ|` for every `μ : ComplexMeasure Y` and `φ : C(Y, ℂ)`. -/
theorem norm_integral_le_integral_norm_variation (μ : ComplexMeasure Y) (φ : C(Y, ℂ)) :
    ‖∫ᵛ y, φ y ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ ≤ ∫ y, ‖φ y‖ ∂μ.variation := by
  have hwd : μ.variation.withDensityᵥ (μ.scalarRNDeriv μ.variation) = μ :=
    VectorMeasure.withDensityᵥ_scalarRNDeriv μ μ.variation Measure.AbsolutelyContinuous.rfl
  conv_lhs => rw [← hwd]
  rw [VectorMeasure.integral_mul_withDensityᵥ
    (VectorMeasure.integrable_scalarRNDeriv μ μ.variation)]
  calc ‖∫ y, φ y * μ.scalarRNDeriv μ.variation y ∂μ.variation‖
      ≤ ∫ y, ‖φ y * μ.scalarRNDeriv μ.variation y‖ ∂μ.variation := norm_integral_le_integral_norm _
    _ = ∫ y, ‖φ y‖ ∂μ.variation := integral_congr_ae <| by
        filter_upwards [VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one μ] with y hy
        rw [norm_mul, hy, mul_one]

end IntegralBound

section RegularBridge

open MeasureTheory.ComplexRadon

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Total variation measure of `toDualLinearIsometryEquiv μ` equals
`(μ : ComplexMeasure Y).variation`. -/
theorem totalVariationMeasure_toDualLinearIsometryEquiv
    (μ : VectorMeasure.regularSubmodule Y ℂ) :
    totalVariationMeasure (toDualLinearIsometryEquiv μ) = (μ : ComplexMeasure Y).variation := by
  have hcm_eq : (μ : ComplexMeasure Y) =
      (totalVariationMeasure (toDualLinearIsometryEquiv μ)).withDensityᵥ
        (rnPhase (toDualLinearIsometryEquiv μ)) := by
    have hreg1 : (μ : ComplexMeasure Y).variation.Regular :=
      VectorMeasure.mem_regularSubmodule.mp μ.2
    have hfin : IsFiniteMeasure ((totalVariationMeasure (toDualLinearIsometryEquiv μ)).withDensity
        fun x ↦ ‖rnPhase (toDualLinearIsometryEquiv μ) x‖ₑ) :=
      isFiniteMeasure_withDensity (integrable_rnPhase _).2.ne
    have hreg2 : ((totalVariationMeasure (toDualLinearIsometryEquiv μ)).withDensityᵥ
        (rnPhase (toDualLinearIsometryEquiv μ))).variation.Regular := by
      rw [Measure.variation_withDensityᵥ (integrable_rnPhase _)]
      exact (withDensity_absolutelyContinuous _ _).regular
    refine VectorMeasure.ext_of_integral_eq_on_continuousMap fun f ↦ ?_
    rw [VectorMeasure.integral_mul_withDensityᵥ (integrable_rnPhase _),
      ← apply_eq_integral_rnPhase (toDualLinearIsometryEquiv μ) f, toDualLinearIsometryEquiv_apply]
  conv_rhs => rw [hcm_eq]
  rw [Measure.variation_withDensityᵥ (integrable_rnPhase _)]
  have hae : (fun x ↦ ‖rnPhase (toDualLinearIsometryEquiv (X := Y) μ) x‖ₑ) =ᵐ[
      totalVariationMeasure (toDualLinearIsometryEquiv (X := Y) μ)] 1 := by
    filter_upwards [ae_norm_rnPhase_eq_one (toDualLinearIsometryEquiv (X := Y) μ)] with x hx
    simp [← ofReal_norm, hx]
  rw [withDensity_congr_ae hae, withDensity_one]

end RegularBridge

end PolarDecomp

/-! ### Seminorms, vague topology, and erratum counterexample -/

section SeminormsAndVague

section WeakDualSeminorm

/-- Repaired vague seminorm on `WeakDual ℂ C(Y, ℂ)` given by `Λ ↦ ‖Λ φ‖`. -/
def weakDualVagueSeminorm {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (φ : C(Y, ℂ)) :
    Seminorm ℂ (WeakDual ℂ C(Y, ℂ)) :=
  WeakDual.seminormFamily ℂ C(Y, ℂ) φ

@[simp] theorem weakDualVagueSeminorm_apply {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (φ : C(Y, ℂ)) (Λ : WeakDual ℂ C(Y, ℂ)) : weakDualVagueSeminorm φ Λ = ‖Λ φ‖ := rfl

end WeakDualSeminorm

section GeneralComplexMeasure

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Linear map sending an arbitrary complex Borel measure `μ : ComplexMeasure Y` to its
integration functional `φ ↦ ∫ φ dμ` in `WeakDual ℂ C(Y, ℂ)`. -/
def complexMeasureToWeakDual : ComplexMeasure Y →ₗ[ℂ] WeakDual ℂ C(Y, ℂ) where
  toFun μ := StrongDual.toWeakDual μ.integralContinuousMap
  map_add' μ ν := by
    change StrongDual.toWeakDual (μ + ν).integralContinuousMap = _
    rw [VectorMeasure.integralContinuousMap_add]; rfl
  map_smul' c μ := by
    change StrongDual.toWeakDual (c • μ).integralContinuousMap = _
    rw [VectorMeasure.integralContinuousMap_smul]; rfl

@[simp] theorem complexMeasureToWeakDual_apply (μ : ComplexMeasure Y) (φ : C(Y, ℂ)) :
    complexMeasureToWeakDual μ φ = ∫ᵛ y, φ y ∂[ContinuousLinearMap.mul ℝ ℂ; μ] :=
  VectorMeasure.integralContinuousMap_apply μ φ

/-- Total-variation weighted seminorm `‖μ‖_φ = ∫ y, ‖φ y‖ ∂|μ|` on all complex Borel measures
`ComplexMeasure Y` (Proposition 4.29). -/
def tvWeightedSeminorm (φ : C(Y, ℂ)) : Seminorm ℂ (ComplexMeasure Y) :=
  Seminorm.of (fun μ ↦ ∫ y, ‖φ y‖ ∂μ.variation)
    (fun μ ν ↦ by
      have hφ_int : Integrable (fun y ↦ ‖φ y‖) (μ.variation + ν.variation) :=
        φ.continuous.norm.integrable_of_compactSpace
      exact (integral_mono_measure VectorMeasure.variation_add_le
        (ae_of_all _ fun _ ↦ norm_nonneg _) hφ_int).trans_eq
        (integral_add_measure hφ_int.left_of_add_measure hφ_int.right_of_add_measure))
    (fun c μ ↦ by
      rw [VectorMeasure.variation_smul, integral_smul_nnreal_measure]; simp [NNReal.smul_def])

@[simp] theorem tvWeightedSeminorm_apply (φ : C(Y, ℂ)) (μ : ComplexMeasure Y) :
    tvWeightedSeminorm φ μ = ∫ y, ‖φ y‖ ∂μ.variation := rfl

/-- Repaired vague seminorm `μ ↦ ‖∫ φ dμ‖` on all complex Borel measures `ComplexMeasure Y`. -/
def vagueSeminorm (φ : C(Y, ℂ)) : Seminorm ℂ (ComplexMeasure Y) :=
  (WeakDual.seminormFamily ℂ C(Y, ℂ) φ).comp complexMeasureToWeakDual

@[simp] theorem vagueSeminorm_apply (φ : C(Y, ℂ)) (μ : ComplexMeasure Y) :
    vagueSeminorm φ μ = ‖∫ᵛ y, φ y ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ :=
  congrArg norm (VectorMeasure.integralContinuousMap_apply μ φ)

end GeneralComplexMeasure

section Topologies

private lemma withSeminorms_tendsto_nhds {𝕜 E F ι : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (t : TopologicalSpace E) {p : SeminormFamily 𝕜 E ι}
    (hp : @WithSeminorms 𝕜 E ι _ _ _ p t) (u : F → E) {f : Filter F} (y₀ : E) :
    Tendsto u f (@nhds E t y₀) ↔ ∀ i ε, 0 < ε → ∀ᶠ x in f, p i (u x - y₀) < ε :=
  @WithSeminorms.tendsto_nhds 𝕜 E F ι _ _ _ t p hp u f y₀

variable (Y : Type*) [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The topology on `ComplexMeasure Y` generated by `{tvWeightedSeminorm φ}`
(Proposition 4.29). -/
@[instance_reducible]
def tvWeightedTopology : TopologicalSpace (ComplexMeasure Y) :=
  SeminormFamily.moduleFilterBasis (tvWeightedSeminorm (Y := Y)) |>.topology

/-- `tvWeightedTopology Y` is induced by the seminorm family `tvWeightedSeminorm`. -/
theorem withSeminorms_tvWeightedSeminorm :
    @WithSeminorms ℂ (ComplexMeasure Y) C(Y, ℂ) _ _ _
      (tvWeightedSeminorm (Y := Y)) (tvWeightedTopology Y) :=
  @WithSeminorms.mk ℂ (ComplexMeasure Y) C(Y, ℂ) _ _ _
    (tvWeightedSeminorm (Y := Y)) (tvWeightedTopology Y) rfl

/-- The vague topology on `ComplexMeasure Y` generated by the repaired seminorm family
`{vagueSeminorm φ}_{φ ∈ C(Y, ℂ)}`. -/
@[instance_reducible]
def vagueTopology : TopologicalSpace (ComplexMeasure Y) :=
  SeminormFamily.moduleFilterBasis (vagueSeminorm (Y := Y)) |>.topology

/-- `vagueTopology Y` is induced by the seminorm family `vagueSeminorm`. -/
theorem withSeminorms_vagueSeminorm :
    @WithSeminorms ℂ (ComplexMeasure Y) C(Y, ℂ) _ _ _
      (vagueSeminorm (Y := Y)) (vagueTopology Y) :=
  @WithSeminorms.mk ℂ (ComplexMeasure Y) C(Y, ℂ) _ _ _
    (vagueSeminorm (Y := Y)) (vagueTopology Y) rfl

/-- The topology on `ComplexMeasure Y` induced by `{vagueSeminorm φ}` coincides with the pullback
of the `WeakDual ℂ C(Y, ℂ)` topology along `complexMeasureToWeakDual`. -/
theorem vagueTopology_eq_induced_weakDual :
    vagueTopology Y =
      TopologicalSpace.induced (complexMeasureToWeakDual (Y := Y)) inferInstance := by
  have hind : @WithSeminorms ℂ (ComplexMeasure Y) C(Y, ℂ) _ _ _
      (vagueSeminorm (Y := Y))
      (TopologicalSpace.induced (complexMeasureToWeakDual (Y := Y)) inferInstance) :=
    (complexMeasureToWeakDual (Y := Y)).withSeminorms_induced (WeakDual.withSeminorms ℂ C(Y, ℂ))
  exact (@WithSeminorms.withSeminorms_eq ℂ (ComplexMeasure Y) C(Y, ℂ) _ _ _
    (vagueSeminorm (Y := Y))
    (TopologicalSpace.induced (complexMeasureToWeakDual (Y := Y)) inferInstance) hind).symm

/-- On the regular subspace `VectorMeasure.regularSubmodule Y ℂ`, the induced subspace topology
from `vagueTopology Y` coincides with the pullback of the `WeakDual ℂ C(Y, ℂ)` topology along
`StrongDual.toWeakDual ∘ ComplexRadon.toDualLinearIsometryEquiv`. -/
theorem regularSubmodule_vagueTopology_eq_induced_weakDual [T2Space Y] :
    TopologicalSpace.induced
        (Subtype.val : VectorMeasure.regularSubmodule Y ℂ → ComplexMeasure Y) (vagueTopology Y) =
      TopologicalSpace.induced
        (fun μ : VectorMeasure.regularSubmodule Y ℂ ↦
          StrongDual.toWeakDual (ComplexRadon.toDualLinearIsometryEquiv μ))
        inferInstance := by
  rw [vagueTopology_eq_induced_weakDual, induced_compose]; congr 1
  funext μ; refine DFunLike.ext _ _ fun φ ↦ ?_
  change complexMeasureToWeakDual (μ : ComplexMeasure Y) φ =
    ComplexRadon.toDualLinearIsometryEquiv μ φ
  rw [complexMeasureToWeakDual_apply, ComplexRadon.toDualLinearIsometryEquiv_apply]

/-- Repaired vague convergence characterization on `ComplexMeasure Y`: convergence in
`vagueTopology Y` holds if and only if the integrals of every `φ : C(Y, ℂ)` converge. -/
theorem vague_tendsto_iff_forall_integral_tendsto {Θ : Type*} {f : Filter Θ}
    {μs : Θ → ComplexMeasure Y} {μ : ComplexMeasure Y} :
    Tendsto μs f (@nhds _ (vagueTopology Y) μ) ↔
      ∀ φ : C(Y, ℂ),
        Tendsto (fun θ ↦ ∫ᵛ y, φ y ∂[ContinuousLinearMap.mul ℝ ℂ; μs θ])
          f (𝓝 (∫ᵛ y, φ y ∂[ContinuousLinearMap.mul ℝ ℂ; μ])) := by
  rw [withSeminorms_tendsto_nhds (vagueTopology Y) (withSeminorms_vagueSeminorm Y) μs μ]
  refine forall_congr' fun φ ↦ ?_; rw [Metric.tendsto_nhds]
  refine forall₂_congr fun ε _ ↦ Filter.eventually_congr (Eventually.of_forall fun θ ↦ ?_)
  rw [vagueSeminorm_apply, dist_eq_norm,
    VectorMeasure.integral_sub_vectorMeasure (φ.integrable _) (φ.integrable _)]

end Topologies

section ErratumCounterexample

/-- Point `1 / (n + 1)` in `unitInterval` used in the erratum counterexample. -/
def unitIntervalErratumPoint (n : ℕ) : unitInterval :=
  ⟨1 / ((n : ℝ) + 1), by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩

private lemma unitIntervalErratumPoint_ne_zero (n : ℕ) : unitIntervalErratumPoint n ≠ 0 := by
  intro h; have hv := congrArg Subtype.val h
  change (1 : ℝ) / ((n : ℝ) + 1) = 0 at hv
  linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]

private lemma tendsto_unitIntervalErratumPoint :
    Tendsto unitIntervalErratumPoint atTop (𝓝 (0 : unitInterval)) :=
  tendsto_subtype_rng.mpr tendsto_one_div_add_atTop_nhds_zero_nat

/-- Counterexample sequence `μ_n = δ_{1/(n+1)} - δ_0` in `ComplexMeasure unitInterval`. -/
def unitIntervalErratumSeq (n : ℕ) : ComplexMeasure unitInterval :=
  VectorMeasure.dirac (unitIntervalErratumPoint n) (1 : ℂ) -
    VectorMeasure.dirac (0 : unitInterval) (1 : ℂ)

/-- Probability-measure sequence `p_n = δ_{1/(n+1)}` in `ComplexMeasure unitInterval` converging
weak-* to `δ_0` while remaining at distance `2` in `tvWeightedSeminorm 1`. -/
def unitIntervalErratumProbSeq (n : ℕ) : ComplexMeasure unitInterval :=
  VectorMeasure.dirac (unitIntervalErratumPoint n) (1 : ℂ)

/-- The sequence `μ_n = δ_{1/(n+1)} - δ_0` converges weak-* to `0` on `C(unitInterval, ℂ)`. -/
theorem tendsto_unitIntervalErratumSeq_weakStar (φ : C(unitInterval, ℂ)) :
    Tendsto (fun n ↦ ∫ᵛ y, φ y ∂[ContinuousLinearMap.mul ℝ ℂ; unitIntervalErratumSeq n])
      atTop (𝓝 0) := by
  have h_eq :
      (fun n ↦ ∫ᵛ y, φ y ∂[ContinuousLinearMap.mul ℝ ℂ; unitIntervalErratumSeq n]) =
        fun n ↦ φ (unitIntervalErratumPoint n) - φ 0 := by
    ext n; rw [← complexMeasureToWeakDual_apply, unitIntervalErratumSeq, map_sub]
    change complexMeasureToWeakDual _ φ - complexMeasureToWeakDual _ φ = _
    simp only [complexMeasureToWeakDual_apply, ← VectorMeasure.integralContinuousMap_apply,
      VectorMeasure.integralContinuousMap_dirac_apply, mul_one]
  rw [h_eq, ← sub_self (φ 0)]
  exact (φ.continuous.tendsto 0 |>.comp tendsto_unitIntervalErratumPoint).sub tendsto_const_nhds

/-- The probability measures `p_n = δ_{1/(n+1)}` converge weak-* to `δ_0` on
`C(unitInterval, ℂ)`. -/
theorem tendsto_unitIntervalErratumProbSeq_weakStar (φ : C(unitInterval, ℂ)) :
    Tendsto (fun n ↦ ∫ᵛ y, φ y ∂[ContinuousLinearMap.mul ℝ ℂ; unitIntervalErratumProbSeq n])
      atTop
      (𝓝 (∫ᵛ y, φ y ∂[ContinuousLinearMap.mul ℝ ℂ;
        VectorMeasure.dirac (0 : unitInterval) (1 : ℂ)])) := by
  have h_eq :
      (fun n ↦ ∫ᵛ y, φ y ∂[ContinuousLinearMap.mul ℝ ℂ; unitIntervalErratumProbSeq n]) =
        fun n ↦ φ (unitIntervalErratumPoint n) := by
    ext n; rw [unitIntervalErratumProbSeq, ← VectorMeasure.integralContinuousMap_apply,
      VectorMeasure.integralContinuousMap_dirac_apply, mul_one]
  have h0 : ∫ᵛ y, φ y ∂[ContinuousLinearMap.mul ℝ ℂ;
      VectorMeasure.dirac (0 : unitInterval) (1 : ℂ)] = φ 0 := by
    rw [← VectorMeasure.integralContinuousMap_apply,
      VectorMeasure.integralContinuousMap_dirac_apply, mul_one]
  rw [h_eq, h0]; exact φ.continuous.tendsto 0 |>.comp tendsto_unitIntervalErratumPoint

private lemma variation_dirac_sub_dirac_univ {a b : unitInterval} (hab : a ≠ b) :
    (VectorMeasure.dirac a (1 : ℂ) - VectorMeasure.dirac b (1 : ℂ)).variation Set.univ = 2 := by
  set ν : ComplexMeasure unitInterval :=
    (VectorMeasure.dirac a (1 : ℂ)) - VectorMeasure.dirac b (1 : ℂ)
  refine le_antisymm ?_ ?_
  · calc ν.variation Set.univ
        ≤ (VectorMeasure.dirac a (1 : ℂ)).variation Set.univ +
            (VectorMeasure.dirac b (1 : ℂ)).variation Set.univ :=
          VectorMeasure.variation_sub_le Set.univ
      _ = 1 + 1 := by simp [VectorMeasure.variation_dirac]
      _ = 2 := by norm_num
  · have ha : MeasurableSet ({a} : Set unitInterval) := measurableSet_singleton a
    have h1 : (1 : ℝ≥0∞) ≤ ν.variation {a} := by
      have hνa : ν {a} = 1 := by
        simp [ν, VectorMeasure.dirac_apply_of_mem ha (Set.mem_singleton a),
          VectorMeasure.dirac_apply_of_notMem (Set.mem_singleton_iff.not.mpr hab.symm)]
      calc (1 : ℝ≥0∞) = ‖ν {a}‖ₑ := by simp [hνa]
        _ ≤ ν.variation {a} := VectorMeasure.eNorm_measure_le_variation ν {a}
    have h2 : (1 : ℝ≥0∞) ≤ ν.variation {a}ᶜ := by
      have hba : b ∈ ({a}ᶜ : Set unitInterval) := by simp [hab.symm]
      have hνac : ν {a}ᶜ = -1 := by
        simp [ν, VectorMeasure.dirac_apply_of_mem ha.compl hba,
          VectorMeasure.dirac_apply_of_notMem (by simp : a ∉ ({a}ᶜ : Set unitInterval))]
      calc (1 : ℝ≥0∞) = ‖ν {a}ᶜ‖ₑ := by simp [hνac]
        _ ≤ ν.variation {a}ᶜ := VectorMeasure.eNorm_measure_le_variation ν {a}ᶜ
    calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
      _ ≤ ν.variation {a} + ν.variation {a}ᶜ := add_le_add h1 h2
      _ = ν.variation Set.univ := measure_add_measure_compl ha (μ := ν.variation)

/-- Every `μ_n = δ_{1/(n+1)} - δ_0` has `tvWeightedSeminorm 1 (0 - μ_n) = 2`. -/
theorem tvWeightedSeminorm_unitIntervalErratumSeq_eq_two (n : ℕ) :
    tvWeightedSeminorm (1 : C(unitInterval, ℂ)) (0 - unitIntervalErratumSeq n) = 2 := by
  rw [tvWeightedSeminorm_apply]
  have hsub : 0 - unitIntervalErratumSeq n =
      VectorMeasure.dirac (0 : unitInterval) (1 : ℂ) -
        VectorMeasure.dirac (unitIntervalErratumPoint n) (1 : ℂ) := by
    rw [unitIntervalErratumSeq]; abel
  have h1 : (fun y : unitInterval ↦ ‖(1 : C(unitInterval, ℂ)) y‖) = fun _ ↦ (1 : ℝ) := by
    ext y; simp
  rw [hsub, h1, integral_const, smul_eq_mul, mul_one, measureReal_def,
    variation_dirac_sub_dirac_univ (unitIntervalErratumPoint_ne_zero n).symm]; norm_num

/-- Every `p_n = δ_{1/(n+1)}` satisfies `tvWeightedSeminorm 1 (δ_0 - p_n) = 2`. -/
theorem tvWeightedSeminorm_unitIntervalErratumProbSeq_eq_two (n : ℕ) :
    tvWeightedSeminorm (1 : C(unitInterval, ℂ))
      (VectorMeasure.dirac (0 : unitInterval) (1 : ℂ) - unitIntervalErratumProbSeq n) = 2 := by
  rw [tvWeightedSeminorm_apply]
  have h1 : (fun y : unitInterval ↦ ‖(1 : C(unitInterval, ℂ)) y‖) = fun _ ↦ (1 : ℝ) := by
    ext y; simp
  rw [unitIntervalErratumProbSeq, h1, integral_const, smul_eq_mul, mul_one, measureReal_def,
    variation_dirac_sub_dirac_univ (unitIntervalErratumPoint_ne_zero n).symm]; norm_num

/-- In `tvWeightedTopology unitInterval`, the erratum sequence `μ_n = δ_{1/(n+1)} - δ_0` does NOT
converge to `0`, even though `μ_n → 0` in `vagueTopology unitInterval`. -/
theorem not_tendsto_unitIntervalErratumSeq_tvWeighted :
    ¬ Tendsto unitIntervalErratumSeq atTop (@nhds _ (tvWeightedTopology unitInterval) 0) := by
  intro ht
  have hball := (withSeminorms_tendsto_nhds (tvWeightedTopology unitInterval)
    (withSeminorms_tvWeightedSeminorm unitInterval) unitIntervalErratumSeq 0).mp
      ht (1 : C(unitInterval, ℂ)) 1 zero_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.mp hball
  have h2 := hN N le_rfl; rw [sub_zero, ← map_neg_eq_map, ← zero_sub] at h2
  linarith [tvWeightedSeminorm_unitIntervalErratumSeq_eq_two N]

/-- The topology generated by `{tvWeightedSeminorm φ}` on `ComplexMeasure unitInterval` does not
equal the vague (weak-*) topology `vagueTopology unitInterval`. -/
theorem tvWeightedTopology_ne_vagueTopology :
    tvWeightedTopology unitInterval ≠ vagueTopology unitInterval := by
  intro h_eq; apply not_tendsto_unitIntervalErratumSeq_tvWeighted
  rw [h_eq, vague_tendsto_iff_forall_integral_tendsto]
  intro φ; simpa using tendsto_unitIntervalErratumSeq_weakStar φ

end ErratumCounterexample

end SeminormsAndVague

/-! ### Regular probability measures and homeomorphism to `TauCeti.stateSpace C(Y, ℂ)` -/

section RegProbMeasSection

/-- Regular Borel probability measures on a topological measurable space `Y`
(Notation 4.47). -/
def RegProbMeas (Y : Type*) [TopologicalSpace Y] [MeasurableSpace Y] : Type _ :=
  { μ : ProbabilityMeasure Y // (μ : Measure Y).Regular }

namespace RegProbMeas

section Basic

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]

/-- Coercion from `RegProbMeas Y` to `ProbabilityMeasure Y`. -/
@[coe] def toProbabilityMeasure (μ : RegProbMeas Y) : ProbabilityMeasure Y := μ.1

/-- `RegProbMeas Y` coerces to `ProbabilityMeasure Y`. -/
instance : Coe (RegProbMeas Y) (ProbabilityMeasure Y) where coe := toProbabilityMeasure

/-- Coercion from `RegProbMeas Y` to `Measure Y`. -/
@[coe] def toMeasure (μ : RegProbMeas Y) : Measure Y := (μ.1 : Measure Y)

/-- `RegProbMeas Y` coerces to `Measure Y`. -/
instance : Coe (RegProbMeas Y) (Measure Y) where coe := toMeasure

/-- Underlying measure of a `RegProbMeas Y` is a probability measure. -/
instance (μ : RegProbMeas Y) : IsProbabilityMeasure (μ : Measure Y) := μ.1.prop

/-- Underlying measure of a `RegProbMeas Y` is regular. -/
instance (μ : RegProbMeas Y) : (μ : Measure Y).Regular := μ.2

@[simp]
theorem toProbabilityMeasure_mk (μ : ProbabilityMeasure Y) (hμ : (μ : Measure Y).Regular) :
    ((⟨μ, hμ⟩ : RegProbMeas Y) : ProbabilityMeasure Y) = μ := rfl

@[simp]
theorem toMeasure_mk (μ : ProbabilityMeasure Y) (hμ : (μ : Measure Y).Regular) :
    ((⟨μ, hμ⟩ : RegProbMeas Y) : Measure Y) = (μ : Measure Y) := rfl

@[simp]
theorem toMeasure_toProbabilityMeasure (μ : RegProbMeas Y) :
    ((μ : ProbabilityMeasure Y) : Measure Y) = (μ : Measure Y) := rfl

/-- `FunLike` instance identifying `RegProbMeas Y` via set evaluation. -/
instance instFunLike : FunLike (RegProbMeas Y) (Set Y) ℝ≥0 where
  coe μ s := μ.1 s
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

@[simp]
theorem coe_toProbabilityMeasure_apply (μ : RegProbMeas Y) (s : Set Y) :
    (μ : ProbabilityMeasure Y) s = μ s := rfl

/-- Two regular probability measures agreeing on all measurable sets are equal. -/
@[ext]
theorem ext {μ ν : RegProbMeas Y}
    (h : ∀ s : Set Y, MeasurableSet s → (μ : Measure Y) s = (ν : Measure Y) s) : μ = ν :=
  Subtype.ext (ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq μ.1 ν.1 h)

/-- Subspace topology on `RegProbMeas Y` inherited from `ProbabilityMeasure Y`. -/
instance instTopologicalSpace [OpensMeasurableSpace Y] : TopologicalSpace (RegProbMeas Y) :=
  inferInstanceAs (TopologicalSpace { μ : ProbabilityMeasure Y // (μ : Measure Y).Regular })

/-- Dirac point mass at `y` as a regular Borel probability measure on an `R₁` Borel space. -/
def dirac [R1Space Y] [BorelSpace Y] (y : Y) : RegProbMeas Y :=
  ⟨⟨Measure.dirac y, Measure.dirac.isProbabilityMeasure⟩, by
    have : (Measure.dirac y).InnerRegular := Measure.dirac.innerRegular y
    exact (inferInstance : (Measure.dirac y).Regular)⟩

@[simp]
theorem toMeasure_dirac [R1Space Y] [BorelSpace Y] (y : Y) :
    (dirac y : Measure Y) = Measure.dirac y := rfl

end Basic

section VagueConvergence

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y]

/-- Vague convergence on `RegProbMeas Y` is equivalent to convergence of integrals of all
continuous complex-valued functions. -/
theorem tendsto_iff_forall_integral_tendsto {ι : Type*} {F : Filter ι}
    {μs : ι → RegProbMeas Y} {μ : RegProbMeas Y} :
    Tendsto μs F (𝓝 μ) ↔
      ∀ φ : C(Y, ℂ),
        Tendsto (fun i ↦ ∫ y, φ y ∂(μs i : Measure Y)) F
          (𝓝 (∫ y, φ y ∂(μ : Measure Y))) := by
  have hind : Topology.IsInducing (toProbabilityMeasure : RegProbMeas Y → ProbabilityMeasure Y) :=
    ⟨rfl⟩
  rw [hind.tendsto_nhds_iff, ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  refine ⟨fun h φ ↦ ?_, fun h f ↦ ?_⟩
  · simpa [Function.comp_def] using h (BoundedContinuousFunction.mkOfCompact φ)
  · simpa [Function.comp_def] using h f.toContinuousMap

end VagueConvergence

section StateSpaceHomeomorph

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Every state on `C(Y, ℂ)` is represented by a unique regular Borel probability measure on
`Y` (Notation 4.47). -/
theorem existsUnique_regProbMeas_of_state (ψ : TauCeti.stateSpace C(Y, ℂ)) :
    ∃! μ : RegProbMeas Y, ∀ φ : C(Y, ℂ), ∫ y, φ y ∂(μ : Measure Y) = ψ.1 φ := by
  have hre_eq : ∀ g : C(Y, ℝ),
      ψ.1 (g.realToRCLike ℂ) = ((ψ.1 (g.realToRCLike ℂ)).re : ℂ) := fun g ↦ by
    have hp : 0 ≤ ψ.1 (g⁺.realToRCLike ℂ) :=
      TauCeti.map_nonneg_of_mem_stateSpace ψ.2 fun y ↦
        Complex.zero_le_real.mpr (posPart_nonneg g y)
    have hn : 0 ≤ ψ.1 (g⁻.realToRCLike ℂ) :=
      TauCeti.map_nonneg_of_mem_stateSpace ψ.2 fun y ↦
        Complex.zero_le_real.mpr (negPart_nonneg g y)
    have hdecomp : g.realToRCLike ℂ = g⁺.realToRCLike ℂ - g⁻.realToRCLike ℂ := by
      ext y
      have hsub := DFunLike.congr_fun (posPart_sub_negPart g) y
      simp only [ContinuousMap.realToRCLike_apply, ContinuousMap.sub_apply] at hsub ⊢
      rw [← hsub]; simp
    rw [hdecomp, map_sub]
    apply Complex.ext
    · simp
    · simp [(Complex.nonneg_iff.mp hp).2.symm, (Complex.nonneg_iff.mp hn).2.symm]
  let L : C(Y, ℝ) →ₗ[ℝ] ℝ :=
    { toFun g := (ψ.1 (g.realToRCLike ℂ)).re
      map_add' g₁ g₂ := by
        have hadd : (g₁ + g₂).realToRCLike ℂ = g₁.realToRCLike ℂ + g₂.realToRCLike ℂ := by
          ext y; simp
        rw [hadd, map_add, Complex.add_re]
      map_smul' c g := by
        have hsmul : (c • g).realToRCLike ℂ = (c : ℂ) • g.realToRCLike ℂ := by
          ext y; simp
        rw [hsmul, map_smul, smul_eq_mul, Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul] }
  have hL_nonneg : ∀ g : C(Y, ℝ), 0 ≤ g → 0 ≤ L g := fun g hg ↦
    (Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace ψ.2 fun y ↦
      show (0 : ℂ) ≤ (g.realToRCLike ℂ) y from
        Complex.zero_le_real.mpr (by simpa using hg y))).1
  have hL1 : L 1 = 1 := by
    have h1 : (1 : C(Y, ℝ)).realToRCLike ℂ = (1 : C(Y, ℂ)) := by ext y; simp
    change (ψ.1 ((1 : C(Y, ℝ)).realToRCLike ℂ)).re = 1
    rw [h1, TauCeti.map_one_of_mem_stateSpace ψ.2]; simp
  obtain ⟨μ, hprob, hreg, hμ⟩ :=
    LinearMap.exists_isProbabilityMeasure_integral_eq_div L (by linarith) hL_nonneg
  let μ' : RegProbMeas Y := ⟨⟨μ, hprob⟩, hreg⟩
  have hφ_eq : ∀ φ : C(Y, ℂ), ∫ y, φ y ∂(μ' : Measure Y) = ψ.1 φ := fun φ ↦
    ((ψ.1 : WeakDual ℂ C(Y, ℂ)).toLinearMap.apply_eq_integral_of_forall_realToRCLike
      (fun g ↦ by
        change ψ.1 (g.realToRCLike ℂ) = ((∫ y, g y ∂μ : ℝ) : ℂ)
        rw [hμ g, hL1, div_one, hre_eq g]; rfl) φ).symm
  refine ⟨μ', hφ_eq, fun ν hν ↦ RegProbMeas.ext fun s hs ↦ ?_⟩
  let ν₁ : ComplexMeasure Y := (ν : Measure Y).withDensityᵥ fun _ ↦ (1 : ℂ)
  let ν₂ : ComplexMeasure Y := (μ' : Measure Y).withDensityᵥ fun _ ↦ (1 : ℂ)
  have hr1 : ν₁.variation.Regular := by
    change ((ν : Measure Y).withDensityᵥ fun _ ↦ (1 : ℂ)).variation.Regular
    rw [Measure.variation_withDensityᵥ_one]; infer_instance
  have hr2 : ν₂.variation.Regular := by
    change ((μ' : Measure Y).withDensityᵥ fun _ ↦ (1 : ℂ)).variation.Regular
    rw [Measure.variation_withDensityᵥ_one]; infer_instance
  have hv_eq : ν₁ = ν₂ := VectorMeasure.ext_of_integral_eq_on_continuousMap fun φ ↦ by
    rw [VectorMeasure.integral_mul_withDensityᵥ_one, VectorMeasure.integral_mul_withDensityᵥ_one,
      hν φ, hφ_eq φ]
  have hset := DFunLike.congr_fun hv_eq s
  simp only [ν₁, ν₂, withDensityᵥ_one_apply hs] at hset
  have hreal : (ν : Measure Y).real s = (μ' : Measure Y).real s := by exact_mod_cast hset
  rw [← ofReal_measureReal (s := s) (μ := (ν : Measure Y)),
    ← ofReal_measureReal (s := s) (μ := (μ' : Measure Y)), hreal]

/-- Canonical homeomorphism between regular Borel probability measures `RegProbMeas Y` and the
state space `TauCeti.stateSpace C(Y, ℂ)` (Notation 4.47). -/
def regProbMeasHomeomorphStateSpace : RegProbMeas Y ≃ₜ TauCeti.stateSpace C(Y, ℂ) where
  toFun μ := ⟨StrongDual.toWeakDual (LinearMap.mkContinuous
    { toFun φ := ∫ y, φ y ∂(μ : Measure Y)
      map_add' φ ψ :=
        integral_add (φ.integrable (μ : Measure Y)) (ψ.integrable (μ : Measure Y))
      map_smul' c φ := integral_smul c φ }
    1 fun φ ↦ by
      rw [one_mul]
      refine (norm_integral_le_of_norm_le_const (.of_forall φ.norm_coe_le_norm)).trans_eq ?_
      simp [Measure.real]), by
    rw [TauCeti.mem_stateSpace_iff_map_one]
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · change 0 ≤ ∫ y, a y ∂(μ : Measure Y); exact integral_nonneg fun y ↦ ha y
    · change ∫ y, (1 : C(Y, ℂ)) y ∂(μ : Measure Y) = 1; simp [integral_const, Measure.real]⟩
  invFun ψ := (existsUnique_regProbMeas_of_state ψ).choose
  left_inv μ := ((existsUnique_regProbMeas_of_state _).choose_spec.2 μ fun _ ↦ rfl).symm
  right_inv ψ := Subtype.ext (DFunLike.ext _ _ (existsUnique_regProbMeas_of_state ψ).choose_spec.1)
  continuous_toFun := by
    refine Continuous.subtype_mk (WeakDual.continuous_of_continuous_eval fun φ ↦ ?_) _
    let u : C(Y, ℝ) := ⟨fun y ↦ (φ y).re, Complex.continuous_re.comp φ.continuous⟩
    let v : C(Y, ℝ) := ⟨fun y ↦ (φ y).im, Complex.continuous_im.comp φ.continuous⟩
    have h_eq : (fun μ : RegProbMeas Y ↦ ∫ y, φ y ∂(μ : Measure Y)) =
        fun μ : RegProbMeas Y ↦
          ((∫ y, u y ∂(μ : Measure Y) : ℝ) : ℂ) +
            Complex.I * ((∫ y, v y ∂(μ : Measure Y) : ℝ) : ℂ) := by
      ext μ
      have hre : (∫ y, φ y ∂(μ : Measure Y)).re = ∫ y, u y ∂(μ : Measure Y) := by
        simpa [u] using (integral_re (φ.integrable (μ : Measure Y))).symm
      have him : (∫ y, φ y ∂(μ : Measure Y)).im = ∫ y, v y ∂(μ : Measure Y) := by
        simpa [v] using (integral_im (φ.integrable (μ : Measure Y))).symm
      apply Complex.ext <;> simp [hre, him]
    change Continuous fun μ : RegProbMeas Y ↦ ∫ y, φ y ∂(μ : Measure Y)
    rw [h_eq]
    have hu : Continuous fun μ : RegProbMeas Y ↦ ∫ y, u y ∂(μ : Measure Y) :=
      (ProbabilityMeasure.continuous_integral_continuousMap u).comp continuous_subtype_val
    have hv : Continuous fun μ : RegProbMeas Y ↦ ∫ y, v y ∂(μ : Measure Y) :=
      (ProbabilityMeasure.continuous_integral_continuousMap v).comp continuous_subtype_val
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    rw [ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral]
    intro g
    refine (Complex.continuous_re.comp ((WeakDual.eval_continuous
      (g.realToRCLike ℂ)).comp continuous_subtype_val)).congr fun ψ ↦ ?_
    change (ψ.1 (g.realToRCLike ℂ)).re =
      ∫ y, g y ∂((existsUnique_regProbMeas_of_state ψ).choose : Measure Y)
    have hint := (existsUnique_regProbMeas_of_state ψ).choose_spec.1 (g.realToRCLike ℂ)
    have hre := integral_re ((g.realToRCLike ℂ).integrable
      ((existsUnique_regProbMeas_of_state ψ).choose : Measure Y))
    simpa using (hre.trans (congrArg RCLike.re hint)).symm

@[simp]
theorem regProbMeasHomeomorphStateSpace_apply (μ : RegProbMeas Y) (φ : C(Y, ℂ)) :
    (regProbMeasHomeomorphStateSpace μ : WeakDual ℂ C(Y, ℂ)) φ =
      ∫ y, φ y ∂(μ : Measure Y) := rfl

@[simp]
theorem integral_regProbMeasHomeomorphStateSpace_symm
    (ψ : TauCeti.stateSpace C(Y, ℂ)) (φ : C(Y, ℂ)) :
    ∫ y, φ y ∂((regProbMeasHomeomorphStateSpace.symm ψ : RegProbMeas Y) : Measure Y) =
      ψ.1 φ :=
  (existsUnique_regProbMeas_of_state ψ).choose_spec.1 φ

/-- `RegProbMeas Y` is compact for any compact Hausdorff Borel space `Y`. -/
instance instCompactSpace : CompactSpace (RegProbMeas Y) := by
  have : CompactSpace (TauCeti.stateSpace C(Y, ℂ)) :=
    isCompact_iff_compactSpace.mp TauCeti.isCompact_stateSpace
  exact regProbMeasHomeomorphStateSpace.symm.compactSpace

/-- `RegProbMeas Y` is Hausdorff for any compact Hausdorff Borel space `Y`. -/
instance instT2Space : T2Space (RegProbMeas Y) :=
  regProbMeasHomeomorphStateSpace.isEmbedding.t2Space

end StateSpaceHomeomorph

end RegProbMeas

section FiniteDiscrete

variable {Y : Type*} [Finite Y] [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y]

/-- Every finite Borel measure on a finite discrete space is regular. -/
theorem regular_of_finite_discrete (μ : Measure Y) [IsFiniteMeasure μ] : μ.Regular where
  outerRegular A _ _ hr := ⟨A, Set.Subset.rfl, isOpen_discrete A, hr⟩
  innerRegular U _ _ hr := ⟨U, Set.Subset.rfl, (Set.toFinite U).isCompact, hr⟩

/-- On a finite discrete space, regular probability measures coincide homeomorphically with all
probability measures (Notation 4.47). -/
def RegProbMeas.equivProbabilityMeasureOfFinite [OpensMeasurableSpace Y] :
    RegProbMeas Y ≃ₜ ProbabilityMeasure Y where
  toFun μ := μ.1
  invFun μ := ⟨μ, regular_of_finite_discrete (μ : Measure Y)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk continuous_id _

@[simp]
theorem RegProbMeas.equivProbabilityMeasureOfFinite_apply [OpensMeasurableSpace Y]
    (μ : RegProbMeas Y) :
    (RegProbMeas.equivProbabilityMeasureOfFinite μ : ProbabilityMeasure Y) = μ.1 := rfl

@[simp]
theorem RegProbMeas.equivProbabilityMeasureOfFinite_symm_apply [OpensMeasurableSpace Y]
    (μ : ProbabilityMeasure Y) :
    ((RegProbMeas.equivProbabilityMeasureOfFinite.symm μ : RegProbMeas Y) :
      ProbabilityMeasure Y) = μ := rfl

end FiniteDiscrete

end RegProbMeasSection

/-! ### Urysohn's lemma and semicontinuous approximation -/

section SemicontinuousApprox

section Urysohn

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

/-- Urysohn's lemma on a compact Hausdorff space (Lemma 4.49): for closed `K ⊆ U`
with `U` open, there exists `φ : C(Y, unitInterval)` equal to `1` on `K` and vanishing outside
a compact subset of `U`. -/
theorem exists_continuous_unitInterval_of_isClosed_subset_isOpen
    {K U : Set Y} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ φ : C(Y, unitInterval),
      (∀ y ∈ K, (φ y : ℝ) = 1) ∧ ∃ C, IsCompact C ∧ C ⊆ U ∧ ∀ y ∉ C, (φ y : ℝ) = 0 := by
  obtain ⟨f, hfK, hC_comp, hC_sub, hfrange⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK.isCompact hU hKU
  refine ⟨⟨fun y ↦ ⟨f y, hfrange y⟩, f.continuous.subtype_mk _⟩,
    fun y hy ↦ hfK hy, tsupport f, hC_comp, hC_sub, fun y hy ↦ ?_⟩
  exact Function.notMem_support.mp fun hsup ↦ hy (subset_closure hsup)

end Urysohn

section SemicontinuousProp

/-- The indicator of an open set is lower semicontinuous (Proposition 4.51 (a)). -/
theorem lowerSemicontinuous_indicator_one_of_isOpen {Y : Type*} [TopologicalSpace Y]
    {U : Set Y} (hU : IsOpen U) :
    LowerSemicontinuous (U.indicator (fun _ ↦ (1 : ℝ))) :=
  hU.lowerSemicontinuous_indicator zero_le_one

/-- The indicator of a closed set is upper semicontinuous (Proposition 4.51 (b)). -/
theorem upperSemicontinuous_indicator_one_of_isClosed {Y : Type*} [TopologicalSpace Y]
    {K : Set Y} (hK : IsClosed K) :
    UpperSemicontinuous (K.indicator (fun _ ↦ (1 : ℝ))) :=
  hK.upperSemicontinuous_indicator zero_le_one

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

/-- A nonnegative lower semicontinuous function on a compact Hausdorff space is the pointwise
supremum of nonnegative continuous functions below it (Proposition 4.51 (c)). -/
theorem lowerSemicontinuous_eq_sSup_continuousMap {χ : Y → ℝ}
    (hχ : LowerSemicontinuous χ) (hχ0 : ∀ y, 0 ≤ χ y) (y : Y) :
    χ y = sSup { φ y | (φ : C(Y, ℝ)) (_ : ∀ x, 0 ≤ φ x ∧ φ x ≤ χ x) } := by
  let S : Set ℝ := { φ y | (φ : C(Y, ℝ)) (_ : ∀ x, 0 ≤ φ x ∧ φ x ≤ χ x) }
  have hne : S.Nonempty := ⟨0, 0, fun x ↦ ⟨le_rfl, hχ0 x⟩, rfl⟩
  have hbdd : BddAbove S := ⟨χ y, by rintro _ ⟨φ, hφ, rfl⟩; exact (hφ y).2⟩
  refine le_antisymm ?_ (csSup_le hne fun r ⟨φ, hφ, hr⟩ ↦ hr ▸ (hφ y).2)
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  by_cases ha0 : a < 0
  · exact ha0.le.trans (le_csSup hbdd ⟨0, fun x ↦ ⟨le_rfl, hχ0 x⟩, rfl⟩)
  · push Not at ha0
    obtain ⟨ψ, hψy, C, -, hCU, hψC⟩ :=
      exists_continuous_unitInterval_of_isClosed_subset_isOpen isClosed_singleton
        (hχ.isOpen_preimage a) (Set.singleton_subset_iff.mpr ha)
    let φ : C(Y, ℝ) := ⟨fun x ↦ a * (ψ x : ℝ), by fun_prop⟩
    have hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ χ x := fun x ↦ by
      refine ⟨mul_nonneg ha0 (ψ x).2.1, ?_⟩
      by_cases hxC : x ∈ C
      · calc a * (ψ x : ℝ) ≤ a * 1 := mul_le_mul_of_nonneg_left (ψ x).2.2 ha0
          _ = a := mul_one a
          _ ≤ χ x := le_of_lt (hCU hxC)
      · rw [show φ x = 0 by simp [φ, hψC x hxC]]; exact hχ0 x
    exact le_csSup hbdd ⟨φ, hφ, by simp [φ, hψy y rfl]⟩

/-- A nonnegative upper semicontinuous function on a compact Hausdorff space is the pointwise
infimum of continuous functions above it (Proposition 4.51 (d)). -/
theorem upperSemicontinuous_eq_sInf_continuousMap {χ : Y → ℝ}
    (hχ : UpperSemicontinuous χ) (hχ0 : ∀ y, 0 ≤ χ y) (y : Y) :
    χ y = sInf { φ y | (φ : C(Y, ℝ)) (_ : ∀ x, χ x ≤ φ x) } := by
  let T : Set ℝ := { φ y | (φ : C(Y, ℝ)) (_ : ∀ x, χ x ≤ φ x) }
  obtain ⟨M₀, hM₀⟩ := (hχ.upperSemicontinuousOn Set.univ).bddAbove_of_isCompact isCompact_univ
  let M : ℝ := max M₀ 0
  have hM : ∀ x, χ x ≤ M := fun x ↦
    (hM₀ (Set.mem_image_of_mem χ (Set.mem_univ x))).trans (le_max_left _ _)
  have hne : T.Nonempty := ⟨M, ContinuousMap.const Y M, hM, rfl⟩
  have hbdd : BddBelow T := ⟨0, by rintro _ ⟨φ, hφ, rfl⟩; exact (hχ0 y).trans (hφ y)⟩
  refine le_antisymm (le_csInf hne fun r ⟨φ, hφ, hr⟩ ↦ hr ▸ hφ y) ?_
  have hχ'0 : ∀ x, 0 ≤ M + (-χ) x := fun x ↦ by have := hM x; change 0 ≤ M + -χ x; linarith
  have hsup := lowerSemicontinuous_eq_sSup_continuousMap (lowerSemicontinuous_const.add hχ.neg)
    hχ'0 y
  have hle : M + (-χ) y ≤ M - sInf T := by
    rw [hsup]
    refine csSup_le ⟨0, 0, fun x ↦ ⟨le_rfl, hχ'0 x⟩, rfl⟩ ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    let φ : C(Y, ℝ) := ContinuousMap.const Y M - ψ
    have hφ : ∀ x, χ x ≤ φ x := fun x ↦ by
      have hx := (hψ x).2; change ψ x ≤ M + -χ x at hx; change χ x ≤ M - ψ x; linarith
    have hinf : sInf T ≤ φ y := csInf_le hbdd ⟨φ, hφ, rfl⟩
    change sInf T ≤ M - ψ y at hinf; linarith
  change M + -χ y ≤ M - sInf T at hle; linarith

end SemicontinuousProp

section LSCIntegralApprox

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y]

private lemma lintegral_openLayer_le_iSup (μ : Measure Y) [IsFiniteMeasure μ] [μ.Regular]
    {χ : Y → ℝ} (hχ : LowerSemicontinuous χ) (hχ0 : ∀ y, 0 ≤ χ y)
    {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ENNReal.ofReal δ * μ (χ ⁻¹' Set.Ioi ((k : ℝ) * δ)) ≤
      ⨆ φ : { f : C(Y, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ χ x },
        ∫⁻ y, ENNReal.ofReal (φ.1 y) ∂μ := by
  classical
  let U : ℕ → Set Y := fun k ↦ χ ⁻¹' Set.Ioi ((k : ℝ) * δ)
  have hU : ∀ k, IsOpen (U k) := fun k ↦ hχ.isOpen_preimage ((k : ℝ) * δ)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set η : ℝ≥0∞ := (ε : ℝ≥0∞)
  set ε' : ℝ≥0∞ := η / ((N + 1 : ℕ) : ℝ≥0∞) / (ENNReal.ofReal δ + 1)
  have hε' : ε' ≠ 0 := ENNReal.div_ne_zero.mpr
    ⟨ENNReal.div_ne_zero.mpr ⟨(ENNReal.coe_pos.mpr hε).ne', ENNReal.natCast_ne_top _⟩,
      ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩⟩
  have h_exists : ∀ k : ℕ, ∃ K, K ⊆ U k ∧ IsCompact K ∧ μ (U k) ≤ μ K + ε' := fun k ↦ by
    by_cases hμ0 : μ (U k) = 0
    · exact ⟨∅, Set.empty_subset _, isCompact_empty, by simp [hμ0]⟩
    · obtain ⟨K, hKU, hK_comp, hKμ⟩ :=
        (hU k).exists_lt_isCompact (ENNReal.sub_lt_self (measure_ne_top μ _) hμ0 hε')
      exact ⟨K, hKU, hK_comp, tsub_le_iff_right.mp hKμ.le⟩
  choose K hKU hK_comp hKμ using h_exists
  have hψ_exists : ∀ k : ℕ, ∃ ψ : C(Y, unitInterval),
      (∀ y ∈ K k, (ψ y : ℝ) = 1) ∧ ∀ y ∉ U k, (ψ y : ℝ) = 0 := fun k ↦ by
    obtain ⟨ψ, hψK, C, _, hCU, hψC⟩ :=
      exists_continuous_unitInterval_of_isClosed_subset_isOpen (hK_comp k).isClosed (hU k) (hKU k)
    exact ⟨ψ, hψK, fun y hyU ↦ hψC y fun hyC ↦ hyU (hCU hyC)⟩
  choose ψ hψK hψU using hψ_exists
  let φ : C(Y, ℝ) :=
    ∑ k ∈ Finset.Icc 1 N, δ • ⟨fun y ↦ (ψ k y : ℝ), continuous_subtype_val.comp (ψ k).continuous⟩
  have hφ_prop : ∀ y, 0 ≤ φ y ∧ φ y ≤ χ y := fun y ↦ by
    have hφ_eval : φ y = ∑ k ∈ Finset.Icc 1 N, δ * (ψ k y : ℝ) := by
      simp [φ, ContinuousMap.sum_apply, smul_eq_mul]
    rw [hφ_eval]
    refine ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg hδ.le (ψ k y).2.1, ?_⟩
    let Sy : Finset ℕ := (Finset.Icc 1 N).filter fun k ↦ y ∈ U k
    have hsum_eq : ∑ k ∈ Finset.Icc 1 N, δ * (ψ k y : ℝ) = ∑ k ∈ Sy, δ * (ψ k y : ℝ) :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnk ↦ by
        simp only [Finset.mem_filter, hk, true_and] at hnk; rw [hψU k y hnk, mul_zero]).symm
    rw [hsum_eq]
    by_cases hSy : Sy.Nonempty
    · let kmax := Sy.max' hSy
      have hkmax_U : y ∈ U kmax := (Finset.mem_filter.mp (Finset.max'_mem Sy hSy)).2
      have hcard : Sy.card ≤ kmax := by
        simpa using Finset.card_le_card fun k hk ↦ Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1, Finset.le_max' Sy k hk⟩
      calc ∑ k ∈ Sy, δ * (ψ k y : ℝ)
          ≤ ∑ _k ∈ Sy, δ := Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right hδ.le (ψ k y).2.2
        _ = (Sy.card : ℝ) * δ := by simp
        _ ≤ (kmax : ℝ) * δ := by gcongr
        _ ≤ χ y := hkmax_U.le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSy, Finset.sum_empty]; exact hχ0 y
  have hint_le : ∑ k ∈ Finset.Icc 1 N, ENNReal.ofReal δ * μ (K k) ≤
      ∫⁻ y, ENNReal.ofReal (φ y) ∂μ := by
    have hpt : ∀ y, ∑ k ∈ Finset.Icc 1 N,
        (K k).indicator (fun _ ↦ ENNReal.ofReal δ) y ≤ ENNReal.ofReal (φ y) := fun y ↦ by
      have hφ_eval : φ y = ∑ k ∈ Finset.Icc 1 N, δ * (ψ k y : ℝ) := by
        simp [φ, ContinuousMap.sum_apply, smul_eq_mul]
      rw [hφ_eval, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg hδ.le (ψ k y).2.1]
      exact Finset.sum_le_sum fun k _ ↦ by by_cases hyK : y ∈ K k <;> simp [hyK, hψK k y]
    calc ∑ k ∈ Finset.Icc 1 N, ENNReal.ofReal δ * μ (K k)
        = ∑ k ∈ Finset.Icc 1 N, ∫⁻ y, (K k).indicator (fun _ ↦ ENNReal.ofReal δ) y ∂μ :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [lintegral_indicator (hK_comp k).measurableSet, lintegral_const,
              Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      _ = ∫⁻ y, ∑ k ∈ Finset.Icc 1 N, (K k).indicator (fun _ ↦ ENNReal.ofReal δ) y ∂μ := by
          rw [lintegral_finsetSum]
          exact fun k _ ↦ measurable_const.indicator (hK_comp k).measurableSet
      _ ≤ ∫⁻ y, ENNReal.ofReal (φ y) ∂μ := lintegral_mono hpt
  have h_est : ∑ k ∈ Finset.Icc 1 N, ENNReal.ofReal δ * μ (U k) ≤
      (∑ k ∈ Finset.Icc 1 N, ENNReal.ofReal δ * μ (K k)) + η := by
    calc ∑ k ∈ Finset.Icc 1 N, ENNReal.ofReal δ * μ (U k)
        ≤ ∑ k ∈ Finset.Icc 1 N, (ENNReal.ofReal δ * μ (K k) + ENNReal.ofReal δ * ε') :=
          Finset.sum_le_sum fun k _ ↦ by rw [← mul_add]; gcongr; exact hKμ k
      _ = (∑ k ∈ Finset.Icc 1 N, ENNReal.ofReal δ * μ (K k)) +
            (N : ℝ≥0∞) * (ENNReal.ofReal δ * ε') := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]; simp [nsmul_eq_mul]
      _ ≤ (∑ k ∈ Finset.Icc 1 N, ENNReal.ofReal δ * μ (K k)) + η := by
          gcongr
          calc (N : ℝ≥0∞) * (ENNReal.ofReal δ * ε')
              = η * ((N : ℝ≥0∞) / ((N + 1 : ℕ) : ℝ≥0∞)) *
                  (ENNReal.ofReal δ / (ENNReal.ofReal δ + 1)) := by
                simp only [ε', div_eq_mul_inv]; ring
            _ ≤ η * 1 * 1 := by
                gcongr
                · exact ENNReal.div_le_of_le_mul (by
                    have : (N : ℝ≥0∞) ≤ ((N + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.le_succ N
                    simp)
                · exact ENNReal.div_le_of_le_mul (by simp)
            _ = η := by simp
  exact h_est.trans (add_le_add_left (hint_le.trans (le_iSup (fun f :
    { f : C(Y, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ χ x } ↦ ∫⁻ y, ENNReal.ofReal (f.1 y) ∂μ)
    ⟨φ, hφ_prop⟩)) η)

private lemma min_ofReal_le_openLayer_sum {Y : Type*} (χ : Y → ℝ) {n m : ℕ} (y : Y) :
    min (ENNReal.ofReal (χ y)) (n : ℝ≥0∞) ≤
      (∑ k ∈ Finset.Icc 1 (n * 2 ^ m),
        (χ ⁻¹' Set.Ioi ((k : ℝ) * (2 : ℝ)⁻¹ ^ m)).indicator
          (fun _ ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m)) y) +
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m) := by
  let δ : ℝ := (2 : ℝ)⁻¹ ^ m
  have hδ : 0 < δ := by positivity
  let t : ℝ := min (χ y) n
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_min]
  change ENNReal.ofReal t ≤ _
  by_cases htd : t ≤ δ
  · exact (ENNReal.ofReal_le_ofReal htd).trans le_add_self
  · push Not at htd
    have h1_lt : 1 < t / δ := (one_lt_div hδ).mpr htd
    have hc : 1 < Nat.ceil (t / δ) := Nat.lt_ceil.mpr (by simpa using h1_lt)
    let m₀ : ℕ := Nat.ceil (t / δ) - 1
    have hm₀_lt : (m₀ : ℝ) < t / δ := by
      rw [Nat.cast_sub hc.le, Nat.cast_one, sub_lt_iff_lt_add]
      exact Nat.ceil_lt_add_one (by positivity)
    have hm₀_le_N : m₀ ≤ n * 2 ^ m := by
      have hmul : (m₀ : ℝ) * δ < ((n * 2 ^ m : ℕ) : ℝ) * δ :=
        calc (m₀ : ℝ) * δ < t := (lt_div_iff₀ hδ).mp hm₀_lt
          _ ≤ n := min_le_right _ _
          _ = ((n * 2 ^ m : ℕ) : ℝ) * δ := by simp [δ]
      exact_mod_cast (lt_of_mul_lt_mul_right hmul hδ.le).le
    have hmem : ∀ k ∈ Finset.Icc 1 m₀, y ∈ χ ⁻¹' Set.Ioi ((k : ℝ) * δ) := fun k hk ↦ by
      have hk_le : (k : ℝ) ≤ m₀ := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      calc (k : ℝ) * δ ≤ (m₀ : ℝ) * δ := mul_le_mul_of_nonneg_right hk_le hδ.le
        _ < t := (lt_div_iff₀ hδ).mp hm₀_lt
        _ ≤ χ y := min_le_left _ _
    have hsum_real : t - δ ≤ (m₀ : ℝ) * δ := by
      have hm₀_add : (m₀ : ℝ) + 1 = (Nat.ceil (t / δ) : ℝ) := by
        rw [Nat.cast_sub hc.le, Nat.cast_one, sub_add_cancel]
      calc t - δ = (t / δ - 1) * δ := by field_simp
        _ ≤ (m₀ : ℝ) * δ := by gcongr; linarith [hm₀_add ▸ Nat.le_ceil (t / δ)]
    have hsum_enn : ENNReal.ofReal t ≤ (m₀ : ℝ≥0∞) * ENNReal.ofReal δ + ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_natCast m₀, ← ENNReal.ofReal_mul (Nat.cast_nonneg m₀),
        ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg m₀) hδ.le) hδ.le]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    refine hsum_enn.trans (add_le_add_left ?_ _)
    calc (m₀ : ℝ≥0∞) * ENNReal.ofReal δ
        = ∑ _k ∈ Finset.Icc 1 m₀, ENNReal.ofReal δ := by simp [Nat.card_Icc, nsmul_eq_mul]
      _ = ∑ k ∈ Finset.Icc 1 m₀,
            (χ ⁻¹' Set.Ioi ((k : ℝ) * δ)).indicator (fun _ ↦ ENNReal.ofReal δ) y :=
          Finset.sum_congr rfl fun k hk ↦ by simp [hmem k hk]
      _ ≤ ∑ k ∈ Finset.Icc 1 (n * 2 ^ m),
            (χ ⁻¹' Set.Ioi ((k : ℝ) * δ)).indicator (fun _ ↦ ENNReal.ofReal δ) y :=
          Finset.sum_le_sum_of_subset fun k hk ↦ Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hm₀_le_N⟩

/-- Lower semicontinuous `lintegral` approximation (Corollary 4.54,
unconditional `ℝ≥0∞` form) for any finite regular Borel measure on a compact Hausdorff space. -/
theorem lintegral_ofReal_eq_iSup_continuousMap (μ : Measure Y) [IsFiniteMeasure μ] [μ.Regular]
    {χ : Y → ℝ} (hχ : LowerSemicontinuous χ) (hχ0 : ∀ y, 0 ≤ χ y) :
    ∫⁻ y, ENNReal.ofReal (χ y) ∂μ =
      ⨆ φ : { f : C(Y, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ χ x },
        ∫⁻ y, ENNReal.ofReal (φ.1 y) ∂μ := by
  refine le_antisymm ?_ (iSup_le fun φ ↦ lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (φ.2 y).2)
  set I_sup :=
    ⨆ φ : { f : C(Y, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ χ x }, ∫⁻ y, ENNReal.ofReal (φ.1 y) ∂μ
  have h_trunc : ∀ n : ℕ, ∫⁻ y, min (ENNReal.ofReal (χ y)) (n : ℝ≥0∞) ∂μ ≤ I_sup := fun n ↦ by
    have h_step : ∀ m : ℕ, ∫⁻ y, min (ENNReal.ofReal (χ y)) (n : ℝ≥0∞) ∂μ ≤
        I_sup + ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m) * μ Set.univ := fun m ↦ by
      let δ : ℝ := (2 : ℝ)⁻¹ ^ m
      calc ∫⁻ y, min (ENNReal.ofReal (χ y)) (n : ℝ≥0∞) ∂μ
          ≤ ∫⁻ y, ((∑ k ∈ Finset.Icc 1 (n * 2 ^ m),
              (χ ⁻¹' Set.Ioi ((k : ℝ) * δ)).indicator (fun _ ↦ ENNReal.ofReal δ) y) +
              ENNReal.ofReal δ) ∂μ := lintegral_mono (min_ofReal_le_openLayer_sum χ)
        _ = (∑ k ∈ Finset.Icc 1 (n * 2 ^ m),
              ENNReal.ofReal δ * μ (χ ⁻¹' Set.Ioi ((k : ℝ) * δ))) +
              ENNReal.ofReal δ * μ Set.univ := by
            rw [lintegral_add_right _ measurable_const, lintegral_finsetSum, lintegral_const]
            · congr 1
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [lintegral_indicator (hχ.isOpen_preimage _).measurableSet, lintegral_const,
                Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
            · exact fun k _ ↦ measurable_const.indicator (hχ.isOpen_preimage _).measurableSet
        _ ≤ I_sup + ENNReal.ofReal δ * μ Set.univ :=
            add_le_add_left (lintegral_openLayer_le_iSup μ hχ hχ0 (by positivity) (n * 2 ^ m)) _
    have htend : Tendsto (fun m : ℕ ↦ I_sup + ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m) * μ Set.univ)
        atTop (𝓝 (I_sup + 0)) := by
      refine Tendsto.add tendsto_const_nhds ?_
      have h0 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      simpa using ENNReal.Tendsto.mul_const h0 (Or.inr (measure_ne_top μ Set.univ))
    exact ge_of_tendsto (by simpa using htend) (Eventually.of_forall h_step)
  have hsup_eq : ∫⁻ y, ENNReal.ofReal (χ y) ∂μ =
      ∫⁻ y, ⨆ n : ℕ, min (ENNReal.ofReal (χ y)) (n : ℝ≥0∞) ∂μ :=
    lintegral_congr fun y ↦ by rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  rw [hsup_eq, lintegral_iSup (fun n ↦ (hχ.measurable.ennreal_ofReal).min measurable_const)
    fun _ _ hmn y ↦ min_le_min_left _ (Nat.cast_le.mpr hmn)]
  exact iSup_le h_trunc

/-- Lower semicontinuous Bochner integral approximation (Corollary 4.54,
`ℝ`-valued form) for an integrable nonnegative lower semicontinuous function against a finite
regular Borel measure on a compact Hausdorff space. -/
theorem integral_eq_sSup_continuousMap (μ : Measure Y) [IsFiniteMeasure μ] [μ.Regular]
    {χ : Y → ℝ} (hχ : LowerSemicontinuous χ) (hχ0 : ∀ y, 0 ≤ χ y)
    (hχ_int : Integrable χ μ) :
    ∫ y, χ y ∂μ = sSup { ∫ y, φ y ∂μ | (φ : C(Y, ℝ)) (_ : ∀ x, 0 ≤ φ x ∧ φ x ≤ χ x) } := by
  let S : Set ℝ := { ∫ y, φ y ∂μ | (φ : C(Y, ℝ)) (_ : ∀ x, 0 ≤ φ x ∧ φ x ≤ χ x) }
  have h0S : 0 ∈ S := ⟨0, fun x ↦ ⟨le_rfl, hχ0 x⟩, by simp⟩
  have hbdd : BddAbove S := ⟨∫ y, χ y ∂μ, by
    rintro _ ⟨φ, hφ, rfl⟩
    exact integral_mono (φ.integrable μ) hχ_int fun x ↦ (hφ x).2⟩
  refine le_antisymm ?_ (csSup_le ⟨0, h0S⟩ fun r ⟨φ, hφ, hr⟩ ↦
    hr ▸ integral_mono (φ.integrable μ) hχ_int fun x ↦ (hφ x).2)
  have h_enn : ENNReal.ofReal (∫ y, χ y ∂μ) ≤ ENNReal.ofReal (sSup S) := by
    rw [ofReal_integral_eq_lintegral_ofReal hχ_int (ae_of_all _ hχ0),
      lintegral_ofReal_eq_iSup_continuousMap μ hχ hχ0]
    refine iSup_le fun φ ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (φ.1.integrable μ)
      (ae_of_all _ fun y ↦ (φ.2 y).1)]
    exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨φ.1, φ.2, rfl⟩)
  exact (ENNReal.ofReal_le_ofReal_iff (le_csSup hbdd h0S)).mp h_enn

end LSCIntegralApprox

end SemicontinuousApprox

end Papers.arxiv_1708_00091
