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

public import PaperLib.InformationTheory.Coding.CyclicCode
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_1705_07011.DensityEvolution

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Coordinate-Transitive Symmetry, Cyclic Reed–Solomon Codes, and Unconditional BDD Bounds

This module removes any auxiliary symmetry assumptions (`hA0`, `hA1`, or existential BDD decoder
hypotheses) from the Appendix A combinatorial analysis of `arXiv:1705.07011v7`
by deriving them unconditionally from coordinate-transitive permutation symmetry and cyclicity:

1. **Coordinate-Transitive Linear Codes (`IsCoordinateTransitiveCode`)**: defines coordinate
   transitivity of `C : TauCeti.LinearCode F ι` via `TauCeti.permutationAut C`, proves that every
   cyclic linear code (`TauCeti.IsCyclicCode C`) is coordinate-transitive, and proves the exact
   coordinate-zero weight-partition identities `(hA0)` and `(hA1)` by double counting over
   `Fin n`.
2. **Canonical Bounded Distance Decoder & Unconditional BDD/DE Bounds (`canonicalBDD`)**:
   constructs the canonical radius-`t` bounded distance decoder whenever
   `2 * t + 1 ≤ C.hammingMinDist`, deduces unconditional combinatorial error and miscorrection
   identities and `[0, 1]` probability-interval membership for `bddErrSymbolProb` and
   `bddMiscorrSymbolProb`, and specializes `gldpcDEMap`, `scGldpcWindowIter`, and
   `scGldpcPostFECProb` unconditionally to coordinate-transitive
   `[q - 1, q - 1 - 2 * t, 2 * t + 1]_q` MDS codes.
3. **Cyclic Primitive Reed–Solomon Component Codes (`primitiveReedSolomonCode`)**: constructs the
   cyclic `[q - 1, q - 1 - 2 * t, 2 * t + 1]_q` Reed–Solomon evaluation code over any finite
   field `F` using a generator `γ` of `Fˣ`, verifies cyclicity, coordinate transitivity, `IsMDS`,
   dimension, and minimum Hamming distance, and gives a joint `[3, 1, 3]_4` non-vacuity witness
   over `GaloisField 2 2`.

## Main declarations

* `Papers.arxiv_1705_07011.IsCoordinateTransitiveCode`,
  `Papers.arxiv_1705_07011.isCoordinateTransitiveCode_of_isCyclicCode`.
* `Papers.arxiv_1705_07011.card_weight_and_zero_ne_zero_eq_of_isCoordinateTransitive`,
  `Papers.arxiv_1705_07011.card_weight_and_zero_eq_zero_eq_of_isCoordinateTransitive`.
* `Papers.arxiv_1705_07011.canonicalBDD`,
  `Papers.arxiv_1705_07011.isBoundedDistanceDecoder_canonicalBDD`,
  `Papers.arxiv_1705_07011.card_bddErrDecodedWords_div_eq_of_isCyclicCode`,
  `Papers.arxiv_1705_07011.card_bddMiscorrDecodedWords_div_eq_of_isCyclicCode`,
  `Papers.arxiv_1705_07011.bddErrSymbolProb_mem_Icc_of_isCoordinateTransitive`,
  `Papers.arxiv_1705_07011.bddMiscorrSymbolProb_mem_Icc_of_isCoordinateTransitive`,
  `Papers.arxiv_1705_07011.gldpcDEMap_mem_Icc_of_isCoordinateTransitive_mds`,
  `Papers.arxiv_1705_07011.scGldpcPostFECProb_gldpcDEMap_mem_Icc_of_isCoordinateTransitive_mds`.
* `Papers.arxiv_1705_07011.primitiveRSEvalLocus`,
  `Papers.arxiv_1705_07011.primitiveReedSolomonCode`,
  `Papers.arxiv_1705_07011.isCyclicCode_primitiveReedSolomonCode`,
  `Papers.arxiv_1705_07011.isMDS_primitiveReedSolomonCode`,
  `Papers.arxiv_1705_07011.exists_cyclic_mds_componentCode`,
  `Papers.arxiv_1705_07011.appendixA_cyclic_mds_nonvacuity_gf4`.

## Source correspondence

Corresponds to Appendix A (lines 540–690) of `CMH_finalversion_v02_arxive.tex`
(`arXiv:1705.07011v7`, compiled under `\mathtoolsset{showonlyrefs}`), proving the
coordinate-symmetry assumption used in Equations (5)–(7) and the unnumbered MDS weight distribution
display unconditionally for cyclic and coordinate-transitive component codes (including
Reed–Solomon codes).

## Formalization notes

Uses the repaired Appendix A MDS weight distribution `mdsWeightDistribution` from
`Papers.arxiv_1705_07011.DensityEvolution` (see `README.md`).
-/

public section

noncomputable section

open scoped BigOperators
open Finset

namespace Papers.arxiv_1705_07011

/-! ### 1. Coordinate-Transitive Linear Codes and Cyclic Symmetry -/

section CoordinateTransitive

/-- A linear code `C : TauCeti.LinearCode F ι` is **coordinate-transitive** (coordinate-symmetric)
if for all coordinate indices `i j : ι`, there exists a coordinate permutation `e : Equiv.Perm ι`
sending `i` to `j` whose induced permutation map `LinearEquiv.funCongrLeft F F e.symm` belongs to
the permutation automorphism group `TauCeti.permutationAut C`. -/
@[expose] def IsCoordinateTransitiveCode {ι F : Type*} [Semiring F]
    (C : TauCeti.LinearCode F ι) : Prop :=
  ∀ i j : ι, ∃ e : Equiv.Perm ι,
    e i = j ∧ LinearEquiv.funCongrLeft F F e.symm ∈ TauCeti.permutationAut C

/-- Definitional unfolding of `IsCoordinateTransitiveCode`. -/
theorem isCoordinateTransitiveCode_def {ι F : Type*} [Semiring F] (C : TauCeti.LinearCode F ι) :
    IsCoordinateTransitiveCode C ↔
      ∀ i j : ι, ∃ e : Equiv.Perm ι,
        e i = j ∧ LinearEquiv.funCongrLeft F F e.symm ∈ TauCeti.permutationAut C :=
  Iff.rfl

/-- Characterization of `IsCoordinateTransitiveCode` in terms of `Submodule.map` invariance under
coordinate permutations `e : Equiv.Perm ι` with `e i = j`. -/
theorem isCoordinateTransitiveCode_iff_map_eq {ι F : Type*} [Semiring F]
    (C : TauCeti.LinearCode F ι) :
    IsCoordinateTransitiveCode C ↔
      ∀ i j : ι, ∃ e : Equiv.Perm ι,
        e i = j ∧
          C.map (LinearEquiv.funCongrLeft F F e.symm : (ι → F) →ₗ[F] (ι → F)) = C := by
  refine forall₂_congr fun i j ↦ exists_congr fun e ↦ and_congr_right fun _ ↦ ?_
  rw [TauCeti.mem_permutationAut,
    and_iff_right (TauCeti.funCongrLeft_mem_permutationGroup e)]

private lemma cyclicShiftPerm_pow_apply_val {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (((TauCeti.cyclicShiftPerm n) ^ k) i : ℕ) = ((i : ℕ) + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

private lemma funCongrLeft_cyclicShiftPerm_pow (F : Type*) [Semiring F] (n k : ℕ) :
    LinearEquiv.funCongrLeft F F ((TauCeti.cyclicShiftPerm n) ^ k).symm =
      (TauCeti.cyclicShiftEquiv F n) ^ k := by
  induction k with
  | zero =>
    ext v i
    rfl
  | succ k ih =>
    ext v i
    rw [pow_succ' (TauCeti.cyclicShiftEquiv F n), mul_apply_eq_comp,
      TauCeti.cyclicShiftEquiv_apply, ← ih]
    rfl

/-- Every cyclic linear code (`TauCeti.IsCyclicCode C`) is coordinate-transitive. -/
theorem isCoordinateTransitiveCode_of_isCyclicCode {n : ℕ} {F : Type*} [Semiring F]
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) :
    IsCoordinateTransitiveCode C := by
  intro i j
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let k : ℕ := m + 1 - i.1 + j.1
    refine ⟨(TauCeti.cyclicShiftPerm (m + 1)) ^ k, ?_, ?_⟩
    · apply Fin.ext
      rw [cyclicShiftPerm_pow_apply_val]
      have hik : i.1 + k = (m + 1) + j.1 := by dsimp [k]; omega
      rw [hik, Nat.add_mod_left, Nat.mod_eq_of_lt j.2]
    · rw [funCongrLeft_cyclicShiftPerm_pow]
      exact (TauCeti.permutationAut C).pow_mem
        (TauCeti.isCyclicCode_iff_mem_permutationAut.mp hC) k

/-- For a coordinate-transitive linear code `C` of length `n`, the number of weight-`w` codewords
nonzero at coordinate `i` does not depend on `i`. -/
theorem card_weight_and_coord_ne_zero_eq_of_isCoordinateTransitive {n : ℕ} {F : Type*}
    [Semiring F] [Fintype F] [DecidableEq F] {C : TauCeti.LinearCode F (Fin n)}
    (hC : IsCoordinateTransitiveCode C) [DecidablePred (· ∈ C)] (w : ℕ) (i j : Fin n) :
    (Finset.univ.filter fun c : Fin n → F ↦
        c ∈ C ∧ hammingNorm c = w ∧ c i ≠ 0).card =
      (Finset.univ.filter fun c : Fin n → F ↦
        c ∈ C ∧ hammingNorm c = w ∧ c j ≠ 0).card := by
  obtain ⟨e, he, heAut⟩ := hC i j
  let f : (Fin n → F) ≃ₗ[F] (Fin n → F) := LinearEquiv.funCongrLeft F F e.symm
  have hf_mem : ∀ c : Fin n → F, c ∈ C ↔ f c ∈ C := fun c ↦ by
    refine ⟨fun hc ↦ TauCeti.apply_mem_of_mem_permutationAut heAut hc, fun hfc ↦ ?_⟩
    have hinv :=
      TauCeti.apply_mem_of_mem_permutationAut ((TauCeti.permutationAut C).inv_mem heAut) hfc
    have hback : (LinearEquiv.funCongrLeft F F e.symm)⁻¹ (f c) = c := by
      ext k; simp [f]
    exact hback ▸ hinv
  have hf_norm : ∀ c : Fin n → F, hammingNorm (f c) = hammingNorm c := fun c ↦
    TauCeti.hammingNorm_permutationAut_apply ⟨f, heAut⟩ c
  have hf_coord : ∀ c : Fin n → F, f c j = c i := fun c ↦ by
    dsimp [f]
    rw [← he]
    simp
  refine Finset.card_bij (fun c _ ↦ f c) ?_ (fun _ _ _ _ h ↦ f.injective h) ?_
  · intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨Finset.mem_univ _, (hf_mem c).mp hc.2.1, (hf_norm c).trans hc.2.2.1,
      (hf_coord c).symm ▸ hc.2.2.2⟩
  · intro c' hc'
    rw [Finset.mem_filter] at hc'
    refine ⟨f.symm c', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩,
      f.apply_symm_apply c'⟩
    · exact (hf_mem (f.symm c')).mpr (by simpa using hc'.2.1)
    · rw [← hf_norm (f.symm c'), f.apply_symm_apply]; exact hc'.2.2.1
    · rw [← hf_coord (f.symm c'), f.apply_symm_apply]; exact hc'.2.2.2

/-- Exact double-counting proof of the coordinate-zero nonzero-entry weight identity `(hA1)` on
any coordinate-transitive linear code `C` of positive length `n`. -/
theorem card_weight_and_zero_ne_zero_eq_of_isCoordinateTransitive {n : ℕ} [NeZero n] {F : Type*}
    [Semiring F] [Fintype F] [DecidableEq F] {C : TauCeti.LinearCode F (Fin n)}
    (hC : IsCoordinateTransitiveCode C) [DecidablePred (· ∈ C)] (w : ℕ) :
    ((Finset.univ.filter fun c : Fin n → F ↦
        c ∈ C ∧ hammingNorm c = w ∧ c 0 ≠ 0).card : ℝ) =
      ((w : ℝ) / (n : ℝ)) * ((C : Set (Fin n → F)).weightDistribution w : ℝ) := by
  classical
  let Cw : Finset (Fin n → F) :=
    Finset.univ.filter fun c : Fin n → F ↦ c ∈ C ∧ hammingNorm c = w
  let S₁ (j : Fin n) : Finset (Fin n → F) :=
    Finset.univ.filter fun c : Fin n → F ↦ c ∈ C ∧ hammingNorm c = w ∧ c j ≠ 0
  have hcw_card : Cw.card = (C : Set (Fin n → F)).weightDistribution w := by
    have hfin : (C : Set (Fin n → F)).Finite := Set.toFinite _
    rw [Set.weightDistribution_eq_card_filter hfin w]
    refine Finset.card_bij (fun c _ ↦ c) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro c hc
      rw [Finset.mem_filter] at hc ⊢
      exact ⟨hfin.mem_toFinset.mpr hc.2.1, hc.2.2⟩
    · intro c hc
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hc
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1, hc.2⟩, rfl⟩
  have hsum_j :
      (∑ j : Fin n, (S₁ j).card) = n * (S₁ 0).card := by
    have hconst : ∀ j : Fin n, (S₁ j).card = (S₁ 0).card := fun j ↦
      card_weight_and_coord_ne_zero_eq_of_isCoordinateTransitive hC w j 0
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hdouble :
      (∑ j : Fin n, (S₁ j).card) = w * Cw.card := by
    have hfilt_eq (j : Fin n) :
        (S₁ j).card = ∑ c ∈ Cw, (if c j ≠ 0 then 1 else 0) := by
      have hs : S₁ j = Cw.filter fun c ↦ c j ≠ 0 := by
        ext c; simp only [S₁, Cw, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
      rw [hs, Finset.card_filter]
    simp_rw [hfilt_eq]
    rw [Finset.sum_comm]
    have hrow : ∀ c ∈ Cw, (∑ j : Fin n, if c j ≠ 0 then 1 else 0) = w := fun c hc ↦ by
      have hcw := (Finset.mem_filter.mp hc).2
      rw [← hcw.2, hammingNorm, Finset.card_filter]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, mul_comm]
  have hnat : n * (S₁ 0).card = w * (C : Set (Fin n → F)).weightDistribution w := by
    rw [← hsum_j, hdouble, hcw_card]
  have hreal : (n : ℝ) * ((S₁ 0).card : ℝ) =
      (w : ℝ) * ((C : Set (Fin n → F)).weightDistribution w : ℝ) := by
    exact_mod_cast hnat
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hS_eq :
      (Finset.univ.filter fun c : Fin n → F ↦
          c ∈ C ∧ hammingNorm c = w ∧ c 0 ≠ 0).card = (S₁ 0).card := by
    congr 1
  rw [hS_eq, div_mul_eq_mul_div, eq_div_iff hn_ne]
  linarith

/-- Exact complement double-counting proof of the coordinate-zero zero-entry weight identity `(hA0)`
on any coordinate-transitive linear code `C` of positive length `n`. -/
theorem card_weight_and_zero_eq_zero_eq_of_isCoordinateTransitive {n : ℕ} [NeZero n] {F : Type*}
    [Semiring F] [Fintype F] [DecidableEq F] {C : TauCeti.LinearCode F (Fin n)}
    (hC : IsCoordinateTransitiveCode C) [DecidablePred (· ∈ C)] (w : ℕ) :
    ((Finset.univ.filter fun c : Fin n → F ↦
        c ∈ C ∧ hammingNorm c = w ∧ c 0 = 0).card : ℝ) =
      (((n : ℝ) - (w : ℝ)) / (n : ℝ)) * ((C : Set (Fin n → F)).weightDistribution w : ℝ) := by
  classical
  let Cw : Finset (Fin n → F) :=
    Finset.univ.filter fun c : Fin n → F ↦ c ∈ C ∧ hammingNorm c = w
  have hcw_card : (Cw.card : ℝ) = ((C : Set (Fin n → F)).weightDistribution w : ℝ) := by
    have hfin : (C : Set (Fin n → F)).Finite := Set.toFinite _
    congr 1
    rw [Set.weightDistribution_eq_card_filter hfin w]
    refine Finset.card_bij (fun c _ ↦ c) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro c hc
      rw [Finset.mem_filter] at hc ⊢
      exact ⟨hfin.mem_toFinset.mpr hc.2.1, hc.2.2⟩
    · intro c hc
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hc
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1, hc.2⟩, rfl⟩
  have hsplit :
      (Cw.filter fun c ↦ c 0 = 0).card + (Cw.filter fun c ↦ c 0 ≠ 0).card = Cw.card := by
    simpa using Finset.card_filter_add_card_filter_not (s := Cw) (fun c ↦ c 0 = 0)
  have hsplit_real :
      ((Cw.filter fun c ↦ c 0 = 0).card : ℝ) + ((Cw.filter fun c ↦ c 0 ≠ 0).card : ℝ) =
        ((C : Set (Fin n → F)).weightDistribution w : ℝ) := by
    rw [← hcw_card]
    exact_mod_cast hsplit
  have hS0_eq :
      (Finset.univ.filter fun c : Fin n → F ↦
          c ∈ C ∧ hammingNorm c = w ∧ c 0 = 0).card =
        (Cw.filter fun c ↦ c 0 = 0).card := by
    congr 1; ext c; simp only [Cw, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  have hS1_eq :
      (Finset.univ.filter fun c : Fin n → F ↦
          c ∈ C ∧ hammingNorm c = w ∧ c 0 ≠ 0).card =
        (Cw.filter fun c ↦ c 0 ≠ 0).card := by
    congr 1; ext c; simp only [Cw, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  have hA1 := card_weight_and_zero_ne_zero_eq_of_isCoordinateTransitive hC w
  rw [hS1_eq] at hA1
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [hS0_eq]
  calc ((Cw.filter fun c ↦ c 0 = 0).card : ℝ)
      = ((C : Set (Fin n → F)).weightDistribution w : ℝ) -
          ((Cw.filter fun c ↦ c 0 ≠ 0).card : ℝ) := by linarith
    _ = ((C : Set (Fin n → F)).weightDistribution w : ℝ) -
          ((w : ℝ) / (n : ℝ)) * ((C : Set (Fin n → F)).weightDistribution w : ℝ) := by rw [hA1]
    _ = (((n : ℝ) - (w : ℝ)) / (n : ℝ)) * ((C : Set (Fin n → F)).weightDistribution w : ℝ) := by
          field_simp [hn_ne]

end CoordinateTransitive

/-! ### 2. Canonical Bounded Distance Decoder and Unconditional Appendix A Bounds -/

section UnconditionalBDD

/-- Canonical radius-`t` bounded distance decoder on a code `C : Set (Fin n → F)` over a finite
alphabet `F`, returning the unique codeword in `C` within Hamming distance `t` of `r` (when
`2 * t + 1 ≤ C.hammingMinDist`). -/
@[expose] def canonicalBDD {n : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    (C : Set (Fin n → F)) (t : ℕ) (r : Fin n → F) : Option (Fin n → F) :=
  let _ : DecidablePred (· ∈ C) := Classical.decPred _
  (Finset.univ.filter fun c : Fin n → F ↦ c ∈ C ∧ hammingDist r c ≤ t).toList.head?

/-- Definitional unfolding of `canonicalBDD`. -/
theorem canonicalBDD_def {n : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    (C : Set (Fin n → F)) (t : ℕ) (r : Fin n → F) :
    canonicalBDD C t r =
      let _ : DecidablePred (· ∈ C) := Classical.decPred _
      (Finset.univ.filter fun c : Fin n → F ↦ c ∈ C ∧ hammingDist r c ≤ t).toList.head? :=
  rfl

/-- `canonicalBDD C t` satisfies `IsBoundedDistanceDecoder C t` whenever
`2 * t + 1 ≤ C.hammingMinDist`. -/
theorem isBoundedDistanceDecoder_canonicalBDD {n : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {C : Set (Fin n → F)} {t : ℕ} (hd : 2 * t + 1 ≤ C.hammingMinDist) :
    IsBoundedDistanceDecoder C t (canonicalBDD C t) := by
  intro r c
  classical
  let ballCw : Finset (Fin n → F) :=
    Finset.univ.filter fun c' ↦ c' ∈ C ∧ hammingDist r c' ≤ t
  have hcanon : canonicalBDD C t r = ballCw.toList.head? := by
    rw [canonicalBDD_def]
  rw [hcanon]
  constructor
  · intro h
    have hmem := List.mem_of_head? h
    rw [Finset.mem_toList, Finset.mem_filter] at hmem
    exact hmem.2
  · rintro ⟨hc, hdc⟩
    have hsub : (ballCw : Set (Fin n → F)).Subsingleton := by
      intro c₁ hc₁ c₂ hc₂
      rw [Finset.mem_coe, Finset.mem_filter] at hc₁ hc₂
      exact TauCeti.eq_of_mem_hammingBall_of_two_mul_add_one_le_hammingMinDist hd hc₁.2.1 hc₂.2.1
        (TauCeti.mem_hammingBall.mpr (hammingDist_comm r c₁ ▸ hc₁.2.2))
        (TauCeti.mem_hammingBall.mpr (hammingDist_comm r c₂ ▸ hc₂.2.2))
    have hc_mem : c ∈ ballCw := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc, hdc⟩
    have heq : ballCw = {c} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hc_mem, fun x hx ↦ hsub hx hc_mem⟩
    simp [heq]

/-- Unconditional Equation (6) combinatorial identity for `bddErrSymbolProb` on any
coordinate-transitive linear code `C` (and any `IsBoundedDistanceDecoder C t dec`). -/
theorem card_bddErrDecodedWords_div_eq_of_isCoordinateTransitive
    {n q t i : ℕ} [NeZero n] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {C : TauCeti.LinearCode F (Fin n)} {dec : (Fin n → F) → Option (Fin n → F)}
    (hq : Fintype.card F = q) (hi : i ≤ n - 1)
    (hC : IsCoordinateTransitiveCode C)
    (hd : 2 * t + 1 ≤ (C : Set (Fin n → F)).hammingMinDist)
    (hdec : IsBoundedDistanceDecoder (C : Set (Fin n → F)) t dec) :
    ((bddErrDecodedWords n F dec i).card : ℝ) / ((bddErrCondWords n F i).card : ℝ) =
      bddErrSymbolProb q n t (fun w ↦ ((C : Set (Fin n → F)).weightDistribution w : ℝ)) i := by
  classical
  exact card_bddErrDecodedWords_div_eq_bddErrSymbolProb hq hi hd hdec _
    (fun w _ ↦ card_weight_and_zero_eq_zero_eq_of_isCoordinateTransitive hC w)

/-- Unconditional Equation (6) combinatorial identity for `bddErrSymbolProb` on any cyclic linear
code `C`. -/
theorem card_bddErrDecodedWords_div_eq_of_isCyclicCode
    {n q t i : ℕ} [NeZero n] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {C : TauCeti.LinearCode F (Fin n)} {dec : (Fin n → F) → Option (Fin n → F)}
    (hq : Fintype.card F = q) (hi : i ≤ n - 1)
    (hC : TauCeti.IsCyclicCode C)
    (hd : 2 * t + 1 ≤ (C : Set (Fin n → F)).hammingMinDist)
    (hdec : IsBoundedDistanceDecoder (C : Set (Fin n → F)) t dec) :
    ((bddErrDecodedWords n F dec i).card : ℝ) / ((bddErrCondWords n F i).card : ℝ) =
      bddErrSymbolProb q n t (fun w ↦ ((C : Set (Fin n → F)).weightDistribution w : ℝ)) i :=
  card_bddErrDecodedWords_div_eq_of_isCoordinateTransitive
    hq hi (isCoordinateTransitiveCode_of_isCyclicCode hC) hd hdec

/-- Unconditional Equation (7) combinatorial identity for `bddMiscorrSymbolProb` on any
coordinate-transitive linear code `C`. -/
theorem card_bddMiscorrDecodedWords_div_eq_of_isCoordinateTransitive
    {n q t i : ℕ} [NeZero n] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {C : TauCeti.LinearCode F (Fin n)} {dec : (Fin n → F) → Option (Fin n → F)}
    (hq : Fintype.card F = q) (hi : i ≤ n - 1)
    (hC : IsCoordinateTransitiveCode C)
    (hd : 2 * t + 1 ≤ (C : Set (Fin n → F)).hammingMinDist)
    (hdec : IsBoundedDistanceDecoder (C : Set (Fin n → F)) t dec) :
    ((bddMiscorrDecodedWords n F dec i).card : ℝ) / ((bddMiscorrCondWords n F i).card : ℝ) =
      bddMiscorrSymbolProb q n t
        (fun w ↦ ((C : Set (Fin n → F)).weightDistribution w : ℝ)) i := by
  classical
  exact card_bddMiscorrDecodedWords_div_eq_bddMiscorrSymbolProb hq hi hd hdec _
    (fun w _ ↦ card_weight_and_zero_ne_zero_eq_of_isCoordinateTransitive hC w)

/-- Unconditional Equation (7) combinatorial identity for `bddMiscorrSymbolProb` on any cyclic
linear code `C`. -/
theorem card_bddMiscorrDecodedWords_div_eq_of_isCyclicCode
    {n q t i : ℕ} [NeZero n] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {C : TauCeti.LinearCode F (Fin n)} {dec : (Fin n → F) → Option (Fin n → F)}
    (hq : Fintype.card F = q) (hi : i ≤ n - 1)
    (hC : TauCeti.IsCyclicCode C)
    (hd : 2 * t + 1 ≤ (C : Set (Fin n → F)).hammingMinDist)
    (hdec : IsBoundedDistanceDecoder (C : Set (Fin n → F)) t dec) :
    ((bddMiscorrDecodedWords n F dec i).card : ℝ) / ((bddMiscorrCondWords n F i).card : ℝ) =
      bddMiscorrSymbolProb q n t
        (fun w ↦ ((C : Set (Fin n → F)).weightDistribution w : ℝ)) i :=
  card_bddMiscorrDecodedWords_div_eq_of_isCoordinateTransitive
    hq hi (isCoordinateTransitiveCode_of_isCyclicCode hC) hd hdec

/-- Unconditional `[0, 1]` probability bound for `bddErrSymbolProb` on any coordinate-transitive
linear code `C` satisfying `2 * t + 1 ≤ C.hammingMinDist` (for all `i ≤ n - 1`). -/
theorem bddErrSymbolProb_mem_Icc_of_isCoordinateTransitive
    {n q t i : ℕ} [NeZero n] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {C : TauCeti.LinearCode F (Fin n)}
    (hq : Fintype.card F = q) (hi : i ≤ n - 1)
    (hC : IsCoordinateTransitiveCode C)
    (hd : 2 * t + 1 ≤ (C : Set (Fin n → F)).hammingMinDist) :
    bddErrSymbolProb q n t (fun w ↦ ((C : Set (Fin n → F)).weightDistribution w : ℝ)) i ∈
      Set.Icc (0 : ℝ) 1 := by
  let dec := canonicalBDD (C : Set (Fin n → F)) t
  have hdec := isBoundedDistanceDecoder_canonicalBDD (C := (C : Set (Fin n → F))) hd
  have heq := card_bddErrDecodedWords_div_eq_of_isCoordinateTransitive
    hq hi hC hd hdec
  rw [← heq]
  have hsub : (bddErrDecodedWords n F dec i).card ≤ (bddErrCondWords n F i).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hle : ((bddErrDecodedWords n F dec i).card : ℝ) ≤ ((bddErrCondWords n F i).card : ℝ) :=
    Nat.cast_le.mpr hsub
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  by_cases h0 : (bddErrCondWords n F i).card = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < ((bddErrCondWords n F i).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    exact (div_le_one hpos).mpr hle

/-- Unconditional `[0, 1]` probability bound for `bddMiscorrSymbolProb` on any
coordinate-transitive linear code `C` satisfying `2 * t + 1 ≤ C.hammingMinDist` (for all
`i ≤ n - 1`). -/
theorem bddMiscorrSymbolProb_mem_Icc_of_isCoordinateTransitive
    {n q t i : ℕ} [NeZero n] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {C : TauCeti.LinearCode F (Fin n)}
    (hq : Fintype.card F = q) (hi : i ≤ n - 1)
    (hC : IsCoordinateTransitiveCode C)
    (hd : 2 * t + 1 ≤ (C : Set (Fin n → F)).hammingMinDist) :
    bddMiscorrSymbolProb q n t (fun w ↦ ((C : Set (Fin n → F)).weightDistribution w : ℝ)) i ∈
      Set.Icc (0 : ℝ) 1 := by
  let dec := canonicalBDD (C : Set (Fin n → F)) t
  have hdec := isBoundedDistanceDecoder_canonicalBDD (C := (C : Set (Fin n → F))) hd
  have heq := card_bddMiscorrDecodedWords_div_eq_of_isCoordinateTransitive
    hq hi hC hd hdec
  rw [← heq]
  have hsub : (bddMiscorrDecodedWords n F dec i).card ≤ (bddMiscorrCondWords n F i).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hle :
      ((bddMiscorrDecodedWords n F dec i).card : ℝ) ≤ ((bddMiscorrCondWords n F i).card : ℝ) :=
    Nat.cast_le.mpr hsub
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  by_cases h0 : (bddMiscorrCondWords n F i).card = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < ((bddMiscorrCondWords n F i).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    exact (div_le_one hpos).mpr hle

/-- Unconditional `[0, 1]` invariance of the GLDPC density evolution map `gldpcDEMap` when coupled
to any coordinate-transitive component linear code `C` satisfying `2 * t + 1 ≤ C.hammingMinDist`. -/
theorem gldpcDEMap_mem_Icc_of_isCoordinateTransitive
    {n q t : ℕ} [NeZero n] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {C : TauCeti.LinearCode F (Fin n)}
    (hq : Fintype.card F = q) (hC : IsCoordinateTransitiveCode C)
    (hd : 2 * t + 1 ≤ (C : Set (Fin n → F)).hammingMinDist)
    {x pS : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hpS : pS ∈ Set.Icc (0 : ℝ) 1) :
    gldpcDEMap n
      (bddErrSymbolProb q n t (fun w ↦ ((C : Set (Fin n → F)).weightDistribution w : ℝ)))
      (bddMiscorrSymbolProb q n t (fun w ↦ ((C : Set (Fin n → F)).weightDistribution w : ℝ)))
      x pS ∈ Set.Icc (0 : ℝ) 1 :=
  gldpcDEMap_mem_Icc (NeZero.one_le) hx hpS fun i hi ↦
    ⟨bddErrSymbolProb_mem_Icc_of_isCoordinateTransitive hq (by omega) hC hd,
     bddMiscorrSymbolProb_mem_Icc_of_isCoordinateTransitive hq (by omega) hC hd⟩

private lemma bddErrSymbolProb_congr_of_lt {q n t : ℕ} {A B : ℕ → ℝ} {i : ℕ}
    (hAB : ∀ alpha : ℕ, 1 ≤ alpha → A alpha = B alpha) :
    bddErrSymbolProb q n t A i = bddErrSymbolProb q n t B i := by
  rw [bddErrSymbolProb_def, bddErrSymbolProb_def]
  split_ifs with hit
  · congr 1
    refine Finset.sum_congr rfl fun delta hdelta ↦ Finset.sum_congr rfl fun j hj ↦
      Finset.sum_congr rfl fun z hz ↦ ?_
    have hd1 := (Finset.mem_Icc.mp hdelta).1
    have hdt := (Finset.mem_Icc.mp hdelta).2
    have hj_lt := Finset.mem_range.mp hj
    have hz_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
    have halpha : 1 ≤ deAlpha i (delta : ℤ) (j : ℤ) (z : ℤ) := by
      rw [deAlpha_def]; omega
    dsimp only
    rw [hAB (deAlpha i (delta : ℤ) (j : ℤ) (z : ℤ)).toNat (by omega)]
  · rfl

private lemma bddMiscorrSymbolProb_congr_of_lt {q n t : ℕ} {A B : ℕ → ℝ} {i : ℕ}
    (hAB : ∀ alpha : ℕ, 1 ≤ alpha → A alpha = B alpha) :
    bddMiscorrSymbolProb q n t A i = bddMiscorrSymbolProb q n t B i := by
  rw [bddMiscorrSymbolProb_def, bddMiscorrSymbolProb_def]
  split_ifs with hit
  · refine Finset.sum_congr rfl fun delta _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp only
    rw [hAB ((deAlpha i (delta : ℤ) (j : ℤ) (z : ℤ)).toNat + 1) (by omega)]
  · rfl

/-- Exact bridge equating the weight-enumerator DE probabilities of a coordinate-transitive
`[q - 1, q - 1 - 2 * t, 2 * t + 1]_q` MDS code `C` with those evaluated on the closed-form MDS
weight distribution `mdsWeightDistribution q t`, establishing unconditional `[0, 1]` invariance of
both `gldpcDEMap` and the post-FEC sliding-window DE average `scGldpcPostFECProb`. -/
theorem gldpcDEMap_mem_Icc_of_isCoordinateTransitive_mds
    {q t : ℕ} [NeZero (q - 1)] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {C : TauCeti.LinearCode F (Fin (q - 1))}
    (hq : Fintype.card F = q) (ht : 2 * t + 1 ≤ q - 1)
    (hC : IsCoordinateTransitiveCode C) (hmds : TauCeti.IsMDS C)
    (hdim : Module.finrank F C = q - 1 - 2 * t) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ pS ∈ Set.Icc (0 : ℝ) 1,
      gldpcDEMap (q - 1)
        (bddErrSymbolProb q (q - 1) t (mdsWeightDistribution q t))
        (bddMiscorrSymbolProb q (q - 1) t (mdsWeightDistribution q t))
        x pS ∈ Set.Icc (0 : ℝ) 1 := by
  have hd : (C : Set (Fin (q - 1) → F)).hammingMinDist = 2 * t + 1 := by
    rw [hmds.hammingMinDist_eq, Fintype.card_fin, hdim]; omega
  have hwt : ∀ alpha : ℕ, 1 ≤ alpha →
      ((C : Set (Fin (q - 1) → F)).weightDistribution alpha : ℝ) =
        mdsWeightDistribution q t alpha := fun alpha ha1 ↦ by
    have hint := TauCeti.LinearCode.int_weightDistribution_eq_of_isMDS C hmds ha1
    rw [hq, Fintype.card_fin, hd] at hint
    have hreal : ((C : Set (Fin (q - 1) → F)).weightDistribution alpha : ℝ) =
        (InformationTheory.mdsWeightCount q (q - 1) (2 * t + 1) alpha : ℝ) := by
      exact_mod_cast hint
    exact hreal.trans (mdsWeightCount_eq_mdsWeightDistribution ht ha1)
  intro x hx pS hpS
  have herr_eq :
      bddErrSymbolProb q (q - 1) t (mdsWeightDistribution q t) =
        bddErrSymbolProb q (q - 1) t
          (fun w ↦ ((C : Set (Fin (q - 1) → F)).weightDistribution w : ℝ)) :=
    funext fun _ ↦ (bddErrSymbolProb_congr_of_lt hwt).symm
  have hmis_eq :
      bddMiscorrSymbolProb q (q - 1) t (mdsWeightDistribution q t) =
        bddMiscorrSymbolProb q (q - 1) t
          (fun w ↦ ((C : Set (Fin (q - 1) → F)).weightDistribution w : ℝ)) :=
    funext fun _ ↦ (bddMiscorrSymbolProb_congr_of_lt hwt).symm
  rw [herr_eq, hmis_eq]
  exact gldpcDEMap_mem_Icc_of_isCoordinateTransitive hq hC hd.ge hx hpS

/-- End-to-end Appendix A sliding-window DE invariance: for any coordinate-transitive
`[q - 1, q - 1 - 2 * t, 2 * t + 1]_q` MDS component code `C`, the post-FEC spatial-average symbol
error probability `scGldpcPostFECProb S (scGldpcWindowIter W w f x0 pS ℓ)` remains in `[0, 1]` at
every iteration `ℓ` for every `[0, 1]`-valued initial profile `x0` and channel error rate `pS`. -/
theorem scGldpcPostFECProb_gldpcDEMap_mem_Icc_of_isCoordinateTransitive_mds
    {q t : ℕ} [NeZero (q - 1)] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {C : TauCeti.LinearCode F (Fin (q - 1))}
    (hq : Fintype.card F = q) (ht : 2 * t + 1 ≤ q - 1)
    (hC : IsCoordinateTransitiveCode C) (hmds : TauCeti.IsMDS C)
    (hdim : Module.finrank F C = q - 1 - 2 * t)
    (S : Finset ℤ) (hS : S.Nonempty) (W : Set ℤ) [DecidablePred (· ∈ W)]
    {w : ℕ} (hw : 1 ≤ w) {x0 : ℤ → ℝ} {pS : ℝ}
    (hx0 : ∀ k : ℤ, x0 k ∈ Set.Icc (0 : ℝ) 1) (hpS : pS ∈ Set.Icc (0 : ℝ) 1) (ell : ℕ) :
    scGldpcPostFECProb S
      (scGldpcWindowIter W w
        (gldpcDEMap (q - 1)
          (bddErrSymbolProb q (q - 1) t (mdsWeightDistribution q t))
          (bddMiscorrSymbolProb q (q - 1) t (mdsWeightDistribution q t)))
        x0 pS ell) ∈ Set.Icc (0 : ℝ) 1 :=
  scGldpcPostFECProb_scGldpcWindowIter_mem_Icc S hS W hw hx0
    (fun u hu ↦ gldpcDEMap_mem_Icc_of_isCoordinateTransitive_mds hq ht hC hmds hdim u hu pS hpS)
    ell

end UnconditionalBDD

/-! ### 3. Cyclic Primitive Reed–Solomon Component Codes over Finite Fields -/

section CyclicReedSolomon

/-- Existence of a primitive element (generator of `Fˣ`) for any finite field `F`. -/
private lemma exists_primitiveElement (F : Type*) [Field F] [Finite F] :
    ∃ γ : Fˣ, ∀ u : Fˣ, u ∈ Subgroup.zpowers γ :=
  IsCyclic.exists_generator

/-- Evaluation locus `i ↦ γ ^ i` on `Fin (Fintype.card F - 1)` for a unit `γ : Fˣ`. -/
@[expose] def primitiveRSEvalLocus (F : Type*) [Field F] [Fintype F] (γ : Fˣ) :
    Fin (Fintype.card F - 1) → F :=
  fun i ↦ (γ ^ (i : ℕ) : F)

/-- Definitional unfolding of `primitiveRSEvalLocus`. -/
theorem primitiveRSEvalLocus_def (F : Type*) [Field F] [Fintype F] (γ : Fˣ)
    (i : Fin (Fintype.card F - 1)) :
    primitiveRSEvalLocus F γ i = (γ ^ (i : ℕ) : F) :=
  rfl

/-- Whenever `γ : Fˣ` generates `Fˣ`, `primitiveRSEvalLocus F γ` is injective on
`Fin (Fintype.card F - 1)`. -/
theorem injective_primitiveRSEvalLocus {F : Type*} [Field F] [Fintype F]
    {γ : Fˣ} (hγ : ∀ u : Fˣ, u ∈ Subgroup.zpowers γ) :
    Function.Injective (primitiveRSEvalLocus F γ) := by
  classical
  have hord : orderOf γ = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card, Fintype.card_units]
  intro i j hij
  have hunit : γ ^ (i : ℕ) = γ ^ (j : ℕ) :=
    Units.ext (by simpa [primitiveRSEvalLocus_def] using hij)
  have hmod : (i : ℕ) ≡ (j : ℕ) [MOD orderOf γ] := pow_eq_pow_iff_modEq.mp hunit
  change (i : ℕ) % orderOf γ = (j : ℕ) % orderOf γ at hmod
  rw [hord, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at hmod
  exact Fin.ext hmod

/-- The cyclic `[q - 1, k, q - k]_q` Reed–Solomon evaluation code over a finite field `F` of size
`q = Fintype.card F`, evaluated at `1, γ, …, γ ^ (q - 2)` for a unit `γ : Fˣ`. -/
@[expose] def primitiveReedSolomonCode (F : Type*) [Field F] [Fintype F] (γ : Fˣ) (k : ℕ) :
    TauCeti.LinearCode F (Fin (Fintype.card F - 1)) :=
  TauCeti.reedSolomonCode (primitiveRSEvalLocus F γ) k

/-- Definitional unfolding of `primitiveReedSolomonCode`. -/
theorem primitiveReedSolomonCode_def (F : Type*) [Field F] [Fintype F] (γ : Fˣ) (k : ℕ) :
    primitiveReedSolomonCode F γ k = TauCeti.reedSolomonCode (primitiveRSEvalLocus F γ) k :=
  rfl

private lemma pow_mod_of_pow_eq_one {α : Type*} [Monoid α] {x : α} {n : ℕ} (hxn : x ^ n = 1)
    (m : ℕ) :
    x ^ (m % n) = x ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m n]
  rw [pow_add, pow_mul, hxn, one_pow, mul_one]

/-- For every generator `γ` of `Fˣ`, `primitiveReedSolomonCode F γ k` is a **cyclic linear code**
(`TauCeti.IsCyclicCode`). -/
theorem isCyclicCode_primitiveReedSolomonCode {F : Type*} [Field F] [Fintype F]
    {γ : Fˣ} (hγ : ∀ u : Fˣ, u ∈ Subgroup.zpowers γ) (k : ℕ) :
    TauCeti.IsCyclicCode (primitiveReedSolomonCode F γ k) := by
  classical
  let n : ℕ := Fintype.card F - 1
  have hn_pos : 0 < n := Nat.sub_pos_of_lt Fintype.one_lt_card
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hord : orderOf γ = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card, Fintype.card_units]
  have hgn : γ ^ n = 1 := by rw [← hord]; exact pow_orderOf_eq_one γ
  intro v hv
  rw [primitiveReedSolomonCode_def, TauCeti.mem_reedSolomonCode] at hv ⊢
  obtain ⟨f, hf_deg, hf_eval⟩ := hv
  let c : F := (γ : F) ^ (n - 1)
  have hc_ne : c ≠ 0 := pow_ne_zero _ (Units.ne_zero γ)
  let qPoly : Polynomial F := Polynomial.C c * Polynomial.X
  have hq_natDeg : qPoly.natDegree = 1 := Polynomial.natDegree_C_mul_X c hc_ne
  refine ⟨f.comp qPoly, ?_, fun i ↦ ?_⟩
  · rw [Polynomial.mem_degreeLT] at hf_deg ⊢
    by_cases hf0 : f = 0
    · simp [hf0] at hf_deg ⊢
    · have hfk : f.natDegree < k := (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr hf_deg
      by_cases hcomp0 : f.comp qPoly = 0
      · simp only [hcomp0, Polynomial.degree_zero]
        exact lt_of_le_of_lt bot_le (WithBot.coe_pos.mpr (Nat.zero_lt_of_lt hfk))
      · rw [Polynomial.degree_eq_natDegree hcomp0, Nat.cast_lt, Polynomial.natDegree_comp,
          hq_natDeg, mul_one]
        exact hfk
  · rw [Polynomial.eval_comp]
    have hq_eval : qPoly.eval (primitiveRSEvalLocus F γ i) =
        primitiveRSEvalLocus F γ ((TauCeti.cyclicShiftPerm n).symm i) := by
      rw [primitiveRSEvalLocus_def, primitiveRSEvalLocus_def]
      dsimp only [qPoly]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        TauCeti.cyclicShiftPerm_symm_apply_val]
      have hunit_pow : γ ^ ((i.1 + (n - 1)) % n) = γ ^ (i.1 + (n - 1)) :=
        pow_mod_of_pow_eq_one hgn (i.1 + (n - 1))
      have hcoe := congrArg (Units.val : Fˣ → F) hunit_pow
      simpa [c, pow_add, mul_comm] using hcoe.symm
    rw [hq_eval, hf_eval, TauCeti.cyclicShift_apply]

/-- `primitiveReedSolomonCode F γ k` is coordinate-transitive whenever `γ` generates `Fˣ`. -/
theorem isCoordinateTransitiveCode_primitiveReedSolomonCode {F : Type*} [Field F] [Fintype F]
    {γ : Fˣ} (hγ : ∀ u : Fˣ, u ∈ Subgroup.zpowers γ) (k : ℕ) :
    IsCoordinateTransitiveCode (primitiveReedSolomonCode F γ k) :=
  isCoordinateTransitiveCode_of_isCyclicCode (isCyclicCode_primitiveReedSolomonCode hγ k)

/-- `primitiveReedSolomonCode F γ k` is Maximum Distance Separable (`TauCeti.IsMDS`) whenever
`γ` generates `Fˣ` and `1 ≤ k ≤ Fintype.card F - 1`. -/
theorem isMDS_primitiveReedSolomonCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {γ : Fˣ} (hγ : ∀ u : Fˣ, u ∈ Subgroup.zpowers γ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card F - 1) :
    TauCeti.IsMDS (primitiveReedSolomonCode F γ k) :=
  TauCeti.isMDS_reedSolomonCode (injective_primitiveRSEvalLocus hγ) hk1 (by simpa using hk)

/-- Dimension `F`-finrank of `primitiveReedSolomonCode F γ k`. -/
theorem finrank_primitiveReedSolomonCode {F : Type*} [Field F] [Fintype F]
    {γ : Fˣ} (hγ : ∀ u : Fˣ, u ∈ Subgroup.zpowers γ) {k : ℕ} (hk : k ≤ Fintype.card F - 1) :
    Module.finrank F (primitiveReedSolomonCode F γ k) = k :=
  TauCeti.finrank_reedSolomonCode (injective_primitiveRSEvalLocus hγ) (by simpa using hk)

/-- Minimum Hamming distance of `primitiveReedSolomonCode F γ k`. -/
theorem hammingMinDist_primitiveReedSolomonCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {γ : Fˣ} (hγ : ∀ u : Fˣ, u ∈ Subgroup.zpowers γ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card F - 1) :
    (primitiveReedSolomonCode F γ k : Set (Fin (Fintype.card F - 1) → F)).hammingMinDist =
      Fintype.card F - 1 - k + 1 := by
  rw [primitiveReedSolomonCode_def,
    TauCeti.hammingMinDist_reedSolomonCode (injective_primitiveRSEvalLocus hγ) hk1
      (by simpa using hk)]
  simp

/-- **Joint existence of cyclic MDS component codes for Appendix A**: for every finite field `F`
of cardinality `q` and every `t : ℕ` with `2 * t + 1 ≤ q - 1`, there exists a
`[q - 1, q - 1 - 2 * t, 2 * t + 1]_q` Reed–Solomon linear code `C` that is simultaneously cyclic,
coordinate-transitive, MDS, of dimension `q - 1 - 2 * t`, and of minimum distance `2 * t + 1`. -/
theorem exists_cyclic_mds_componentCode (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (t : ℕ) (ht : 2 * t + 1 ≤ Fintype.card F - 1) :
    ∃ C : TauCeti.LinearCode F (Fin (Fintype.card F - 1)),
      TauCeti.IsCyclicCode C ∧ IsCoordinateTransitiveCode C ∧ TauCeti.IsMDS C ∧
        Module.finrank F C = Fintype.card F - 1 - 2 * t ∧
        (C : Set (Fin (Fintype.card F - 1) → F)).hammingMinDist = 2 * t + 1 := by
  have ht_dim : 1 ≤ Fintype.card F - 1 - 2 * t := by omega
  obtain ⟨γ, hγ⟩ := exists_primitiveElement F
  refine ⟨primitiveReedSolomonCode F γ (Fintype.card F - 1 - 2 * t),
    isCyclicCode_primitiveReedSolomonCode hγ _,
    isCoordinateTransitiveCode_primitiveReedSolomonCode hγ _,
    isMDS_primitiveReedSolomonCode hγ ht_dim (Nat.sub_le _ _),
    finrank_primitiveReedSolomonCode hγ (Nat.sub_le _ _), ?_⟩
  rw [hammingMinDist_primitiveReedSolomonCode hγ ht_dim (Nat.sub_le _ _)]
  omega

/-- Concrete non-vacuity witness for the entire Appendix A pipeline on a `[3, 1, 3]_4` cyclic
Reed–Solomon component code over `GaloisField 2 2` (`q = 4`, `t = 1`). -/
theorem appendixA_cyclic_mds_nonvacuity_gf4 :
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
    ∃ C : TauCeti.LinearCode (GaloisField 2 2) (Fin (Fintype.card (GaloisField 2 2) - 1)),
      Fintype.card (GaloisField 2 2) = 4 ∧
        TauCeti.IsCyclicCode C ∧ IsCoordinateTransitiveCode C ∧ TauCeti.IsMDS C ∧
        Module.finrank (GaloisField 2 2) C = 1 ∧
        (C : Set (Fin (Fintype.card (GaloisField 2 2) - 1) → GaloisField 2 2)).hammingMinDist = 3 ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ pS ∈ Set.Icc (0 : ℝ) 1,
          gldpcDEMap 3
            (bddErrSymbolProb 4 3 1 (mdsWeightDistribution 4 1))
            (bddMiscorrSymbolProb 4 3 1 (mdsWeightDistribution 4 1))
            x pS ∈ Set.Icc (0 : ℝ) 1) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card (p := 2) (n := 2) (by norm_num)]
    norm_num
  obtain ⟨C, hcyc, hct, hmds, hdim, hdist⟩ :=
    exists_cyclic_mds_componentCode (GaloisField 2 2) 1 (by omega)
  have : NeZero (Fintype.card (GaloisField 2 2) - 1) := ⟨by omega⟩
  refine ⟨C, hcard, hcyc, hct, hmds, by omega, hdist, ?_⟩
  have hde := gldpcDEMap_mem_Icc_of_isCoordinateTransitive_mds (t := 1) (C := C)
    rfl (by omega) hct hmds hdim
  rw [hcard] at hde
  norm_num at hde
  simpa [Set.mem_Icc] using hde

end CyclicReedSolomon

end Papers.arxiv_1705_07011
