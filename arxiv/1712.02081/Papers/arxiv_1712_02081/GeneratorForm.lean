module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongsheng Tang, Ting Yao, Shixin Zhu,
   Xiaoshan Kai, "A family of constacyclic codes over $\mathbb{F}_{2^{m}}+u\mathbb{F}_{2^{m}}$
   and its application to quantum codes", arXiv:1712.02081 (v2),
   https://arxiv.org/abs/1712.02081. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1712_02081.Basic
public import Papers.arxiv_1712_02081.FieldF4
public import TauCeti.InformationTheory.Coding.Equivalence
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.DualNumber
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.InformationTheory.Coding.Matrix
import TauCeti.InformationTheory.Coding.Systematic.Basic

/-!
# Local Ring Structure and Standard-Form Generator Matrices over `DualNumber F`

Formalization of Section 2 (`main.tex:167–196`) of `arXiv:1712.02081v2` over
$R = \mathbb{F}_{2^m} + u\mathbb{F}_{2^m}$ (`DualNumber F`, $u^2 = 0$) under standard Lean axioms:
local ring and residue field structure (`main.tex:170–173`), permutation equivalence to the
standard-form generator matrix `[[I_{k₁}, inl ∘ A, B], [0, u I_{k₂}, u (inl ∘ D)]]`
(`main.tex:185–192`), module structure, cardinality `2 ^ (2 * m * k₁ + m * k₂)`, freeness iff
`k₂ = 0` (`main.tex:193–195`), and formal disproofs of the two Section 2 statement discrepancies:
* `main.tex:171`: maximal ideal is `u F_{2^m}`, not `{0, u}` when `#F > 2` (e.g., `u * ω` in `F4`).
* `main.tex:193–194`: `(C, +)` has exponent `≤ 2` in char `2`, not type `(4^m)^{k₁} (2^m)^{k₂}`.

## Main declarations

* `isLocalRing_dualNumber`, `isUnit_dualNumber_iff`, `maximalIdeal_dualNumber_eq_span_eps`,
  `dualNumberQuotSpanEpsEquiv`, `dualNumberResidueFieldEquiv`.
* `exists_mem_maximalIdeal_dualNumber_ne_zero_ne_eps`, `maximalIdeal_dualNumber_ne_pair`,
  `exists_mem_maximalIdeal_dualNumber_F4_ne_zero_ne_eps`.
* `standardGenMatrix`, `standardGenCode`, `exists_isPermutationEquivalent_standardGenCode`.
* `standardGenCode_linearEquiv`, `natCard_standardGenCode`, `module_free_standardGenCode_iff`.
* `two_nsmul_standardGenCode_eq_zero`, `not_exists_addOrderOf_four_pow`,
  `not_nonempty_addEquiv_zmod_four_pow`.
-/

public section

namespace Papers.arxiv_1712_02081

open Finset Module Matrix

/-! ### 1. Local Ring Structure and Maximal Ideal of `DualNumber F` -/

section LocalRingStructure

/-- `DualNumber F` is a local ring for any field `F` (`main.tex:170`). -/
theorem isLocalRing_dualNumber (F : Type*) [Field F] : IsLocalRing (DualNumber F) :=
  inferInstance

/-- An element `c : DualNumber F` over a field `F` is a unit iff `c.fst ≠ 0`
(`main.tex:171–172`). -/
theorem isUnit_dualNumber_iff {F : Type*} [Field F] (c : DualNumber F) :
    IsUnit c ↔ c.fst ≠ 0 := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]

/-- Product `DualNumber.eps * inl b` equals `inr b`. -/
@[local grind =]
theorem eps_mul_inl {F : Type*} [CommRing F] (b : F) :
    (DualNumber.eps : DualNumber F) * TrivSqZeroExt.inl b = TrivSqZeroExt.inr b := by
  ext <;> simp

/-- Product `inl b * DualNumber.eps` equals `inr b`. -/
@[local grind =]
theorem inl_mul_eps {F : Type*} [CommRing F] (b : F) :
    TrivSqZeroExt.inl b * (DualNumber.eps : DualNumber F) = TrivSqZeroExt.inr b := by
  ext <;> simp

/-- Membership in `Ideal.span {DualNumber.eps}` is equivalent to `z.fst = 0`. -/
@[local simp, local grind =]
theorem mem_span_eps_iff {F : Type*} [CommRing F] (z : DualNumber F) :
    z ∈ (Ideal.span {DualNumber.eps} : Ideal (DualNumber F)) ↔ z.fst = 0 := by
  rw [Ideal.mem_span_singleton, DualNumber.fst_eq_zero_iff_eps_dvd]

/-- The unique maximal ideal of `DualNumber F` equals `Ideal.span {DualNumber.eps}`. -/
theorem maximalIdeal_dualNumber_eq_span_eps (F : Type*) [Field F] :
    IsLocalRing.maximalIdeal (DualNumber F) = Ideal.span {DualNumber.eps} :=
  DualNumber.maximalIdeal_eq_span_singleton_eps

/-- Membership in `IsLocalRing.maximalIdeal (DualNumber F)` is equivalent to `z.fst = 0`. -/
@[local grind =]
theorem mem_maximalIdeal_dualNumber_iff {F : Type*} [Field F] (z : DualNumber F) :
    z ∈ IsLocalRing.maximalIdeal (DualNumber F) ↔ z.fst = 0 := by
  rw [maximalIdeal_dualNumber_eq_span_eps, mem_span_eps_iff]

/-- The maximal ideal of `DualNumber F` consists precisely of the elements `TrivSqZeroExt.inr b`. -/
theorem mem_maximalIdeal_dualNumber_iff_exists_inr {F : Type*} [Field F] (z : DualNumber F) :
    z ∈ IsLocalRing.maximalIdeal (DualNumber F) ↔ ∃ b : F, z = TrivSqZeroExt.inr b := by
  rw [mem_maximalIdeal_dualNumber_iff]
  exact ⟨fun hz ↦ ⟨z.snd, by ext <;> simp [hz]⟩, by rintro ⟨b, rfl⟩; simp⟩

/-- The maximal ideal of `DualNumber F` consists precisely of `DualNumber.eps * inl b`. -/
theorem mem_maximalIdeal_dualNumber_iff_exists_eps_mul {F : Type*} [Field F] (z : DualNumber F) :
    z ∈ IsLocalRing.maximalIdeal (DualNumber F) ↔
      ∃ b : F, z = DualNumber.eps * TrivSqZeroExt.inl b := by
  simp_rw [eps_mul_inl, mem_maximalIdeal_dualNumber_iff_exists_inr]

/-- Canonical ring isomorphism `(DualNumber F ⧸ Ideal.span {DualNumber.eps}) ≃+* F`. -/
def dualNumberQuotSpanEpsEquiv (F : Type*) [CommRing F] :
    (DualNumber F ⧸ (Ideal.span {DualNumber.eps} : Ideal (DualNumber F))) ≃+* F :=
  let φ : (DualNumber F ⧸ (Ideal.span {DualNumber.eps} : Ideal (DualNumber F))) →+* F :=
    Ideal.Quotient.lift (Ideal.span {DualNumber.eps}) (TrivSqZeroExt.fstHom F F F).toRingHom
      fun x hx ↦ by simpa [mem_span_eps_iff] using hx
  { toFun := φ
    invFun := fun a ↦ Ideal.Quotient.mk _ (TrivSqZeroExt.inl a)
    left_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact (Ideal.Quotient.eq (I := Ideal.span {DualNumber.eps})).mpr
        (by rw [mem_span_eps_iff]; simp [φ])
    right_inv := fun a ↦ by simp [φ]
    map_mul' := φ.map_mul
    map_add' := φ.map_add }

/-- Evaluation of `dualNumberQuotSpanEpsEquiv` on a quotient class. -/
@[simp, grind =]
theorem dualNumberQuotSpanEpsEquiv_mk {F : Type*} [CommRing F] (x : DualNumber F) :
    dualNumberQuotSpanEpsEquiv F (Ideal.Quotient.mk _ x) = x.fst := by
  simp [dualNumberQuotSpanEpsEquiv]

/-- Evaluation of `(dualNumberQuotSpanEpsEquiv F).symm`. -/
@[simp, grind =]
theorem dualNumberQuotSpanEpsEquiv_symm_apply {F : Type*} [CommRing F] (a : F) :
    (dualNumberQuotSpanEpsEquiv F).symm a = Ideal.Quotient.mk _ (TrivSqZeroExt.inl a) := by
  simp [dualNumberQuotSpanEpsEquiv]

/-- The residue field of `DualNumber F` is canonically isomorphic to `F` (`main.tex:172–173`). -/
noncomputable def dualNumberResidueFieldEquiv (F : Type*) [Field F] :
    IsLocalRing.ResidueField (DualNumber F) ≃+* F :=
  (Ideal.quotEquivOfEq (maximalIdeal_dualNumber_eq_span_eps F)).trans
    (dualNumberQuotSpanEpsEquiv F)

/-- Evaluation of `dualNumberResidueFieldEquiv` on a residue class. -/
@[simp, grind =]
theorem dualNumberResidueFieldEquiv_residue {F : Type*} [Field F] (x : DualNumber F) :
    dualNumberResidueFieldEquiv F (IsLocalRing.residue (DualNumber F) x) = x.fst := by
  simp [dualNumberResidueFieldEquiv]; rfl

/-- Evaluation of `(dualNumberResidueFieldEquiv F).symm`. -/
@[simp, grind =]
theorem dualNumberResidueFieldEquiv_symm_apply {F : Type*} [Field F] (a : F) :
    (dualNumberResidueFieldEquiv F).symm a =
      IsLocalRing.residue (DualNumber F) (TrivSqZeroExt.inl a) :=
  (dualNumberResidueFieldEquiv F).injective (by simp)

/-- Statement-discrepancy disproof (`main.tex:171`): whenever `2 < Fintype.card F`, there exists
an element `z ∈ Ideal.span {DualNumber.eps}` distinct from both `0` and `DualNumber.eps`. -/
theorem exists_mem_maximalIdeal_dualNumber_ne_zero_ne_eps {F : Type*} [Field F] [Fintype F]
    (hF : 2 < Fintype.card F) :
    ∃ z ∈ (Ideal.span {DualNumber.eps} : Ideal (DualNumber F)), z ≠ 0 ∧ z ≠ DualNumber.eps := by
  classical
  have hlt : ({0, 1} : Finset F).card < (Finset.univ : Finset F).card := by
    have h2 : ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ]; omega
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  refine ⟨DualNumber.eps * TrivSqZeroExt.inl a, Ideal.mul_mem_right _ _ (Ideal.subset_span rfl),
    fun h0 ↦ ha.1 (by simpa using congrArg TrivSqZeroExt.snd h0),
    fun heps ↦ ha.2 (by simpa using congrArg TrivSqZeroExt.snd heps)⟩

/-- Statement-discrepancy disproof (`main.tex:171`): the maximal ideal of `DualNumber F` is not
`{0, u}` whenever `2 < Fintype.card F`. -/
theorem maximalIdeal_dualNumber_ne_pair {F : Type*} [Field F] [Fintype F]
    (hF : 2 < Fintype.card F) :
    (IsLocalRing.maximalIdeal (DualNumber F) : Set (DualNumber F)) ≠ {0, DualNumber.eps} := by
  obtain ⟨z, hz, hz0, hzeps⟩ := exists_mem_maximalIdeal_dualNumber_ne_zero_ne_eps hF
  rw [← maximalIdeal_dualNumber_eq_span_eps] at hz
  intro heq
  rcases (heq ▸ hz : z ∈ ({0, DualNumber.eps} : Set (DualNumber F))) with rfl | rfl
  exacts [hz0 rfl, hzeps rfl]

/-- Explicit `F4` counterexample (`main.tex:171`): `DualNumber.eps * inl omegaF4` lies in
`Ideal.span {DualNumber.eps}` and is distinct from `0` and `DualNumber.eps`. -/
theorem exists_mem_maximalIdeal_dualNumber_F4_ne_zero_ne_eps :
    DualNumber.eps * TrivSqZeroExt.inl omegaF4 ∈
        (Ideal.span {DualNumber.eps} : Ideal (DualNumber F4)) ∧
      DualNumber.eps * TrivSqZeroExt.inl omegaF4 ≠ 0 ∧
      DualNumber.eps * TrivSqZeroExt.inl omegaF4 ≠ DualNumber.eps := by
  refine ⟨Ideal.mul_mem_right _ _ (Ideal.subset_span rfl), ?_, ?_⟩
  · intro h0; exact omegaF4_ne_zero (by simpa using congrArg TrivSqZeroExt.snd h0)
  · intro heps
    have hsnd : omegaF4 = 1 := by simpa using congrArg TrivSqZeroExt.snd heps
    have hspec := omegaF4_spec
    rw [hsnd, one_pow, add_assoc, CharTwo.add_self_eq_zero, add_zero] at hspec
    exact one_ne_zero hspec

/-- For `m ≥ 2`, `GaloisField 2 m` has strictly more than `2` elements. -/
theorem card_galoisField_two_gt_two {m : ℕ} (hm : 2 ≤ m) :
    2 < Nat.card (GaloisField 2 m) := by
  have hcard : Nat.card (GaloisField 2 m) = 2 ^ m := by
    simpa using GaloisField.card 2 m (by omega)
  have hpow : 4 ≤ 2 ^ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by decide) hm)
  omega

end LocalRingStructure

/-! ### 2. Standard-Form Generator Matrix and Code (`main.tex:185–195`) -/

section StandardGeneratorForm

variable {F : Type*} [CommRing F] {k₁ k₂ r : ℕ}
  (A : Matrix (Fin k₁) (Fin k₂) F) (B : Matrix (Fin k₁) (Fin r) (DualNumber F))
  (D : Matrix (Fin k₂) (Fin r) F)

/-- The standard-form generator matrix over `DualNumber F`:
`[[I_{k₁}, inl ∘ A, B], [0, u I_{k₂}, u (inl ∘ D)]]` (`main.tex:187–192`). -/
@[expose] def standardGenMatrix :
    Matrix (Fin k₁ ⊕ Fin k₂) (Fin k₁ ⊕ Fin k₂ ⊕ Fin r) (DualNumber F) :=
  Matrix.fromBlocks 1 (Matrix.fromCols (A.map TrivSqZeroExt.inl) B) 0
    (Matrix.fromCols ((DualNumber.eps : DualNumber F) • 1)
      ((DualNumber.eps : DualNumber F) • (D.map TrivSqZeroExt.inl)))

/-- Definitional unfolding of `standardGenMatrix`. -/
theorem standardGenMatrix_def :
    standardGenMatrix A B D =
      Matrix.fromBlocks 1 (Matrix.fromCols (A.map TrivSqZeroExt.inl) B) 0
        (Matrix.fromCols ((DualNumber.eps : DualNumber F) • 1)
          ((DualNumber.eps : DualNumber F) • (D.map TrivSqZeroExt.inl))) :=
  rfl

@[simp, grind =]
theorem standardGenMatrix_apply_inl_inl (i j : Fin k₁) :
    standardGenMatrix A B D (Sum.inl i) (Sum.inl j) = if i = j then 1 else 0 := by
  simp [standardGenMatrix_def, Matrix.one_apply]

@[simp, grind =]
theorem standardGenMatrix_apply_inl_inr_inl (i : Fin k₁) (j : Fin k₂) :
    standardGenMatrix A B D (Sum.inl i) (Sum.inr (Sum.inl j)) = TrivSqZeroExt.inl (A i j) := by
  simp [standardGenMatrix_def]

@[simp, grind =]
theorem standardGenMatrix_apply_inl_inr_inr (i : Fin k₁) (j : Fin r) :
    standardGenMatrix A B D (Sum.inl i) (Sum.inr (Sum.inr j)) = B i j := by
  simp [standardGenMatrix_def]

@[simp, grind =]
theorem standardGenMatrix_apply_inr_inl (i : Fin k₂) (j : Fin k₁) :
    standardGenMatrix A B D (Sum.inr i) (Sum.inl j) = 0 := by
  simp [standardGenMatrix_def]

@[simp, grind =]
theorem standardGenMatrix_apply_inr_inr_inl (i j : Fin k₂) :
    standardGenMatrix A B D (Sum.inr i) (Sum.inr (Sum.inl j)) =
      if i = j then DualNumber.eps else 0 := by
  simp only [standardGenMatrix_def, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs <;> simp

@[simp, grind =]
theorem standardGenMatrix_apply_inr_inr_inr (i : Fin k₂) (j : Fin r) :
    standardGenMatrix A B D (Sum.inr i) (Sum.inr (Sum.inr j)) =
      DualNumber.eps * TrivSqZeroExt.inl (D i j) := by
  simp [standardGenMatrix_def]

@[simp, grind =]
theorem vecMul_standardGenMatrix_inl (a : Fin k₁ → DualNumber F) (b : Fin k₂ → DualNumber F)
    (j : Fin k₁) :
    (Sum.elim a b ᵥ* standardGenMatrix A B D) (Sum.inl j) = a j := by
  simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]

@[simp, grind =]
theorem vecMul_standardGenMatrix_inr_inl (a : Fin k₁ → DualNumber F) (b : Fin k₂ → DualNumber F)
    (j : Fin k₂) :
    (Sum.elim a b ᵥ* standardGenMatrix A B D) (Sum.inr (Sum.inl j)) =
      (∑ i : Fin k₁, a i * TrivSqZeroExt.inl (A i j)) + b j * DualNumber.eps := by
  simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]

@[simp, grind =]
theorem vecMul_standardGenMatrix_inr_inr (a : Fin k₁ → DualNumber F) (b : Fin k₂ → DualNumber F)
    (j : Fin r) :
    (Sum.elim a b ᵥ* standardGenMatrix A B D) (Sum.inr (Sum.inr j)) =
      (∑ i : Fin k₁, a i * B i j) +
        ∑ i : Fin k₂, b i * (DualNumber.eps * TrivSqZeroExt.inl (D i j)) := by
  simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]

/-- The linear code over `DualNumber F` spanned by the rows of `standardGenMatrix A B D`. -/
@[expose] def standardGenCode : TauCeti.LinearCode (DualNumber F) (Fin k₁ ⊕ Fin k₂ ⊕ Fin r) :=
  Submodule.span (DualNumber F) (Set.range (standardGenMatrix A B D).row)

/-- Definitional unfolding of `standardGenCode`. -/
theorem standardGenCode_def :
    standardGenCode A B D =
      Submodule.span (DualNumber F) (Set.range (standardGenMatrix A B D).row) :=
  rfl

/-- `standardGenCode A B D` equals the range of vector-matrix multiplication. -/
theorem standardGenCode_eq_range_vecMulLinear :
    standardGenCode A B D = LinearMap.range (standardGenMatrix A B D).vecMulLinear := by
  rw [standardGenCode_def, range_vecMulLinear]

/-- Every row of `standardGenMatrix A B D` belongs to `standardGenCode A B D`. -/
theorem row_mem_standardGenCode (i : Fin k₁ ⊕ Fin k₂) :
    (standardGenMatrix A B D).row i ∈ standardGenCode A B D :=
  Submodule.subset_span (Set.mem_range_self i)

/-- Membership in `standardGenCode A B D` via row-combination coordinates `(a, b)`. -/
@[simp, grind =]
theorem mem_standardGenCode_iff (x : Fin k₁ ⊕ Fin k₂ ⊕ Fin r → DualNumber F) :
    x ∈ standardGenCode A B D ↔
      ∃ (a : Fin k₁ → DualNumber F) (b : Fin k₂ → DualNumber F),
        Sum.elim a b ᵥ* standardGenMatrix A B D = x := by
  rw [standardGenCode_eq_range_vecMulLinear, LinearMap.mem_range]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v ∘ Sum.inl, v ∘ Sum.inr, by rwa [Sum.elim_comp_inl_inr]⟩,
    fun ⟨a, b, hx⟩ ↦ ⟨Sum.elim a b, hx⟩⟩

end StandardGeneratorForm

/-! ### 3. Existence of Permutation-Equivalent Standard Form (`main.tex:185–192`) -/

section ExistenceStandardForm

private lemma mul_eq_zero_of_fst_eq_zero {F : Type*} [CommRing F] {x y : DualNumber F}
    (hx : x.fst = 0) (hy : y.fst = 0) : x * y = 0 := by
  ext <;> simp [hx, hy]

private lemma matrix_one_sub_mul_one_add {F ι : Type*} [CommRing F] [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι (DualNumber F)) (hN : ∀ i j, (N i j).fst = 0) :
    (1 - N) * (1 + N) = 1 := by
  have hNN : N * N = 0 := by
    apply Matrix.ext; intro i j
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_fst_eq_zero (hN i k) (hN k j)
  simp only [mul_add, sub_mul, Matrix.one_mul, Matrix.mul_one, hNN, sub_zero, sub_add_cancel]

private def fstProjCode {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode (DualNumber F) (Fin n)) : TauCeti.LinearCode F (Fin n) where
  carrier := {y : Fin n → F | ∃ x ∈ C, ∀ i, (x i).fst = y i}
  zero_mem' := ⟨0, C.zero_mem, fun _ ↦ rfl⟩
  add_mem' := by
    rintro _ _ ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩
    exact ⟨x₁ + x₂, C.add_mem hx₁ hx₂, fun i ↦ by simp [h₁, h₂]⟩
  smul_mem' := by
    rintro a _ ⟨x, hx, h⟩
    exact ⟨TrivSqZeroExt.inl a • x, C.smul_mem _ hx, fun i ↦ by simp [h]⟩

private def complInrCode {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode (DualNumber F) (Fin n)) (s₁ : Set (Fin n))
    [DecidablePred (· ∈ s₁)] : TauCeti.LinearCode F ↥(s₁ᶜ) where
  carrier := {z : ↥(s₁ᶜ) → F |
    (fun i : Fin n ↦ if hi : i ∈ s₁ then 0 else TrivSqZeroExt.inr (z ⟨i, hi⟩)) ∈ C}
  zero_mem' := by
    change (fun i : Fin n ↦ if hi : i ∈ s₁ then (0 : DualNumber F) else TrivSqZeroExt.inr 0) ∈ C
    convert C.zero_mem using 1; funext i; split_ifs <;> simp
  add_mem' := by
    intro z₁ z₂ hz₁ hz₂
    change (fun i : Fin n ↦
      if hi : i ∈ s₁ then (0 : DualNumber F) else TrivSqZeroExt.inr ((z₁ + z₂) ⟨i, hi⟩)) ∈ C
    convert C.add_mem hz₁ hz₂ using 1
    funext i; simp only [Pi.add_apply]; split_ifs <;> ext <;> simp
  smul_mem' := by
    intro a z hz
    change (fun i : Fin n ↦
      if hi : i ∈ s₁ then (0 : DualNumber F) else TrivSqZeroExt.inr ((a • z) ⟨i, hi⟩)) ∈ C
    convert C.smul_mem (TrivSqZeroExt.inl a) hz using 1
    funext i; simp only [Pi.smul_apply]; split_ifs <;> ext <;> simp [mul_comm]

/-- Every finite-length linear code `C` over `DualNumber F` is permutation equivalent to a
standard-form code `standardGenCode A B D` with `k₁ + k₂ + r = n` (`main.tex:185–192`). -/
theorem exists_isPermutationEquivalent_standardGenCode {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode (DualNumber F) (Fin n)) :
    ∃ (k₁ k₂ r : ℕ) (_ : k₁ + k₂ + r = n)
      (A : Matrix (Fin k₁) (Fin k₂) F)
      (B : Matrix (Fin k₁) (Fin r) (DualNumber F))
      (D : Matrix (Fin k₂) (Fin r) F),
      TauCeti.IsPermutationEquivalent C (standardGenCode A B D) := by
  classical
  let C₁ : TauCeti.LinearCode F (Fin n) := fstProjCode C
  obtain ⟨s₁, _, hs₁⟩ := TauCeti.exists_isInformationSet C₁
  let G₁ : Matrix s₁ (Fin n) F := hs₁.generatorMatrix
  have hG₁_mem : ∀ r : s₁, G₁.row r ∈ C₁ := fun r ↦ by
    have h := Matrix.row_mem_generatedBy G₁ r; rwa [hs₁.generatedBy_generatorMatrix] at h
  let g₁ : s₁ → (Fin n → DualNumber F) := fun r ↦ Classical.choose (hG₁_mem r)
  have hg₁_mem : ∀ r : s₁, g₁ r ∈ C := fun r ↦ (Classical.choose_spec (hG₁_mem r)).1
  have hg₁_fst : ∀ (r : s₁) (i : Fin n), (g₁ r i).fst = G₁ r i :=
    fun r i ↦ (Classical.choose_spec (hG₁_mem r)).2 i
  let M₁ : Matrix s₁ (Fin n) (DualNumber F) := Matrix.of fun r i ↦ g₁ r i
  let P : Matrix s₁ s₁ (DualNumber F) := M₁.submatrix id (Subtype.val : s₁ → Fin n)
  let N : Matrix s₁ s₁ (DualNumber F) := Matrix.of fun r j ↦ TrivSqZeroExt.inr (P r j).snd
  have hN_fst : ∀ r j : s₁, (N r j).fst = 0 := fun r j ↦ by simp [N]
  have hP_eq : P = 1 + N := by
    ext r j
    · have hsub := congrFun (congrFun hs₁.generatorMatrix_submatrix r) j
      simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hsub
      simp only [P, M₁, Matrix.submatrix_apply, id_eq, Matrix.of_apply, Matrix.add_apply,
        Matrix.one_apply, N, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inr, add_zero, hg₁_fst]
      change hs₁.generatorMatrix r j.1 = _; rw [hsub]; split_ifs <;> simp
    · simp only [P, N, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr]; split_ifs <;> simp
  let Q : Matrix s₁ s₁ (DualNumber F) := 1 - N
  let M₁' : Matrix s₁ (Fin n) (DualNumber F) := Q * M₁
  have hM₁'_mem : ∀ r : s₁, M₁'.row r ∈ C := fun r ↦ by
    have hrow : M₁'.row r = ∑ k : s₁, Q r k • g₁ k := by
      funext i; simp [M₁', M₁, Matrix.mul_apply]
    rw [hrow]; exact Submodule.sum_mem _ fun k _ ↦ C.smul_mem (Q r k) (hg₁_mem k)
  have hM₁'_sub : M₁'.submatrix id (Subtype.val : s₁ → Fin n) = 1 := by
    have hmul : (Q * M₁).submatrix id (Subtype.val : s₁ → Fin n) = Q * P := by
      apply Matrix.ext; intro r j; simp [P, Matrix.mul_apply]
    change (Q * M₁).submatrix id (Subtype.val : s₁ → Fin n) = 1
    rw [hmul, hP_eq]; exact matrix_one_sub_mul_one_add N hN_fst
  have hM₁'_fst : ∀ (r : s₁) (i : Fin n), (M₁' r i).fst = G₁ r i := fun r i ↦ by
    have hQfst : ∀ k : s₁, (Q r k).fst = if r = k then 1 else 0 := fun k ↦ by
      simp only [Q, Matrix.sub_apply, Matrix.one_apply, N, Matrix.of_apply,
        TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inr, sub_zero]; split_ifs <;> simp
    calc (M₁' r i).fst = ∑ k : s₁, (Q r k).fst * (M₁ k i).fst := by
            simp [M₁', Matrix.mul_apply, TrivSqZeroExt.fst_sum]
      _ = ∑ k : s₁, (if r = k then (1 : F) else 0) * G₁ k i :=
            Finset.sum_congr rfl fun k _ ↦ by simp only [M₁, Matrix.of_apply, hQfst k, hg₁_fst]
      _ = G₁ r i := by simp
  let C₂ : TauCeti.LinearCode F ↥(s₁ᶜ) := complInrCode C s₁
  obtain ⟨s₂, _, hs₂⟩ := TauCeti.exists_isInformationSet C₂
  let G₂ : Matrix s₂ ↥(s₁ᶜ) F := hs₂.generatorMatrix
  let g₂ : s₂ → (Fin n → DualNumber F) := fun r₂ i ↦
    if hi : i ∈ s₁ then 0 else TrivSqZeroExt.inr (G₂ r₂ ⟨i, hi⟩)
  have hg₂_mem : ∀ r₂ : s₂, g₂ r₂ ∈ C := fun r₂ ↦ by
    have h := Matrix.row_mem_generatedBy G₂ r₂; rwa [hs₂.generatedBy_generatorMatrix] at h
  let row₁ : s₁ → (Fin n → DualNumber F) := fun r₁ ↦
    M₁'.row r₁ - ∑ r₂ : s₂, (TrivSqZeroExt.inl (M₁' r₁ r₂.1.1).snd : DualNumber F) • g₂ r₂
  have hrow₁_mem : ∀ r₁ : s₁, row₁ r₁ ∈ C := fun r₁ ↦
    C.sub_mem (hM₁'_mem r₁) (Submodule.sum_mem _ fun r₂ _ ↦ C.smul_mem _ (hg₂_mem r₂))
  have hrow₁_s₁ : ∀ r₁ j : s₁, row₁ r₁ j.1 = if r₁ = j then 1 else 0 := fun r₁ j ↦ by
    have hg0 : ∀ r₂ : s₂, g₂ r₂ j.1 = 0 := fun r₂ ↦ by simp [g₂, j.2]
    have hsub := congrFun (congrFun hM₁'_sub r₁) j
    simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hsub
    simp [row₁, hg0, hsub]
  have hrow₁_s₂ : ∀ (r₁ : s₁) (j : s₂), row₁ r₁ j.1.1 = TrivSqZeroExt.inl (G₁ r₁ j.1) := by
    intro r₁ j
    have hG₂_sub : ∀ r₂ : s₂, G₂ r₂ j.1 = if r₂ = j then 1 else 0 := fun r₂ ↦ by
      have hsub := congrFun (congrFun hs₂.generatorMatrix_submatrix r₂) j
      simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hsub
      change hs₂.generatorMatrix r₂ j.1 = _; rw [hsub]; split_ifs <;> rfl
    have hsum_g₂ : (∑ r₂ : s₂, TrivSqZeroExt.inl (M₁' r₁ r₂.1.1).snd * g₂ r₂ j.1.1) =
        TrivSqZeroExt.inr (M₁' r₁ j.1.1).snd := by
      have hnj : j.1.1 ∉ s₁ := j.1.2
      have hterm : ∀ r₂ : s₂, TrivSqZeroExt.inl (M₁' r₁ r₂.1.1).snd * g₂ r₂ j.1.1 =
          if r₂ = j then TrivSqZeroExt.inr (M₁' r₁ j.1.1).snd else 0 := fun r₂ ↦ by
        simp only [g₂, hnj, ↓reduceDIte, hG₂_sub r₂]; split_ifs with h
        · simp [h, inl_mul_eps]
        · simp
      simp [hterm]
    ext <;> simp [row₁, hsum_g₂, hM₁'_fst]
  have hspan_eq : Submodule.span (DualNumber F) (Set.range row₁ ∪ Set.range g₂) = C := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro x (⟨r₁, rfl⟩ | ⟨r₂, rfl⟩); exacts [hrow₁_mem r₁, hg₂_mem r₂]
    · intro x hx
      let x' : Fin n → DualNumber F := x - ∑ r₁ : s₁, x r₁.1 • row₁ r₁
      have hx'_mem : x' ∈ C :=
        C.sub_mem hx (Submodule.sum_mem _ fun r₁ _ ↦ C.smul_mem _ (hrow₁_mem r₁))
      have hx'_s₁ : ∀ j : s₁, x' j.1 = 0 := fun j ↦ by
        have hs : (∑ r₁ : s₁, x r₁.1 * row₁ r₁ j.1) = x j.1 := by simp [hrow₁_s₁ _ j]
        simp [x', hs]
      have hx'_fst : ∀ i : Fin n, (x' i).fst = 0 := by
        let y' : C₁ := ⟨fun i ↦ (x' i).fst, ⟨x', hx'_mem, fun _ ↦ rfl⟩⟩
        have hy' : y' = 0 := hs₁.injective (funext fun j : s₁ ↦ by
          change (x' j.1).fst = 0; simp [hx'_s₁ j])
        intro i; exact congrFun (congrArg Subtype.val hy') i
      let z : ↥(s₁ᶜ) → F := fun j ↦ (x' j.1).snd
      have hz_mem : z ∈ C₂ := by
        change (fun i : Fin n ↦
          if hi : i ∈ s₁ then (0 : DualNumber F) else TrivSqZeroExt.inr (z ⟨i, hi⟩)) ∈ C
        convert hx'_mem using 1
        funext i; split_ifs with hi
        · exact (hx'_s₁ ⟨i, hi⟩).symm
        · exact TrivSqZeroExt.ext (hx'_fst i).symm rfl
      have hz_span : z = (fun r₂ : s₂ ↦ z r₂.1) ᵥ* G₂ := by
        have heq : hs₂.equiv ⟨z, hz_mem⟩ = fun r₂ : s₂ ↦ z r₂.1 :=
          funext fun r₂ ↦ hs₂.equiv_apply ⟨z, hz_mem⟩ r₂
        have h := hs₂.vecMul_generatorMatrix (hs₂.equiv ⟨z, hz_mem⟩)
        rw [hs₂.equiv.symm_apply_apply, heq] at h; exact h.symm
      have hx'_eq : x' = ∑ r₂ : s₂, (TrivSqZeroExt.inl (z r₂.1) : DualNumber F) • g₂ r₂ := by
        ext i <;> by_cases hi : i ∈ s₁
        · simp [hx'_s₁ ⟨i, hi⟩, g₂, hi]
        · simp only [hx'_fst i, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            TrivSqZeroExt.fst_sum, g₂, hi, ↓reduceDIte, TrivSqZeroExt.fst_mul,
            TrivSqZeroExt.fst_inr, mul_zero, Finset.sum_const_zero]
        · simp [hx'_s₁ ⟨i, hi⟩, g₂, hi]
        · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, TrivSqZeroExt.snd_sum, g₂,
            hi, ↓reduceDIte, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inr,
            TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, smul_zero, add_zero]
          exact congrFun hz_span ⟨i, hi⟩
      rw [show x = (∑ r₁ : s₁, x r₁.1 • row₁ r₁) +
          ∑ r₂ : s₂, (TrivSqZeroExt.inl (z r₂.1) : DualNumber F) • g₂ r₂ by
            rw [← hx'_eq]; simp [x']]
      exact Submodule.add_mem _
        (Submodule.sum_mem _ fun r₁ _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span (Or.inl (Set.mem_range_self r₁))))
        (Submodule.sum_mem _ fun r₂ _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span (Or.inr (Set.mem_range_self r₂))))
  let k₁ := Fintype.card s₁; let k₂ := Fintype.card s₂; let r := Fintype.card ↥(s₂ᶜ)
  let e₁ := (Fintype.equivFin s₁).symm
  let e₂ := (Fintype.equivFin s₂).symm
  let e₃ := (Fintype.equivFin ↥(s₂ᶜ)).symm
  let eInv : Fin k₁ ⊕ Fin k₂ ⊕ Fin r ≃ Fin n :=
    (Equiv.sumCongr e₁ (Equiv.sumCongr e₂ e₃)).trans
      ((Equiv.sumCongr (Equiv.refl s₁) (Equiv.Set.sumCompl s₂)).trans (Equiv.Set.sumCompl s₁))
  let e := eInv.symm
  have hsum : k₁ + k₂ + r = n := by
    have hcard := Fintype.card_congr e; simp only [Fintype.card_fin, Fintype.card_sum] at hcard
    omega
  let A : Matrix (Fin k₁) (Fin k₂) F := Matrix.of fun i j ↦ G₁ (e₁ i) (e₂ j).1
  let B : Matrix (Fin k₁) (Fin r) (DualNumber F) :=
    Matrix.of fun i j ↦ row₁ (e₁ i) (e₃ j).1.1
  let D : Matrix (Fin k₂) (Fin r) F := Matrix.of fun i j ↦ G₂ (e₂ i) (e₃ j).1
  refine ⟨k₁, k₂, r, hsum, A, B, D, TauCeti.isPermutationEquivalent_iff.mpr ⟨e, ?_⟩⟩
  let φ : (Fin n → DualNumber F) →ₗ[DualNumber F] (Fin k₁ ⊕ Fin k₂ ⊕ Fin r → DualNumber F) :=
    (LinearEquiv.funCongrLeft (DualNumber F) (DualNumber F) e.symm : _)
  have hφ_row₁ : ∀ i₁ : Fin k₁,
      φ (row₁ (e₁ i₁)) = (standardGenMatrix A B D).row (Sum.inl i₁) := fun i₁ ↦ by
    funext j; rcases j with j | j | j
    · change row₁ (e₁ i₁) (e₁ j).1 = _; rw [hrow₁_s₁]; simp [e₁.injective.eq_iff]
    · change row₁ (e₁ i₁) (e₂ j).1.1 = _; rw [hrow₁_s₂]; simp [A]
    · change row₁ (e₁ i₁) (e₃ j).1.1 = _; simp [B]
  have hφ_g₂ : ∀ i₂ : Fin k₂,
      φ (g₂ (e₂ i₂)) = (standardGenMatrix A B D).row (Sum.inr i₂) := fun i₂ ↦ by
    have hG₂_sub : ∀ j : Fin k₂, G₂ (e₂ i₂) (e₂ j).1 = if i₂ = j then 1 else 0 := fun j ↦ by
      have hsub := congrFun (congrFun hs₂.generatorMatrix_submatrix (e₂ i₂)) (e₂ j)
      simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hsub
      change hs₂.generatorMatrix (e₂ i₂) (e₂ j).1 = _; rw [hsub]
      by_cases hij : i₂ = j
      · subst hij; simp
      · simp [hij, e₂.injective.ne hij]
    funext j; rcases j with j | j | j
    · change g₂ (e₂ i₂) (e₁ j).1 = _; simp [g₂, (e₁ j).2]
    · change g₂ (e₂ i₂) (e₂ j).1.1 = _
      have hnj : (e₂ j).1.1 ∉ s₁ := (e₂ j).1.2
      simp only [g₂, hnj, ↓reduceDIte, hG₂_sub j, Matrix.row_apply,
        standardGenMatrix_apply_inr_inr_inl]; split_ifs <;> simp
    · change g₂ (e₂ i₂) (e₃ j).1.1 = _
      have hnj : (e₃ j).1.1 ∉ s₁ := (e₃ j).1.2
      simp only [g₂, hnj, ↓reduceDIte, Matrix.row_apply, standardGenMatrix_apply_inr_inr_inr, D,
        Matrix.of_apply, eps_mul_inl]
  rw [← hspan_eq, Submodule.map_span, standardGenCode_def]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_union, Set.mem_range]
  constructor
  · rintro ⟨x, ⟨r₁, rfl⟩ | ⟨r₂, rfl⟩, rfl⟩
    · obtain ⟨i₁, rfl⟩ := e₁.surjective r₁; exact ⟨Sum.inl i₁, (hφ_row₁ i₁).symm⟩
    · obtain ⟨i₂, rfl⟩ := e₂.surjective r₂; exact ⟨Sum.inr i₂, (hφ_g₂ i₂).symm⟩
  · rintro ⟨i₁ | i₂, rfl⟩
    · exact ⟨row₁ (e₁ i₁), Or.inl ⟨e₁ i₁, rfl⟩, hφ_row₁ i₁⟩
    · exact ⟨g₂ (e₂ i₂), Or.inr ⟨e₂ i₂, rfl⟩, hφ_g₂ i₂⟩

end ExistenceStandardForm

/-! ### 4. Module Structure, Cardinality, Freeness, and Group Exponent (`main.tex:193–195`) -/

section ModuleStructureAndFreeness

private def quotSpanEpsMulEps {F : Type*} [CommRing F] :
    (DualNumber F ⧸ (Ideal.span {DualNumber.eps} : Ideal (DualNumber F))) →ₗ[DualNumber F]
      DualNumber F :=
  (Ideal.span {DualNumber.eps} : Ideal (DualNumber F)).liftQ
    (LinearMap.mulLeft (DualNumber F) DualNumber.eps)
    (fun x hx ↦ by rw [mem_span_eps_iff] at hx; change DualNumber.eps * x = 0; ext <;> simp [hx])

private lemma quotSpanEpsMulEps_mk {F : Type*} [CommRing F] (x : DualNumber F) :
    quotSpanEpsMulEps (Ideal.Quotient.mk _ x) = DualNumber.eps * x := rfl

private lemma quotSpanEpsMulEps_injective {F : Type*} [CommRing F] :
    Function.Injective (quotSpanEpsMulEps (F := F)) := by
  rw [injective_iff_map_eq_zero]; intro q hq
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [quotSpanEpsMulEps_mk] at hq
  have hfst : x.fst = 0 := by simpa using congrArg TrivSqZeroExt.snd hq
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr ((mem_span_eps_iff x).mpr hfst)

/-- Linear equivalence `standardGenCode A B D ≃ₗ[DualNumber F] (Fin k₁ → R) × (Fin k₂ → R ⧸ (u))`
(`main.tex:193–195`). -/
noncomputable def standardGenCode_linearEquiv {F : Type*} [CommRing F] {k₁ k₂ r : ℕ}
    (A : Matrix (Fin k₁) (Fin k₂) F) (B : Matrix (Fin k₁) (Fin r) (DualNumber F))
    (D : Matrix (Fin k₂) (Fin r) F) :
    standardGenCode A B D ≃ₗ[DualNumber F]
      (Fin k₁ → DualNumber F) ×
        (Fin k₂ → (DualNumber F ⧸ (Ideal.span {DualNumber.eps} : Ideal (DualNumber F)))) := by
  let Q := DualNumber F ⧸ (Ideal.span {DualNumber.eps} : Ideal (DualNumber F))
  let G_top : Matrix (Fin k₁) (Fin k₁ ⊕ Fin k₂ ⊕ Fin r) (DualNumber F) :=
    Matrix.of fun i j ↦ standardGenMatrix A B D (Sum.inl i) j
  let G_bot_unscaled : Matrix (Fin k₂) (Fin k₁ ⊕ Fin k₂ ⊕ Fin r) (DualNumber F) :=
    Matrix.fromCols (0 : Matrix (Fin k₂) (Fin k₁) (DualNumber F))
      (Matrix.fromCols (1 : Matrix (Fin k₂) (Fin k₂) (DualNumber F)) (D.map TrivSqZeroExt.inl))
  let encAmb : ((Fin k₁ → DualNumber F) × (Fin k₂ → Q)) →ₗ[DualNumber F]
      (Fin k₁ ⊕ Fin k₂ ⊕ Fin r → DualNumber F) :=
    (G_top.vecMulLinear.comp (LinearMap.fst _ _ _)) +
      ((G_bot_unscaled.vecMulLinear.comp
        (LinearMap.compLeft quotSpanEpsMulEps (Fin k₂))).comp (LinearMap.snd _ _ _))
  have henc_apply : ∀ (a : Fin k₁ → DualNumber F) (b : Fin k₂ → DualNumber F),
      encAmb (a, fun i ↦ Ideal.Quotient.mk _ (b i)) =
        Sum.elim a b ᵥ* standardGenMatrix A B D := fun a b ↦ by
    funext j; rcases j with j | j | j
    · simp [encAmb, G_top, G_bot_unscaled, Matrix.vecMul, dotProduct]
    · simp [encAmb, G_top, G_bot_unscaled, Matrix.vecMul, dotProduct, quotSpanEpsMulEps_mk,
        mul_comm]
    · rw [vecMul_standardGenMatrix_inr_inr]
      simp only [encAmb, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, Matrix.vecMulLinear_apply, LinearMap.compLeft_apply,
        Function.comp_apply, quotSpanEpsMulEps_mk, Pi.add_apply, Matrix.vecMul, dotProduct,
        G_top, G_bot_unscaled, Matrix.of_apply, standardGenMatrix_apply_inl_inr_inr,
        Matrix.fromCols_apply_inr, Matrix.map_apply]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      ext <;> simp [mul_comm]
  have henc_mem : ∀ p, encAmb p ∈ standardGenCode A B D := by
    rintro ⟨a, q⟩
    choose b hb using fun i ↦ Ideal.Quotient.mk_surjective (q i)
    rw [show q = fun i ↦ Ideal.Quotient.mk _ (b i) from funext fun i ↦ (hb i).symm, henc_apply]
    exact (mem_standardGenCode_iff A B D _).mpr ⟨a, b, rfl⟩
  let enc := encAmb.codRestrict (standardGenCode A B D) henc_mem
  have hinj : Function.Injective enc := by
    rw [injective_iff_map_eq_zero]; rintro ⟨a, q⟩ hp
    have hp0 : encAmb (a, q) = 0 := congrArg Subtype.val hp
    have ha0 : a = 0 := funext fun j ↦ by
      simpa [encAmb, G_top, G_bot_unscaled, Matrix.vecMul, dotProduct] using
        congrFun hp0 (Sum.inl j)
    have hq0 : q = 0 := funext fun j ↦ quotSpanEpsMulEps_injective <| by
      have hj := congrFun hp0 (Sum.inr (Sum.inl j)); rw [ha0] at hj
      simpa [encAmb, G_top, G_bot_unscaled, Matrix.vecMul, dotProduct, Matrix.one_apply] using hj
    ext <;> simp [ha0, hq0]
  have hsurj : Function.Surjective enc := by
    rintro ⟨x, hx⟩
    obtain ⟨a, b, rfl⟩ := (mem_standardGenCode_iff A B D x).mp hx
    exact ⟨(a, fun i ↦ Ideal.Quotient.mk _ (b i)), Subtype.ext (henc_apply a b)⟩
  exact (LinearEquiv.ofBijective enc ⟨hinj, hsurj⟩).symm

/-- Cardinality of `standardGenCode A B D` over any finite commutative ring `F`:
`(Fintype.card F) ^ (2 * k₁ + k₂)`. -/
theorem natCard_standardGenCode_eq {F : Type*} [CommRing F] [Fintype F] {k₁ k₂ r : ℕ}
    (A : Matrix (Fin k₁) (Fin k₂) F) (B : Matrix (Fin k₁) (Fin r) (DualNumber F))
    (D : Matrix (Fin k₂) (Fin r) F) :
    Nat.card (standardGenCode A B D) = Fintype.card F ^ (2 * k₁ + k₂) := by
  have hcard_dual : Nat.card (DualNumber F) = Fintype.card F * Fintype.card F := by
    let e : DualNumber F ≃ F × F :=
      ⟨fun z ↦ (z.fst, z.snd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card]
  have hcard_quot :
      Nat.card (DualNumber F ⧸ (Ideal.span {DualNumber.eps} : Ideal (DualNumber F))) =
        Fintype.card F := by
    rw [Nat.card_congr (dualNumberQuotSpanEpsEquiv F).toEquiv, Nat.card_eq_fintype_card]
  rw [Nat.card_congr (standardGenCode_linearEquiv A B D).toEquiv, Nat.card_prod, Nat.card_fun,
    Nat.card_fun, Nat.card_fin, Nat.card_fin, hcard_dual, hcard_quot, ← sq, ← pow_mul, ← pow_add]

/-- Cardinality formula (`main.tex:194`): when `Fintype.card F = 2 ^ m`, `standardGenCode A B D`
has `2 ^ (2 * m * k₁ + m * k₂)` codewords. -/
theorem natCard_standardGenCode {F : Type*} [CommRing F] [Fintype F] {k₁ k₂ r m : ℕ}
    (hF : Fintype.card F = 2 ^ m) (A : Matrix (Fin k₁) (Fin k₂) F)
    (B : Matrix (Fin k₁) (Fin r) (DualNumber F)) (D : Matrix (Fin k₂) (Fin r) F) :
    Nat.card (standardGenCode A B D) = 2 ^ (2 * m * k₁ + m * k₂) := by
  rw [natCard_standardGenCode_eq, hF, ← pow_mul]; congr 1; ring

/-- Transfers the cardinality formula `2 ^ (2 * m * k₁ + m * k₂)` across permutation equivalence
(`main.tex:194`). -/
theorem natCard_eq_of_isPermutationEquivalent_standardGenCode {F : Type*} [CommRing F]
    [Fintype F] {n k₁ k₂ r m : ℕ} {C : TauCeti.LinearCode (DualNumber F) (Fin n)}
    {A : Matrix (Fin k₁) (Fin k₂) F} {B : Matrix (Fin k₁) (Fin r) (DualNumber F)}
    {D : Matrix (Fin k₂) (Fin r) F}
    (hperm : TauCeti.IsPermutationEquivalent C (standardGenCode A B D))
    (hF : Fintype.card F = 2 ^ m) :
    Nat.card C = 2 ^ (2 * m * k₁ + m * k₂) := by
  rw [hperm.card_eq, natCard_standardGenCode hF]

private lemma exists_eps_smul_eq_of_free (F : Type*) {M : Type*} [CommRing F] [AddCommGroup M]
    [Module (DualNumber F) M] [Module.Free (DualNumber F) M]
    {x : M} (hx : (DualNumber.eps : DualNumber F) • x = 0) :
    ∃ y : M, (DualNumber.eps : DualNumber F) • y = x := by
  let b := Module.Free.chooseBasis (DualNumber F) M
  refine ⟨∑ i ∈ (b.repr x).support, (TrivSqZeroExt.inl (b.repr x i).snd : DualNumber F) • b i, ?_⟩
  rw [Finset.smul_sum]
  calc ∑ i ∈ (b.repr x).support, (DualNumber.eps : DualNumber F) •
        ((TrivSqZeroExt.inl (b.repr x i).snd : DualNumber F) • b i)
      = ∑ i ∈ (b.repr x).support, b.repr x i • b i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : DualNumber.eps * b.repr x i = 0 := by
            have := DFunLike.congr_fun (b.repr.map_smul (DualNumber.eps : DualNumber F) x) i
            simpa [hx] using this.symm
          have hfst : (b.repr x i).fst = 0 := by simpa using congrArg TrivSqZeroExt.snd hi
          rw [smul_smul, eps_mul_inl]
          congr 1; ext <;> simp [hfst]
    _ = x := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr x

/-- Freeness criterion (`main.tex:194–195`): `standardGenCode A B D` is a free `(DualNumber F)`-
module if and only if `k₂ = 0`. -/
theorem module_free_standardGenCode_iff {F : Type*} [Field F] {k₁ k₂ r : ℕ}
    (A : Matrix (Fin k₁) (Fin k₂) F) (B : Matrix (Fin k₁) (Fin r) (DualNumber F))
    (D : Matrix (Fin k₂) (Fin r) F) :
    Module.Free (DualNumber F) (standardGenCode A B D) ↔ k₂ = 0 := by
  let Q := DualNumber F ⧸ (Ideal.span {DualNumber.eps} : Ideal (DualNumber F))
  constructor
  · intro hfree
    by_contra hk₂
    have : Module.Free (DualNumber F) ((Fin k₁ → DualNumber F) × (Fin k₂ → Q)) :=
      Module.Free.of_equiv (standardGenCode_linearEquiv A B D)
    let i₀ : Fin k₂ := ⟨0, Nat.pos_of_ne_zero hk₂⟩
    let z : (Fin k₁ → DualNumber F) × (Fin k₂ → Q) := (0, Pi.single i₀ 1)
    have heps_quot : ∀ q : Q, (DualNumber.eps : DualNumber F) • q = 0 := fun q ↦ by
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk (Ideal.span {DualNumber.eps})
        ((DualNumber.eps : DualNumber F) * u) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_eps_iff]; simp
    have hz_eps : (DualNumber.eps : DualNumber F) • z = 0 :=
      Prod.ext (funext fun _ ↦ by simp [z]) (funext fun j ↦ by simp [z, heps_quot])
    obtain ⟨w, hw⟩ := exists_eps_smul_eq_of_free F hz_eps
    have h1 : (1 : Q) = 0 := by
      simpa [z, heps_quot] using (congrFun (congrArg Prod.snd hw) i₀).symm
    have hmem : (1 : DualNumber F) ∈ (Ideal.span {DualNumber.eps} : Ideal (DualNumber F)) :=
      (Ideal.Quotient.eq_zero_iff_mem).mp h1
    rw [mem_span_eps_iff, TrivSqZeroExt.fst_one] at hmem
    exact one_ne_zero hmem
  · rintro rfl
    let prodFst : ((Fin k₁ → DualNumber F) × (Fin 0 → Q)) ≃ₗ[DualNumber F]
        (Fin k₁ → DualNumber F) :=
      { toFun := Prod.fst, invFun := (·, Fin.elim0),
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun x ↦ Fin.elim0 x),
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have : Module.Free (DualNumber F) (Fin k₁ → DualNumber F) :=
      Module.Free.of_basis (Pi.basisFun (DualNumber F) (Fin k₁))
    exact Module.Free.of_equiv ((standardGenCode_linearEquiv A B D).trans prodFst).symm

/-- Freeness criterion transferred across permutation equivalence (`main.tex:194–195`). -/
theorem module_free_iff_of_isPermutationEquivalent_standardGenCode {F : Type*} [Field F]
    {n k₁ k₂ r : ℕ} {C : TauCeti.LinearCode (DualNumber F) (Fin n)}
    {A : Matrix (Fin k₁) (Fin k₂) F} {B : Matrix (Fin k₁) (Fin r) (DualNumber F)}
    {D : Matrix (Fin k₂) (Fin r) F}
    (hperm : TauCeti.IsPermutationEquivalent C (standardGenCode A B D)) :
    Module.Free (DualNumber F) C ↔ k₂ = 0 := by
  obtain ⟨e, he⟩ := TauCeti.isPermutationEquivalent_iff.mp hperm
  rw [Module.Free.iff_of_equiv (TauCeti.permutationCodeEquiv e he),
    module_free_standardGenCode_iff]

/-- Every codeword of `standardGenCode A B D` has `2 • x = 0` in characteristic `2`. -/
theorem two_nsmul_standardGenCode_eq_zero {F : Type*} [CommRing F] [CharP F 2] {k₁ k₂ r : ℕ}
    (A : Matrix (Fin k₁) (Fin k₂) F) (B : Matrix (Fin k₁) (Fin r) (DualNumber F))
    (D : Matrix (Fin k₂) (Fin r) F) (x : standardGenCode A B D) :
    (2 : ℕ) • x = 0 := by
  apply Subtype.ext; ext i <;> simp [two_nsmul, CharTwo.add_self_eq_zero]

/-- In characteristic `2`, the additive order of every element of `standardGenCode A B D`
divides `2`. -/
theorem addOrderOf_dvd_two_standardGenCode {F : Type*} [CommRing F] [CharP F 2] {k₁ k₂ r : ℕ}
    (A : Matrix (Fin k₁) (Fin k₂) F) (B : Matrix (Fin k₁) (Fin r) (DualNumber F))
    (D : Matrix (Fin k₂) (Fin r) F) (x : standardGenCode A B D) :
    addOrderOf x ∣ 2 :=
  addOrderOf_dvd_of_nsmul_eq_zero (two_nsmul_standardGenCode_eq_zero A B D x)

/-- Statement-discrepancy disproof (`main.tex:193–194`): in characteristic `2`, for `m ≥ 1`,
`standardGenCode A B D` contains no element of additive order `4 ^ m`. -/
theorem not_exists_addOrderOf_four_pow {F : Type*} [CommRing F] [CharP F 2] {k₁ k₂ r m : ℕ}
    (hm : 1 ≤ m) (A : Matrix (Fin k₁) (Fin k₂) F) (B : Matrix (Fin k₁) (Fin r) (DualNumber F))
    (D : Matrix (Fin k₂) (Fin r) F) :
    ¬ ∃ x : standardGenCode A B D, addOrderOf x = 4 ^ m := by
  rintro ⟨x, hx⟩
  have hle : addOrderOf x ≤ 2 :=
    Nat.le_of_dvd (by decide) (addOrderOf_dvd_two_standardGenCode A B D x)
  have h4 : 4 ≤ 4 ^ m := (pow_one 4).symm.trans_le (Nat.pow_le_pow_right (by decide) hm)
  omega

/-- Statement-discrepancy disproof (`main.tex:193–194`): for `k₁ ≥ 1` and `m ≥ 1` in
characteristic `2`, `standardGenCode A B D` is not additively isomorphic to
`(ZMod (4 ^ m))^{k₁} × (ZMod (2 ^ m))^{k₂}`. -/
theorem not_nonempty_addEquiv_zmod_four_pow {F : Type*} [CommRing F] [CharP F 2]
    {k₁ k₂ r m : ℕ} (hk₁ : 1 ≤ k₁) (hm : 1 ≤ m) (A : Matrix (Fin k₁) (Fin k₂) F)
    (B : Matrix (Fin k₁) (Fin r) (DualNumber F)) (D : Matrix (Fin k₂) (Fin r) F) :
    ¬ Nonempty (standardGenCode A B D ≃+
      ((Fin k₁ → ZMod (4 ^ m)) × (Fin k₂ → ZMod (2 ^ m)))) := by
  rintro ⟨e⟩
  let i₀ : Fin k₁ := ⟨0, hk₁⟩
  let y : (Fin k₁ → ZMod (4 ^ m)) × (Fin k₂ → ZMod (2 ^ m)) := (Pi.single i₀ 1, 0)
  have h2y : (2 : ℕ) • y = 0 := by
    simpa [map_nsmul] using congrArg e (two_nsmul_standardGenCode_eq_zero A B D (e.symm y))
  have h2_zmod : (2 : ℕ) • (1 : ZMod (4 ^ m)) = 0 := by
    simpa [y] using congrFun (congrArg Prod.fst h2y) i₀
  have hdvd : 4 ^ m ∣ 2 := by
    simpa [ZMod.addOrderOf_one] using addOrderOf_dvd_of_nsmul_eq_zero h2_zmod
  have hle : 4 ^ m ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have h4 : 4 ≤ 4 ^ m := (pow_one 4).symm.trans_le (Nat.pow_le_pow_right (by decide) hm)
  omega

end ModuleStructureAndFreeness

end Papers.arxiv_1712_02081
