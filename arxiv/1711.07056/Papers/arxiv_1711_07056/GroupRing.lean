module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, "A New Form of Williamson's
   Product Theorem", arXiv:1711.07056v1, https://arxiv.org/abs/1711.07056v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_1711_07056.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra

/-!
# Cyclic Group Ring Bridge, Hall's Identity, and Odd-Order Product Theorem (`arXiv:1711.07056v1`)

Group ring formulation of Williamson sequences over `ℤ[C_n]`, Hall's identity (Equation `(1)`),
modulo-`2` Frobenius congruence (Equation `(2)`), and Williamson's odd-order product theorem
(Theorem 1) for Curtis Bright, *A New Form of Williamson's Product Theorem* (`arXiv:1711.07056v1`,
`williamson-product-theorem.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1711_07056.cyclGen`, `seqToGroupRing`, `rowCirculant_mul_eq_conv`,
  `seqToGroupRing_mul_conv`, `isWilliamsonSeq_iff_groupRing`: cyclic group ring bridge.
* `Papers.arxiv_1711_07056.posSupportElem`, `posCount`, `allOnesElem`,
  `hall_posSupportElem_sum_sq`: Hall's positive-support elements `P_X` and Equation `(1)`.
* `Papers.arxiv_1711_07056.cyclGenMod2`, `allOnesElemMod2`, `mod2Hom`,
  `mod2Hom_posSupportElem_sq`, `mod2Hom_posSupportElem_sum_sq`,
  `coeff_posSupportElem_sum_sq_modEq_two`: modulo-`2` Frobenius squaring and Equation `(2)`.
* `Papers.arxiv_1711_07056.williamson_product_odd_fin`, `williamson_product_odd`,
  `williamson_product_odd_real`, `williamson_product_odd_matrices`: Theorem 1 and
  `n = 5` witness checks.

## Source correspondence

* Group ring (`williamson-product-theorem.tex` lines 92–98): `cyclGen`, `seqToGroupRing`,
  `isWilliamsonSeq_groupRing_sum_sq`, `isWilliamsonSeq_iff_groupRing`.
* Equation `(1)` (lines 99–103): `posSupportElem`, `posCount`, `allOnesElem`,
  `hall_posSupportElem_sum_sq`.
* Equation `(2)` (lines 104–107): `mod2Hom`, `mod2Hom_posSupportElem_sq`,
  `mod2Hom_posSupportElem_sum_sq`, `coeff_posSupportElem_sum_sq_modEq_two`.
* Theorem 1 (lines 79–82): `williamson_product_odd_fin`, `williamson_product_odd`,
  `williamson_product_odd_real`, `williamson_product_odd_matrices`.
-/

public section

namespace Papers.arxiv_1711_07056

open Matrix

/-! ### Cyclic group ring `ℤ[C_n]` and sequence embedding -/

/-- The canonical generator `u` of `ℤ[C_n] = MonoidAlgebra ℤ (Multiplicative (ZMod n))`. -/
noncomputable def cyclGen (n : ℕ) : MonoidAlgebra ℤ (Multiplicative (ZMod n)) :=
  MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : ℤ)

/-- Definitional unfolding lemma for `cyclGen`. -/
theorem cyclGen_def (n : ℕ) :
    cyclGen n = MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : ℤ) := by rfl

@[simp, grind =] theorem coeff_cyclGen (n : ℕ) (k : ZMod n) :
    (cyclGen n).coeff (Multiplicative.ofAdd k) = if k = 1 then 1 else 0 := by
  simp [cyclGen_def, Finsupp.single_apply, eq_comm]

/-- For every `k : ℕ`, `(cyclGen n) ^ k` is the single basis element at `(k : ZMod n)`. -/
@[simp, grind =] theorem cyclGen_pow (n k : ℕ) :
    (cyclGen n) ^ k = MonoidAlgebra.single (Multiplicative.ofAdd (k : ZMod n)) 1 := by
  rw [cyclGen_def, MonoidAlgebra.single_pow, one_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]

/-- The embedding of a length-`n` integer sequence `x : Fin n → ℤ` into `ℤ[C_n]`. -/
noncomputable def seqToGroupRing {n : ℕ} (x : Fin n → ℤ) :
    MonoidAlgebra ℤ (Multiplicative (ZMod n)) :=
  ∑ i : Fin n, MonoidAlgebra.single (Multiplicative.ofAdd (i : ZMod n)) (x i)

/-- Definitional unfolding lemma for `seqToGroupRing`. -/
theorem seqToGroupRing_def {n : ℕ} (x : Fin n → ℤ) :
    seqToGroupRing x =
      ∑ i : Fin n, MonoidAlgebra.single (Multiplicative.ofAdd (i : ZMod n)) (x i) := by rfl

/-- Polynomial-style expansion `seqToGroupRing x = ∑ i : Fin n, (x i) • (cyclGen n) ^ (i : ℕ)`. -/
theorem seqToGroupRing_eq_sum_pow {n : ℕ} (x : Fin n → ℤ) :
    seqToGroupRing x = ∑ i : Fin n, (x i) • (cyclGen n) ^ (i : ℕ) := by
  rw [seqToGroupRing_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [cyclGen_pow, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private lemma fin_natCast_zmod_inj {n : ℕ} {i j : Fin n} :
    ((i : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) ↔ i = j := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt, Fin.ext_iff]

private lemma fin_add_natCast_zmod {n : ℕ} (a b : Fin n) :
    (((a + b : Fin n) : ℕ) : ZMod n) = (a : ZMod n) + (b : ZMod n) := by
  rw [Fin.val_add, ZMod.natCast_mod, Nat.cast_add]

private lemma fin_neg_natCast_zmod {n : ℕ} [NeZero n] (i : Fin n) :
    (((-i : Fin n) : ℕ) : ZMod n) = -(i : ZMod n) := by
  rw [Fin.val_neg]; split_ifs with hi
  · subst hi; simp
  · rw [Nat.cast_sub (Nat.le_of_lt i.isLt), ZMod.natCast_self, zero_sub]

@[simp, grind =] theorem coeff_seqToGroupRing {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    (seqToGroupRing x).coeff (Multiplicative.ofAdd (i : ZMod n)) = x i := by
  rw [seqToGroupRing_def, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Multiplicative.ofAdd.injective.eq_iff, fin_natCast_zmod_inj, hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Coefficient of `seqToGroupRing x` at `Multiplicative.ofAdd k` for `[NeZero n]`. -/
theorem coeff_seqToGroupRing_zmod {n : ℕ} [NeZero n] (x : Fin n → ℤ) (k : ZMod n) :
    (seqToGroupRing x).coeff (Multiplicative.ofAdd k) = x ⟨k.val, ZMod.val_lt k⟩ := by
  conv_lhs => rw [← ZMod.natCast_zmod_val k]
  exact coeff_seqToGroupRing x ⟨k.val, ZMod.val_lt k⟩

/-- The group ring embedding `seqToGroupRing` is injective. -/
theorem seqToGroupRing_injective {n : ℕ} :
    Function.Injective
      (seqToGroupRing : (Fin n → ℤ) → MonoidAlgebra ℤ (Multiplicative (ZMod n))) := fun _ _ h ↦
  funext fun i ↦ by
    simpa [coeff_seqToGroupRing] using congrArg
      (fun z : MonoidAlgebra ℤ (Multiplicative (ZMod n)) ↦
        z.coeff (Multiplicative.ofAdd (i : ZMod n))) h

@[simp] theorem seqToGroupRing_inj {n : ℕ} {x y : Fin n → ℤ} :
    seqToGroupRing x = seqToGroupRing y ↔ x = y := seqToGroupRing_injective.eq_iff

@[simp, grind =] theorem seqToGroupRing_zero {n : ℕ} : seqToGroupRing (0 : Fin n → ℤ) = 0 := by
  simp [seqToGroupRing_def]

/-- `seqToGroupRing` preserves sequence addition. -/
theorem seqToGroupRing_add {n : ℕ} (x y : Fin n → ℤ) :
    seqToGroupRing (x + y) = seqToGroupRing x + seqToGroupRing y := by
  simp [seqToGroupRing_def, MonoidAlgebra.single_add, Finset.sum_add_distrib]

/-- `seqToGroupRing` preserves sequence subtraction. -/
theorem seqToGroupRing_sub {n : ℕ} (x y : Fin n → ℤ) :
    seqToGroupRing (x - y) = seqToGroupRing x - seqToGroupRing y := by
  simp [seqToGroupRing_def, MonoidAlgebra.single_sub, Finset.sum_sub_distrib]

/-- `seqToGroupRing` preserves negation. -/
theorem seqToGroupRing_neg {n : ℕ} (x : Fin n → ℤ) :
    seqToGroupRing (-x) = -seqToGroupRing x := by simp [seqToGroupRing_def]

/-- `seqToGroupRing` preserves scalar multiplication by `ℤ`. -/
theorem seqToGroupRing_smul {n : ℕ} (c : ℤ) (x : Fin n → ℤ) :
    seqToGroupRing (c • x) = c • seqToGroupRing x := by
  simp [seqToGroupRing_def, Finset.smul_sum, MonoidAlgebra.smul_single]

@[simp, grind =] theorem seqToGroupRing_single_one {n : ℕ} [NeZero n] :
    seqToGroupRing (Pi.single 0 (1 : ℤ) : Fin n → ℤ) = 1 := by
  rw [seqToGroupRing_def, Finset.sum_eq_single 0]
  · simp [MonoidAlgebra.one_def]
  · intro i _ hi; simp [hi]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- Multiplication of row-circulant matrices corresponds to cyclic convolution of first rows. -/
theorem rowCirculant_mul_eq_conv {n : ℕ} (x y : Fin n → ℤ) :
    rowCirculant x * rowCirculant y = rowCirculant (fun k ↦ ∑ i : Fin n, x i * y (k - i)) := by
  cases n with
  | zero => ext r; exact Fin.elim0 r
  | succ m =>
    ext r c; rw [Matrix.mul_apply, rowCirculant_apply]
    refine Fintype.sum_equiv (Equiv.subRight r) _ _ fun s ↦ ?_
    simp only [rowCirculant_apply, Equiv.subRight_apply]; congr 2; abel

/-- Multiplication in `ℤ[C_n]` corresponds to cyclic convolution of sequences. -/
theorem seqToGroupRing_mul_conv {n : ℕ} (x y : Fin n → ℤ) :
    seqToGroupRing x * seqToGroupRing y =
      seqToGroupRing (fun k ↦ ∑ i : Fin n, x i * y (k - i)) := by
  cases n with
  | zero => simp [seqToGroupRing_def]
  | succ m =>
    rw [seqToGroupRing_def, seqToGroupRing_def, seqToGroupRing_def, Finset.sum_mul]
    simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, ← ofAdd_add, ← fin_add_natCast_zmod]
    calc ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          MonoidAlgebra.single (Multiplicative.ofAdd (((i + j : Fin (m + 1)) : ℕ) : ZMod (m + 1)))
            (x i * y j)
        = ∑ i : Fin (m + 1), ∑ k : Fin (m + 1),
            MonoidAlgebra.single (Multiplicative.ofAdd ((k : ℕ) : ZMod (m + 1)))
              (x i * y (k - i)) :=
          Finset.sum_congr rfl fun i _ ↦ Fintype.sum_equiv (Equiv.addLeft i) _ _ fun j ↦ by
            rw [show (Equiv.addLeft i) j = i + j from rfl, add_sub_cancel_left]
      _ = ∑ k : Fin (m + 1), MonoidAlgebra.single (Multiplicative.ofAdd ((k : ℕ) : ZMod (m + 1)))
            (∑ i : Fin (m + 1), x i * y (k - i)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ (map_sum
            (MonoidAlgebra.singleAddHom (Multiplicative.ofAdd ((k : ℕ) : ZMod (m + 1)))) _ _).symm

private lemma rowCirculant_sum_sq_eq_iff_groupRing {n : ℕ} [NeZero n] (a b c d : Fin n → ℤ) :
    (rowCirculant a) ^ 2 + (rowCirculant b) ^ 2 +
        (rowCirculant c) ^ 2 + (rowCirculant d) ^ 2 =
        (4 * (n : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ) ↔
      seqToGroupRing a ^ 2 + seqToGroupRing b ^ 2 +
        seqToGroupRing c ^ 2 + seqToGroupRing d ^ 2 = (4 * (n : ℤ)) • 1 := by
  rw [← rowCirculant_single_one, ← rowCirculant_smul,
    ← seqToGroupRing_single_one, ← seqToGroupRing_smul]
  simp only [pow_two, rowCirculant_mul_eq_conv, seqToGroupRing_mul_conv,
    ← rowCirculant_add, ← seqToGroupRing_add, rowCirculant_inj, seqToGroupRing_inj]

/-- Every Williamson sequence satisfies `X_A^2 + X_B^2 + X_C^2 + X_D^2 = 4n` in `ℤ[C_n]`. -/
theorem isWilliamsonSeq_groupRing_sum_sq {n : ℕ} {a b c d : Fin n → ℤ}
    (hW : Matrix.IsWilliamsonSeq a b c d) :
    seqToGroupRing a ^ 2 + seqToGroupRing b ^ 2 +
      seqToGroupRing c ^ 2 + seqToGroupRing d ^ 2 = (4 * (n : ℤ)) • 1 := by
  cases n with
  | zero => simp [seqToGroupRing_def]
  | succ m =>
    exact (rowCirculant_sum_sq_eq_iff_groupRing a b c d).mp
      (rowCirculant_sum_sq_of_isWilliamsonSeq hW)

/-- Exact equivalence between `Matrix.IsWilliamsonSeq a b c d` and the group-ring formulation
over `ℤ[C_n]`. -/
theorem isWilliamsonSeq_iff_groupRing {n : ℕ} [NeZero n] {a b c d : Fin n → ℤ} :
    Matrix.IsWilliamsonSeq a b c d ↔
      (∀ k : ZMod n, (seqToGroupRing a).coeff (Multiplicative.ofAdd k) = 1 ∨
        (seqToGroupRing a).coeff (Multiplicative.ofAdd k) = -1) ∧
      (∀ k : ZMod n, (seqToGroupRing b).coeff (Multiplicative.ofAdd k) = 1 ∨
        (seqToGroupRing b).coeff (Multiplicative.ofAdd k) = -1) ∧
      (∀ k : ZMod n, (seqToGroupRing c).coeff (Multiplicative.ofAdd k) = 1 ∨
        (seqToGroupRing c).coeff (Multiplicative.ofAdd k) = -1) ∧
      (∀ k : ZMod n, (seqToGroupRing d).coeff (Multiplicative.ofAdd k) = 1 ∨
        (seqToGroupRing d).coeff (Multiplicative.ofAdd k) = -1) ∧
      (∀ k : ZMod n, (seqToGroupRing a).coeff (Multiplicative.ofAdd (-k)) =
        (seqToGroupRing a).coeff (Multiplicative.ofAdd k)) ∧
      (∀ k : ZMod n, (seqToGroupRing b).coeff (Multiplicative.ofAdd (-k)) =
        (seqToGroupRing b).coeff (Multiplicative.ofAdd k)) ∧
      (∀ k : ZMod n, (seqToGroupRing c).coeff (Multiplicative.ofAdd (-k)) =
        (seqToGroupRing c).coeff (Multiplicative.ofAdd k)) ∧
      (∀ k : ZMod n, (seqToGroupRing d).coeff (Multiplicative.ofAdd (-k)) =
        (seqToGroupRing d).coeff (Multiplicative.ofAdd k)) ∧
      seqToGroupRing a ^ 2 + seqToGroupRing b ^ 2 +
        seqToGroupRing c ^ 2 + seqToGroupRing d ^ 2 = (4 * (n : ℤ)) • 1 := by
  have hpm : ∀ x : Fin n → ℤ, IsPmOneSeq x ↔ ∀ k : ZMod n,
      (seqToGroupRing x).coeff (Multiplicative.ofAdd k) = 1 ∨
        (seqToGroupRing x).coeff (Multiplicative.ofAdd k) = -1 := fun x ↦ by
    rw [isPmOneSeq_iff]
    refine ⟨fun hx k ↦ by rw [coeff_seqToGroupRing_zmod]; exact hx _, fun hx i ↦ ?_⟩
    simpa [coeff_seqToGroupRing] using hx (i : ZMod n)
  have hsym : ∀ x : Fin n → ℤ, Matrix.IsSymmSeq x ↔ ∀ k : ZMod n,
      (seqToGroupRing x).coeff (Multiplicative.ofAdd (-k)) =
        (seqToGroupRing x).coeff (Multiplicative.ofAdd k) := fun x ↦ by
    rw [Matrix.isSymmSeq_iff]
    refine ⟨fun hx k ↦ ?_, fun hx i ↦ ?_⟩
    · let i : Fin n := ⟨k.val, ZMod.val_lt k⟩
      have hi : ((i : ℕ) : ZMod n) = k := ZMod.natCast_zmod_val k
      rw [← hi, ← fin_neg_natCast_zmod i, coeff_seqToGroupRing, coeff_seqToGroupRing]; exact hx i
    · have h := hx (i : ZMod n)
      rwa [← fin_neg_natCast_zmod i, coeff_seqToGroupRing, coeff_seqToGroupRing] at h
  rw [isWilliamsonSeq_iff_rowCirculant_sum_sq, rowCirculant_sum_sq_eq_iff_groupRing,
    hpm a, hpm b, hpm c, hpm d, hsym a, hsym b, hsym c, hsym d]

/-! ### Hall's positive-support elements and Equation `(1)` -/

/-- Hall's positive-support group-ring element `P_X = ∑_{x_i = 1} u^i` in `ℤ[C_n]`. -/
noncomputable def posSupportElem {n : ℕ} (x : Fin n → ℤ) :
    MonoidAlgebra ℤ (Multiplicative (ZMod n)) :=
  ∑ i : Fin n, if x i = 1 then (cyclGen n) ^ (i : ℕ) else 0

/-- Definitional unfolding lemma for `posSupportElem`. -/
theorem posSupportElem_def {n : ℕ} (x : Fin n → ℤ) :
    posSupportElem x = ∑ i : Fin n, if x i = 1 then (cyclGen n) ^ (i : ℕ) else 0 := by rfl

/-- Filtered sum expression `∑_{x_i = 1} u^i` for `posSupportElem x`. -/
theorem posSupportElem_eq_sum_filter {n : ℕ} (x : Fin n → ℤ) :
    posSupportElem x = ∑ i : Fin n with x i = 1, (cyclGen n) ^ (i : ℕ) := by
  rw [posSupportElem_def, Finset.sum_filter]

@[simp, grind =] theorem coeff_posSupportElem {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    (posSupportElem x).coeff (Multiplicative.ofAdd (i : ZMod n)) = if x i = 1 then 1 else 0 := by
  rw [posSupportElem_def, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · split_ifs <;> simp [cyclGen_pow]
  · intro j _ hj; split_ifs
    · simp [cyclGen_pow, Multiplicative.ofAdd.injective.eq_iff, fin_natCast_zmod_inj, hj]
    · simp
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Number of `+1` entries `p_X` in a sequence `x : Fin n → ℤ`. -/
def posCount {n : ℕ} (x : Fin n → ℤ) : ℕ := (Finset.univ.filter fun i : Fin n ↦ x i = 1).card

/-- Definitional unfolding lemma for `posCount`. -/
theorem posCount_def {n : ℕ} (x : Fin n → ℤ) :
    posCount x = (Finset.univ.filter fun i : Fin n ↦ x i = 1).card := by rfl

/-- Indicator-sum formula for `(posCount x : ℤ)`. -/
theorem posCount_cast_eq_sum_ite {n : ℕ} (x : Fin n → ℤ) :
    (posCount x : ℤ) = ∑ i : Fin n, if x i = 1 then (1 : ℤ) else 0 := by
  rw [posCount_def, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]; simp

/-- The all-ones group-ring element `∑_{i=0}^{n-1} u^i` in `ℤ[C_n]`. -/
noncomputable def allOnesElem (n : ℕ) : MonoidAlgebra ℤ (Multiplicative (ZMod n)) :=
  ∑ i ∈ Finset.range n, (cyclGen n) ^ i

/-- Definitional unfolding lemma for `allOnesElem`. -/
theorem allOnesElem_def (n : ℕ) :
    allOnesElem n = ∑ i ∈ Finset.range n, (cyclGen n) ^ i := by rfl

/-- `Fin n`-indexed sum form of `allOnesElem n`. -/
theorem allOnesElem_eq_sum_fin (n : ℕ) :
    allOnesElem n = ∑ i : Fin n, (cyclGen n) ^ (i : ℕ) := by
  rw [allOnesElem_def, ← Fin.sum_univ_eq_sum_range]

/-- Realization of `allOnesElem n` as `seqToGroupRing` of the constant-`1` sequence. -/
theorem allOnesElem_eq_seqToGroupRing (n : ℕ) :
    allOnesElem n = seqToGroupRing (fun _ : Fin n ↦ (1 : ℤ)) := by
  rw [allOnesElem_eq_sum_fin, seqToGroupRing_eq_sum_pow]; simp

@[simp, grind =] theorem coeff_allOnesElem {n : ℕ} [NeZero n] (k : ZMod n) :
    (allOnesElem n).coeff (Multiplicative.ofAdd k) = 1 := by
  rw [allOnesElem_eq_seqToGroupRing, coeff_seqToGroupRing_zmod]

private lemma cyclGen_pow_mul_cyclGen_pow {n : ℕ} (a b : Fin n) :
    (cyclGen n) ^ (a : ℕ) * (cyclGen n) ^ (b : ℕ) = (cyclGen n) ^ ((a + b : Fin n) : ℕ) := by
  simp only [cyclGen_pow, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add,
    ← fin_add_natCast_zmod]

/-- Multiplication by any cyclic generator power fixes `allOnesElem n`. -/
theorem allOnesElem_mul_cyclGen_pow {n : ℕ} (i : Fin n) :
    allOnesElem n * (cyclGen n) ^ (i : ℕ) = allOnesElem n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [allOnesElem_eq_sum_fin, Finset.sum_mul]; simp_rw [cyclGen_pow_mul_cyclGen_pow]
    exact Fintype.sum_equiv (Equiv.addRight i) _ _ fun _ ↦ rfl

/-- Product of `allOnesElem n` and `posSupportElem x` equals `(posCount x : ℤ) • allOnesElem n`. -/
theorem allOnesElem_mul_posSupportElem {n : ℕ} (x : Fin n → ℤ) :
    allOnesElem n * posSupportElem x = (posCount x : ℤ) • allOnesElem n := by
  rw [posSupportElem_eq_sum_filter, Finset.mul_sum]; simp_rw [allOnesElem_mul_cyclGen_pow]
  rw [Finset.sum_const, nsmul_eq_mul, posCount_def, ← Int.cast_natCast, zsmul_eq_mul]

/-- Squaring `allOnesElem n` yields `(n : ℤ) • allOnesElem n`. -/
theorem allOnesElem_sq (n : ℕ) : allOnesElem n ^ 2 = (n : ℤ) • allOnesElem n := by
  rw [pow_two]; conv_lhs => rhs; rw [allOnesElem_eq_sum_fin]
  rw [Finset.mul_sum]; simp_rw [allOnesElem_mul_cyclGen_pow]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Int.cast_natCast, zsmul_eq_mul]

/-- Relates `X = seqToGroupRing x` to `2 • P_X - ∑ u^i` for any `±1` sequence `x`. -/
theorem seqToGroupRing_eq_two_smul_posSupportElem_sub_allOnesElem {n : ℕ} {x : Fin n → ℤ}
    (hx : IsPmOneSeq x) : seqToGroupRing x = (2 : ℤ) • posSupportElem x - allOnesElem n := by
  rw [isPmOneSeq_iff] at hx
  rw [seqToGroupRing_eq_sum_pow, posSupportElem_def, allOnesElem_eq_sum_fin, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rcases hx i with h | h <;> simp [h, two_smul]

/-- Hall's positive-support sum-of-squares identity in `ℤ[C_n]`:
`P_A^2 + P_B^2 + P_C^2 + P_D^2 = (p_A + p_B + p_C + p_D - n) ∑ u^i + n`. -/
theorem hall_posSupportElem_sum_sq {n : ℕ} {a b c d : Fin n → ℤ}
    (hW : Matrix.IsWilliamsonSeq a b c d) :
    posSupportElem a ^ 2 + posSupportElem b ^ 2 +
        posSupportElem c ^ 2 + posSupportElem d ^ 2 =
      ((posCount a : ℤ) + posCount b + posCount c + posCount d - n) • allOnesElem n +
        (n : ℤ) • 1 := by
  rcases isPmOneSeq_of_isWilliamsonSeq hW with ⟨ha, hb, hc, hd⟩
  let R := MonoidAlgebra ℤ (Multiplicative (ZMod n))
  have hsq : ∀ x : Fin n → ℤ, IsPmOneSeq x →
      seqToGroupRing x ^ 2 = (4 : R) * posSupportElem x ^ 2 -
        (4 * ((posCount x : ℤ) : R)) * allOnesElem n + ((n : ℤ) : R) * allOnesElem n :=
    fun x hx ↦ by
      calc seqToGroupRing x ^ 2
          = ((2 : R) * posSupportElem x - allOnesElem n) ^ 2 := by
            rw [seqToGroupRing_eq_two_smul_posSupportElem_sub_allOnesElem hx, zsmul_eq_mul]
            norm_cast
        _ = (4 : R) * posSupportElem x ^ 2 - (4 : R) * (allOnesElem n * posSupportElem x) +
              allOnesElem n ^ 2 := by ring
        _ = (4 : R) * posSupportElem x ^ 2 -
              (4 * ((posCount x : ℤ) : R)) * allOnesElem n + ((n : ℤ) : R) * allOnesElem n := by
            rw [allOnesElem_mul_posSupportElem, allOnesElem_sq, zsmul_eq_mul, zsmul_eq_mul,
              mul_assoc]
  have h4eq : (4 : ℤ) • (posSupportElem a ^ 2 + posSupportElem b ^ 2 +
        posSupportElem c ^ 2 + posSupportElem d ^ 2) =
      (4 : ℤ) • (((posCount a : ℤ) + posCount b + posCount c + posCount d - n) •
        allOnesElem n + (n : ℤ) • 1) := by
    have hsum' := isWilliamsonSeq_groupRing_sum_sq hW
    simp only [zsmul_eq_mul, mul_one] at hsum' ⊢
    calc (4 : R) * (posSupportElem a ^ 2 + posSupportElem b ^ 2 +
          posSupportElem c ^ 2 + posSupportElem d ^ 2)
        = (seqToGroupRing a ^ 2 + seqToGroupRing b ^ 2 +
              seqToGroupRing c ^ 2 + seqToGroupRing d ^ 2) +
            (4 * (((posCount a : ℤ) : R) + (posCount b : ℤ) + (posCount c : ℤ) +
              (posCount d : ℤ) - (n : ℤ))) * allOnesElem n := by
          rw [hsq a ha, hsq b hb, hsq c hc, hsq d hd]; ring
      _ = ((4 : ℤ) : R) *
            ((((posCount a : ℤ) + posCount b + posCount c + posCount d - n : ℤ) : R) *
              allOnesElem n + ((n : ℤ) : R)) := by
          rw [hsum']; simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_mul,
            Int.cast_ofNat]; ring
  ext g
  have hg := congrArg (fun z : R ↦ z.coeff g) h4eq
  simp only [MonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hg
  exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) hg

/-! ### Modulo-`2` reduction and Equation `(2)` -/

/-- The canonical generator `u` in `(ZMod 2)[C_n]`. -/
noncomputable def cyclGenMod2 (n : ℕ) : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n)) :=
  MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : ZMod 2)

/-- Definitional unfolding lemma for `cyclGenMod2`. -/
theorem cyclGenMod2_def (n : ℕ) :
    cyclGenMod2 n = MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : ZMod 2) := by
  rfl

@[simp, grind =] theorem cyclGenMod2_pow (n k : ℕ) :
    (cyclGenMod2 n) ^ k =
      MonoidAlgebra.single (Multiplicative.ofAdd (k : ZMod n)) (1 : ZMod 2) := by
  rw [cyclGenMod2_def, MonoidAlgebra.single_pow, one_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]

/-- The all-ones element `∑_{i=0}^{n-1} u^i` in `(ZMod 2)[C_n]`. -/
noncomputable def allOnesElemMod2 (n : ℕ) : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n)) :=
  ∑ i ∈ Finset.range n, (cyclGenMod2 n) ^ i

/-- Definitional unfolding lemma for `allOnesElemMod2`. -/
theorem allOnesElemMod2_def (n : ℕ) :
    allOnesElemMod2 n = ∑ i ∈ Finset.range n, (cyclGenMod2 n) ^ i := by rfl

/-- `Fin n`-indexed sum form of `allOnesElemMod2 n`. -/
theorem allOnesElemMod2_eq_sum_fin (n : ℕ) :
    allOnesElemMod2 n = ∑ i : Fin n, (cyclGenMod2 n) ^ (i : ℕ) := by
  rw [allOnesElemMod2_def, ← Fin.sum_univ_eq_sum_range]

/-- Reduction modulo `2` as a ring homomorphism `ℤ[C_n] →+* (ZMod 2)[C_n]`. -/
noncomputable def mod2Hom (n : ℕ) :
    MonoidAlgebra ℤ (Multiplicative (ZMod n)) →+*
      MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n)) :=
  MonoidAlgebra.mapRingHom (Multiplicative (ZMod n)) (Int.castRingHom (ZMod 2))

/-- Definitional unfolding lemma for `mod2Hom`. -/
theorem mod2Hom_def (n : ℕ) :
    mod2Hom n =
      MonoidAlgebra.mapRingHom (Multiplicative (ZMod n)) (Int.castRingHom (ZMod 2)) := by rfl

@[simp, grind =] theorem coeff_mod2Hom (n : ℕ) (X : MonoidAlgebra ℤ (Multiplicative (ZMod n)))
    (g : Multiplicative (ZMod n)) : (mod2Hom n X).coeff g = (X.coeff g : ZMod 2) := by
  rw [mod2Hom_def, MonoidAlgebra.coeff_mapRingHom]; rfl

@[simp] theorem mod2Hom_single (n : ℕ) (g : Multiplicative (ZMod n)) (r : ℤ) :
    mod2Hom n (MonoidAlgebra.single g r) = MonoidAlgebra.single g (r : ZMod 2) := by
  rw [mod2Hom_def, MonoidAlgebra.mapRingHom_single]; rfl

@[simp] theorem mod2Hom_cyclGen (n : ℕ) : mod2Hom n (cyclGen n) = cyclGenMod2 n := by
  rw [cyclGen_def, mod2Hom_single, cyclGenMod2_def]; simp

@[simp] theorem mod2Hom_allOnesElem (n : ℕ) : mod2Hom n (allOnesElem n) = allOnesElemMod2 n := by
  rw [allOnesElem_def, map_sum, allOnesElemMod2_def]; simp

@[simp, grind =] theorem coeff_allOnesElemMod2 {n : ℕ} [NeZero n] (k : ZMod n) :
    (allOnesElemMod2 n).coeff (Multiplicative.ofAdd k) = 1 := by
  rw [← mod2Hom_allOnesElem, coeff_mod2Hom, coeff_allOnesElem, Int.cast_one]

/-- Scalar multiplication compatibility for `mod2Hom`. -/
theorem mod2Hom_zsmul (n : ℕ) (c : ℤ) (X : MonoidAlgebra ℤ (Multiplicative (ZMod n))) :
    mod2Hom n (c • X) = (c : ZMod 2) • mod2Hom n X := by
  ext g; simp only [coeff_mod2Hom, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, Int.cast_mul]

/-- Equality under `mod2Hom` holds if and only if all coefficients are congruent modulo `2`. -/
theorem mod2Hom_eq_iff_coeff_modEq (n : ℕ) (X Y : MonoidAlgebra ℤ (Multiplicative (ZMod n))) :
    mod2Hom n X = mod2Hom n Y ↔
      ∀ g : Multiplicative (ZMod n), X.coeff g ≡ Y.coeff g [ZMOD 2] := by
  rw [MonoidAlgebra.ext_iff, Finsupp.ext_iff]
  refine forall_congr' fun g ↦ ?_
  rw [coeff_mod2Hom, coeff_mod2Hom, ZMod.intCast_eq_intCast_iff]; rfl

/-- In characteristic `2`, squaring `P_X` yields `∑_{x_i = 1} u^{2i}` modulo `2`. -/
theorem mod2Hom_posSupportElem_sq (n : ℕ) (x : Fin n → ℤ) :
    mod2Hom n (posSupportElem x ^ 2) =
      ∑ i : Fin n with x i = 1, (cyclGenMod2 n) ^ (2 * (i : ℕ)) := by
  have hchar : CharP (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n))) 2 :=
    charP_of_injective_ringHom
      (f := MonoidAlgebra.singleOneRingHom (R := ZMod 2) (M := Multiplicative (ZMod n)))
      (fun _ _ h ↦ MonoidAlgebra.single_right_injective h) 2
  rw [map_pow, posSupportElem_eq_sum_filter, map_sum]; simp_rw [map_pow, mod2Hom_cyclGen]
  let _ := hchar; rw [sum_pow_char]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm (i : ℕ) 2]

/-- Modulo-`2` reduction of `P_A^2 + P_B^2 + P_C^2 + P_D^2` in `(ZMod 2)[C_n]` via Frobenius
squaring in characteristic `2`. -/
theorem mod2Hom_posSupportElem_sum_sq (n : ℕ) (a b c d : Fin n → ℤ) :
    mod2Hom n (posSupportElem a ^ 2 + posSupportElem b ^ 2 +
        posSupportElem c ^ 2 + posSupportElem d ^ 2) =
      (∑ i : Fin n with a i = 1, (cyclGenMod2 n) ^ (2 * (i : ℕ))) +
      (∑ i : Fin n with b i = 1, (cyclGenMod2 n) ^ (2 * (i : ℕ))) +
      (∑ i : Fin n with c i = 1, (cyclGenMod2 n) ^ (2 * (i : ℕ))) +
      (∑ i : Fin n with d i = 1, (cyclGenMod2 n) ^ (2 * (i : ℕ))) := by
  simp only [map_add, mod2Hom_posSupportElem_sq]

/-- Explicit coefficient of `∑_{x_i = 1} u^{2i}` in `(ZMod 2)[C_n]` at `u^k`. -/
theorem coeff_sum_cyclGenMod2_pow_two (n : ℕ) (x : Fin n → ℤ) (k : ZMod n) :
    (∑ i : Fin n with x i = 1, (cyclGenMod2 n) ^ (2 * (i : ℕ))).coeff
        (Multiplicative.ofAdd k) =
      ((Finset.univ.filter fun i : Fin n ↦
        x i = 1 ∧ (2 * (i : ℕ) : ZMod n) = k).card : ZMod 2) := by
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.card_eq_sum_ones,
    Nat.cast_sum, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [cyclGenMod2_pow, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    Multiplicative.ofAdd.injective.eq_iff, Nat.cast_mul, Nat.cast_ofNat]
  by_cases h1 : x i = 1 <;> by_cases h2 : (2 * (i : ℕ) : ZMod n) = k <;> simp [h1, h2]

/-- Coefficientwise modulo-`2` Frobenius congruence for `P_A^2 + P_B^2 + P_C^2 + P_D^2` in
`Int.ModEq 2` form. -/
theorem coeff_posSupportElem_sum_sq_modEq_two (n : ℕ) (a b c d : Fin n → ℤ) (k : ZMod n) :
    (posSupportElem a ^ 2 + posSupportElem b ^ 2 +
        posSupportElem c ^ 2 + posSupportElem d ^ 2).coeff (Multiplicative.ofAdd k) ≡
      ((∑ i : Fin n with a i = 1, (cyclGen n) ^ (2 * (i : ℕ))) +
        (∑ i : Fin n with b i = 1, (cyclGen n) ^ (2 * (i : ℕ))) +
        (∑ i : Fin n with c i = 1, (cyclGen n) ^ (2 * (i : ℕ))) +
        (∑ i : Fin n with d i = 1, (cyclGen n) ^ (2 * (i : ℕ)))).coeff
        (Multiplicative.ofAdd k) [ZMOD 2] :=
  ((mod2Hom_eq_iff_coeff_modEq n _ _).mp (by simp [mod2Hom_posSupportElem_sum_sq]))
    (Multiplicative.ofAdd k)

/-! ### Sign-product vs modulo-`2` indicator parity -/

/-- Relates the product of four `±1` integers to the modulo-`2` count of `+1`s among them. -/
theorem pmOne_four_prod_eq_iff_zmod2 {x₁ x₂ x₃ x₄ : ℤ}
    (h₁ : x₁ = 1 ∨ x₁ = -1) (h₂ : x₂ = 1 ∨ x₂ = -1)
    (h₃ : x₃ = 1 ∨ x₃ = -1) (h₄ : x₄ = 1 ∨ x₄ = -1) :
    (x₁ * x₂ * x₃ * x₄ = 1 ↔
      (if x₁ = 1 then (1 : ZMod 2) else 0) + (if x₂ = 1 then 1 else 0) +
        (if x₃ = 1 then 1 else 0) + (if x₄ = 1 then 1 else 0) = 0) ∧
    (x₁ * x₂ * x₃ * x₄ = -1 ↔
      (if x₁ = 1 then (1 : ZMod 2) else 0) + (if x₂ = 1 then 1 else 0) +
        (if x₃ = 1 then 1 else 0) + (if x₄ = 1 then 1 else 0) = 1) := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
    rcases h₃ with rfl | rfl <;> rcases h₄ with rfl | rfl <;> decide

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma pmOne_four_prod_eq_neg_of_zmod2_ne {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ}
    (ha₁ : a₁ = 1 ∨ a₁ = -1) (hb₁ : b₁ = 1 ∨ b₁ = -1)
    (hc₁ : c₁ = 1 ∨ c₁ = -1) (hd₁ : d₁ = 1 ∨ d₁ = -1)
    (ha₂ : a₂ = 1 ∨ a₂ = -1) (hb₂ : b₂ = 1 ∨ b₂ = -1)
    (hc₂ : c₂ = 1 ∨ c₂ = -1) (hd₂ : d₂ = 1 ∨ d₂ = -1)
    (hne :
      (if a₁ = 1 then (1 : ZMod 2) else 0) + (if b₁ = 1 then 1 else 0) +
        (if c₁ = 1 then 1 else 0) + (if d₁ = 1 then 1 else 0) ≠
      (if a₂ = 1 then (1 : ZMod 2) else 0) + (if b₂ = 1 then 1 else 0) +
        (if c₂ = 1 then 1 else 0) + (if d₂ = 1 then 1 else 0)) :
    a₁ * b₁ * c₁ * d₁ = -(a₂ * b₂ * c₂ * d₂) := by
  have hp₁ := pmOne_four_prod_eq_iff_zmod2 ha₁ hb₁ hc₁ hd₁
  have hp₂ := pmOne_four_prod_eq_iff_zmod2 ha₂ hb₂ hc₂ hd₂
  rcases zmod2_eq_zero_or_one
      ((if a₁ = 1 then (1 : ZMod 2) else 0) + (if b₁ = 1 then 1 else 0) +
        (if c₁ = 1 then 1 else 0) + (if d₁ = 1 then 1 else 0)) with h0 | h1
  · have hne2 :
        (if a₂ = 1 then (1 : ZMod 2) else 0) + (if b₂ = 1 then 1 else 0) +
          (if c₂ = 1 then 1 else 0) + (if d₂ = 1 then 1 else 0) = 1 := by
      rcases zmod2_eq_zero_or_one
          ((if a₂ = 1 then (1 : ZMod 2) else 0) + (if b₂ = 1 then 1 else 0) +
            (if c₂ = 1 then 1 else 0) + (if d₂ = 1 then 1 else 0)) with h0' | h1'
      · exact absurd (h0.trans h0'.symm) hne
      · exact h1'
    rw [hp₁.1.mpr h0, hp₂.2.mpr hne2]; norm_num
  · have hne2 :
        (if a₂ = 1 then (1 : ZMod 2) else 0) + (if b₂ = 1 then 1 else 0) +
          (if c₂ = 1 then 1 else 0) + (if d₂ = 1 then 1 else 0) = 0 := by
      rcases zmod2_eq_zero_or_one
          ((if a₂ = 1 then (1 : ZMod 2) else 0) + (if b₂ = 1 then 1 else 0) +
            (if c₂ = 1 then 1 else 0) + (if d₂ = 1 then 1 else 0)) with h0' | h1'
      · exact h0'
      · exact absurd (h1.trans h1'.symm) hne
    rw [hp₁.2.mpr h1, hp₂.1.mpr hne2]

/-! ### Theorem 1: Odd-Order Williamson Product Theorem -/

private lemma zmod_two_mul_eq_two_mul_of_odd {n : ℕ} (hn : Odd n) (i j : Fin n) :
    (2 * (j : ℕ) : ZMod n) = (2 * (i : ℕ) : ZMod n) ↔ j = i :=
  ((ZMod.isUnit_iff_coprime 2 n).mpr hn.coprime_two_left).mul_right_inj.trans fin_natCast_zmod_inj

/-- Odd-order Williamson product identity (`Fin n` form): if `a, b, c, d` is a Williamson
sequence of odd order `n`, then `a i * b i * c i * d i = -(a 0 * b 0 * c 0 * d 0)` for every
`i ≠ 0`. -/
theorem williamson_product_odd_fin {n : ℕ} (hn : Odd n)
    {a b c d : Fin n → ℤ} (hW : Matrix.IsWilliamsonSeq a b c d) {i : Fin n}
    (hi : i ≠ ⟨0, hn.pos⟩) :
    a i * b i * c i * d i =
      -(a ⟨0, hn.pos⟩ * b ⟨0, hn.pos⟩ * c ⟨0, hn.pos⟩ * d ⟨0, hn.pos⟩) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  rcases isPmOneSeq_of_isWilliamsonSeq hW with ⟨hpa, hpb, hpc, hpd⟩
  let S := posSupportElem a ^ 2 + posSupportElem b ^ 2 +
    posSupportElem c ^ 2 + posSupportElem d ^ 2
  let m : ZMod 2 :=
    (((posCount a : ℤ) + posCount b + posCount c + posCount d - n : ℤ) : ZMod 2)
  have hEq1 : mod2Hom n S = m • allOnesElemMod2 n + 1 := by
    have h1 := congrArg (mod2Hom n) (hall_posSupportElem_sum_sq hW)
    conv_rhs at h1 =>
      rw [map_add, mod2Hom_zsmul, mod2Hom_zsmul, mod2Hom_allOnesElem, map_one,
        Int.cast_natCast, ZMod.natCast_eq_one_iff_odd.mpr hn, one_smul]
    exact h1
  have hcoeff1 : ∀ k : ZMod n,
      (mod2Hom n S).coeff (Multiplicative.ofAdd k) = m + (if k = 0 then 1 else 0) := fun k ↦ by
    simp only [hEq1, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul_apply,
      coeff_allOnesElemMod2, smul_eq_mul, mul_one, MonoidAlgebra.one_def,
      MonoidAlgebra.coeff_single, Finsupp.single_apply,
      show (1 : Multiplicative (ZMod n)) = Multiplicative.ofAdd 0 from rfl,
      Multiplicative.ofAdd.injective.eq_iff, eq_comm]
  have hsum2 : ∀ (x : Fin n → ℤ) (j : Fin n),
      (∑ t : Fin n with x t = 1, (cyclGenMod2 n) ^ (2 * (t : ℕ))).coeff
        (Multiplicative.ofAdd (2 * (j : ℕ) : ZMod n)) = if x j = 1 then (1 : ZMod 2) else 0 := by
    intro x j; rw [coeff_sum_cyclGenMod2_pow_two]
    have hfilt : (Finset.univ.filter fun t : Fin n ↦
        x t = 1 ∧ (2 * (t : ℕ) : ZMod n) = (2 * (j : ℕ) : ZMod n)) =
        if x j = 1 then {j} else ∅ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        zmod_two_mul_eq_two_mul_of_odd hn]
      split_ifs with hxj
      · exact ⟨fun ⟨_, h⟩ ↦ Finset.mem_singleton.mpr h, fun h ↦
          ⟨(Finset.mem_singleton.mp h) ▸ hxj, Finset.mem_singleton.mp h⟩⟩
      · simp only [Finset.notMem_empty, iff_false, not_and]; rintro hxt rfl; exact hxj hxt
    rw [hfilt]; split_ifs <;> simp
  have hcoeff2 : ∀ j : Fin n,
      (mod2Hom n S).coeff (Multiplicative.ofAdd (2 * (j : ℕ) : ZMod n)) =
        (if a j = 1 then (1 : ZMod 2) else 0) + (if b j = 1 then 1 else 0) +
          (if c j = 1 then 1 else 0) + (if d j = 1 then 1 else 0) := fun j ↦ by
    rw [show S = posSupportElem a ^ 2 + posSupportElem b ^ 2 +
        posSupportElem c ^ 2 + posSupportElem d ^ 2 from rfl,
      mod2Hom_posSupportElem_sum_sq, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
      MonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply]
    simp only [hsum2]
  have hki_ne : (2 * (i : ℕ) : ZMod n) ≠ 0 := fun h0 ↦
    hi ((zmod_two_mul_eq_two_mul_of_odd hn i ⟨0, hn.pos⟩).mp (by simpa using h0.symm)).symm
  have hval_i := hcoeff1 (2 * (i : ℕ) : ZMod n)
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hki_ne), add_zero, hcoeff2 i] at hval_i
  have hval_0 := hcoeff1 (2 * ((⟨0, hn.pos⟩ : Fin n) : ℕ) : ZMod n)
  rw [hcoeff2 ⟨0, hn.pos⟩, show (2 * ((⟨0, hn.pos⟩ : Fin n) : ℕ) : ZMod n) = 0 by simp,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hval_0
  have hne :
      (if a i = 1 then (1 : ZMod 2) else 0) + (if b i = 1 then 1 else 0) +
        (if c i = 1 then 1 else 0) + (if d i = 1 then 1 else 0) ≠
      (if a ⟨0, hn.pos⟩ = 1 then (1 : ZMod 2) else 0) +
        (if b ⟨0, hn.pos⟩ = 1 then 1 else 0) +
        (if c ⟨0, hn.pos⟩ = 1 then 1 else 0) +
        (if d ⟨0, hn.pos⟩ = 1 then 1 else 0) := by
    rw [hval_i, hval_0]
    exact (by decide : ∀ z : ZMod 2, z ≠ z + 1) m
  exact pmOne_four_prod_eq_neg_of_zmod2_ne
    (isPmOneSeq_iff.mp hpa i) (isPmOneSeq_iff.mp hpb i)
    (isPmOneSeq_iff.mp hpc i) (isPmOneSeq_iff.mp hpd i)
    (isPmOneSeq_iff.mp hpa ⟨0, hn.pos⟩) (isPmOneSeq_iff.mp hpb ⟨0, hn.pos⟩)
    (isPmOneSeq_iff.mp hpc ⟨0, hn.pos⟩) (isPmOneSeq_iff.mp hpd ⟨0, hn.pos⟩) hne

/-- Odd-order Williamson product identity: if `a, b, c, d` is a Williamson sequence of odd order
`n`, then `a_i b_i c_i d_i = -a_0 b_0 c_0 d_0` for all `1 ≤ i` with `2 * i < n`. -/
theorem williamson_product_odd {n : ℕ} (hn : Odd n)
    {a b c d : Fin n → ℤ} (hW : Matrix.IsWilliamsonSeq a b c d)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : 2 * i < n) :
    a ⟨i, by omega⟩ * b ⟨i, by omega⟩ * c ⟨i, by omega⟩ * d ⟨i, by omega⟩ =
      -(a ⟨0, hn.pos⟩ * b ⟨0, hn.pos⟩ * c ⟨0, hn.pos⟩ * d ⟨0, hn.pos⟩) :=
  williamson_product_odd_fin hn hW fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega

/-- Odd-order Williamson product identity using the real index bound `(i : ℝ) < (n : ℝ) / 2`. -/
theorem williamson_product_odd_real {n : ℕ} (hn : Odd n)
    {a b c d : Fin n → ℤ} (hW : Matrix.IsWilliamsonSeq a b c d)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : (i : ℝ) < (n : ℝ) / 2) :
    a ⟨i, Nat.cast_lt.mp (lt_of_lt_of_le hi2 (half_le_self (Nat.cast_nonneg n)))⟩ *
      b ⟨i, Nat.cast_lt.mp (lt_of_lt_of_le hi2 (half_le_self (Nat.cast_nonneg n)))⟩ *
      c ⟨i, Nat.cast_lt.mp (lt_of_lt_of_le hi2 (half_le_self (Nat.cast_nonneg n)))⟩ *
      d ⟨i, Nat.cast_lt.mp (lt_of_lt_of_le hi2 (half_le_self (Nat.cast_nonneg n)))⟩ =
      -(a ⟨0, hn.pos⟩ * b ⟨0, hn.pos⟩ * c ⟨0, hn.pos⟩ * d ⟨0, hn.pos⟩) :=
  have hi2_nat : 2 * i < n :=
    Nat.cast_lt.mp (show ((2 * i : ℕ) : ℝ) < (n : ℝ) by push_cast; linarith)
  williamson_product_odd hn hW hi1 hi2_nat

/-- Matrix first-row form of the odd-order Williamson product identity: for odd-order circulant
Williamson matrices `A, B, C, D`, the first-row entries satisfy
`A 0 i * B 0 i * C 0 i * D 0 i = -(A 0 0 * B 0 0 * C 0 0 * D 0 0)` for `1 ≤ i` with
`2 * i < n`. -/
theorem williamson_product_odd_matrices {n : ℕ} (hn : Odd n)
    {A B C D : Matrix (Fin n) (Fin n) ℤ} (hM : Matrix.IsWilliamsonCirculant A B C D)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : 2 * i < n) :
    A ⟨0, hn.pos⟩ ⟨i, by omega⟩ * B ⟨0, hn.pos⟩ ⟨i, by omega⟩ *
        C ⟨0, hn.pos⟩ ⟨i, by omega⟩ * D ⟨0, hn.pos⟩ ⟨i, by omega⟩ =
      -(A ⟨0, hn.pos⟩ ⟨0, hn.pos⟩ * B ⟨0, hn.pos⟩ ⟨0, hn.pos⟩ *
        C ⟨0, hn.pos⟩ ⟨0, hn.pos⟩ * D ⟨0, hn.pos⟩ ⟨0, hn.pos⟩) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  rcases exists_isWilliamsonSeq_of_isWilliamsonCirculant hM with
    ⟨a, b, c, d, rfl, rfl, rfl, rfl, hW⟩
  simpa [show (⟨0, hn.pos⟩ : Fin n) = 0 from rfl, Matrix.rowCirculant_row_zero] using
    williamson_product_odd hn hW hi1 hi2

/-! ### Explicit `n = 5` witness checks -/

/-- Odd-order Williamson product identity instantiated on the explicit `n = 5` witness. -/
theorem williamsonFive_product_odd {i : ℕ} (hi1 : 1 ≤ i) (hi2 : 2 * i < 5) :
    williamsonFiveA ⟨i, by omega⟩ * williamsonFiveB ⟨i, by omega⟩ *
      williamsonFiveC ⟨i, by omega⟩ * williamsonFiveD ⟨i, by omega⟩ =
      -(williamsonFiveA 0 * williamsonFiveB 0 * williamsonFiveC 0 * williamsonFiveD 0) :=
  williamson_product_odd (by decide : Odd 5) isWilliamsonSeq_five hi1 hi2

/-- Witness check at `i = 1` for the `n = 5` Williamson sequence. -/
theorem williamsonFive_product_odd_one :
    williamsonFiveA 1 * williamsonFiveB 1 * williamsonFiveC 1 * williamsonFiveD 1 =
      -(williamsonFiveA 0 * williamsonFiveB 0 * williamsonFiveC 0 * williamsonFiveD 0) :=
  williamsonFive_product_odd (i := 1) (by decide) (by decide)

/-- Witness check at `i = 2` (the upper index `(5 - 1) / 2 = 2` where `2 * 2 < 5`). -/
theorem williamsonFive_product_odd_two :
    williamsonFiveA 2 * williamsonFiveB 2 * williamsonFiveC 2 * williamsonFiveD 2 =
      -(williamsonFiveA 0 * williamsonFiveB 0 * williamsonFiveC 0 * williamsonFiveD 0) :=
  williamsonFive_product_odd (i := 2) (by decide) (by decide)

end Papers.arxiv_1711_07056
