/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Kowalenko, "Generalized Cosecant
   Numbers and the Hurwitz Zeta Function", arXiv:1702.04090 (submitted 2017-02-14, updated
   2018-08-09), https://arxiv.org/abs/1702.04090. Original paper copyright (c) 2017 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Substitution

import PaperLib.Combinatorics.Enumerative.BellPolynomial
import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Generalized Cosecant Numbers, Partition Multiplicities, and Formal Generating Series

Foundational definitions, partition-multiplicity bijections, Gamma-Pochhammer identities, formal
generating series compositions, second-order shift recurrence in $\rho$, classical cosecant
evaluations, generalized secant numbers, and bivariate recursive central partition (BRCP) sums for
Victor Kowalenko, *Generalized Cosecant Numbers and the Hurwitz Zeta Function* (`arXiv:1702.04090`,
submitted 2017-02-14, updated 2018-08-09), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1702_04090.partitionMultFinset`, `Papers.arxiv_1702_04090.partitionLength`,
  `Papers.arxiv_1702_04090.partitionMultEquiv`: partition multiplicity tuples with upper bounds
  $\lfloor k / i \rfloor$ and canonical bijection with `Nat.Partition k`.
- `Papers.arxiv_1702_04090.complex_gamma_add_nat_div_gamma`,
  `Papers.arxiv_1702_04090.real_gamma_add_nat_div_gamma`,
  `Papers.arxiv_1702_04090.descPochhammer_eval_neg_eq_ascPochhammer`: Gamma-ratio representation
  of rising Pochhammer symbols $(\rho)_n$ and falling/rising sign duality.
- `Papers.arxiv_1702_04090.sincEvenSeries`, `Papers.arxiv_1702_04090.cosEvenSeries`,
  `Papers.arxiv_1702_04090.negLogSincEvenSeries`: formal even trigonometric and log-sinc series.
- `Papers.arxiv_1702_04090.genCosecantPoly`, `Papers.arxiv_1702_04090.genCosecant`,
  `Papers.arxiv_1702_04090.genCosecantSeries`,
  `Papers.arxiv_1702_04090.genCosecantSeries_eq_subst_binomial`,
  `Papers.arxiv_1702_04090.genCosecantSeries_eq_subst_exp`,
  `Papers.arxiv_1702_04090.genCosecantSeries_add`,
  `Papers.arxiv_1702_04090.genCosecant_add_two_recurrence`: generalized cosecant polynomials and
  numbers $c_{\rho, k}$, generating series compositions, and second-order $\rho$-shift recurrence.
- `Papers.arxiv_1702_04090.cosecantNumber`, `Papers.arxiv_1702_04090.sum_partitionMult_neg_one`,
  `Papers.arxiv_1702_04090.partitionMultFinset_six`,
  `Papers.arxiv_1702_04090.card_partitionMultFinset_six`,
  `Papers.arxiv_1702_04090.multinomial_partition_six_example`,
  `Papers.arxiv_1702_04090.genSecantPoly`, `Papers.arxiv_1702_04090.genSecant`,
  `Papers.arxiv_1702_04090.genSecantSeries`, `Papers.arxiv_1702_04090.brcpPartitionSum`,
  `Papers.arxiv_1702_04090.brcpPartitionSum_six`: classical cosecant numbers $c_0, \dots, c_4$,
  Table 1 partitions of $6$, the $\rho = -1$ partition identity, generalized secant numbers
  $d_{\rho, k}$, and `DS[6]`.

## Source correspondence

Compiled manuscript `main.tex` (Sections 1–2):

- Section 1, Eq. (2) and line 99 values: `partitionMultFinset`, `partitionMultFinset_def`,
  `mem_partitionMultFinset_iff`, `mem_partitionMultFinset_iff_sum`, `partitionLength`,
  `partitionLength_def`, `partitionLength_le_of_mem`, `partitionLength_pos_of_mem`,
  `partitionMultEquiv`, `partitionMultEquiv_apply_coe`, `partitionLength_partitionMultEquiv`,
  `cosecantNumber`, `cosecantNumber_def`, `genCosecant_one`, `cosecantNumber_eq_sum_partitionMult`,
  `cosecantNumber_eq_sum_partition`, `cosecantNumber_zero`, `cosecantNumber_one`,
  `cosecantNumber_two`, `cosecantNumber_three`, `cosecantNumber_three_eq`, `cosecantNumber_four`,
  `cosecantNumber_four_ne_paper_example`.
- Section 1, Eqs. (5)–(6): `descPochhammer_eval_neg_eq_ascPochhammer`,
  `complex_gamma_add_nat_div_gamma`, `real_gamma_add_nat_div_gamma`, `sincEvenSeries`,
  `sincEvenSeries_def`, `coeff_sincEvenSeries`, `constantCoeff_sincEvenSeries`,
  `map_sincEvenSeries`, `cosEvenSeries`, `cosEvenSeries_def`, `coeff_cosEvenSeries`,
  `constantCoeff_cosEvenSeries`, `map_cosEvenSeries`, `negLogSincEvenSeries`,
  `negLogSincEvenSeries_def`, `constantCoeff_negLogSincEvenSeries`, `map_negLogSincEvenSeries`,
  `hasSubst_negLogSincEvenSeries`, `genCosecantPoly`, `genCosecantPoly_def`, `genCosecant`,
  `genCosecant_def`, `genCosecantSeries`, `genCosecantSeries_def`, `coeff_genCosecantSeries`,
  `genCosecant_zero_right`, `genCosecant_zero_left_succ`, `constantCoeff_genCosecantSeries`,
  `map_genCosecant`, `map_genCosecantSeries`, `genCosecant_rat`, `genCosecant_X`,
  `genCosecant_eq_sum_partitionMult`, `genCosecant_eq_sum_partition`,
  `genCosecant_complex_eq_sum_gamma`, `genCosecant_real_eq_sum_gamma`,
  `genCosecantSeries_eq_subst_binomial`, `genCosecantSeries_eq_subst_exp`, `genCosecantSeries_zero`,
  `genCosecantSeries_add`, `genCosecantSeries_neg_one`, `sincEvenSeries_mul_genCosecantSeries_one`,
  `sincEvenSeries_pow_mul_genCosecantSeries_nat`, `genCosecant_add_two_recurrence`.
- Section 2, Table 1 (lines 152–179), Eq. (8), Eq. (11), and BRCP `DS[6]`:
  `partitionMultFinset_six`, `card_partitionMultFinset_six`, `multinomial_partition_six_example`,
  `genCosecant_neg_one`, `sum_partitionMult_neg_one`, `genSecantPoly`, `genSecantPoly_def`,
  `genSecant`, `genSecant_def`, `genSecantSeries`, `genSecantSeries_def`, `coeff_genSecantSeries`,
  `genSecant_zero_right`, `constantCoeff_genSecantSeries`, `map_genSecant`, `map_genSecantSeries`,
  `genSecant_eq_sum_partitionMult`, `genSecant_eq_sum_partition`,
  `genSecantSeries_eq_subst_binomial`, `cosEvenSeries_pow_mul_genSecantSeries_nat`,
  `brcpPartitionSum`, `brcpPartitionSum_def`, `brcpPartitionSum_six`,
  `brcpPartitionSum_eq_genCosecant`, `brcpPartitionSum_eq_genSecant`.

## Formalization notes

- In Section 1 (line 99 of `main.tex`), `$c_0 = 1$, $c_1 = 1/6$, $c_2 = 7/360$,
  $c_4 = 31/3\cdot 7!$` skips `$c_3$`: $31 / (3 \cdot 7!) = 31 / 15120$ is $c_3$
  (`cosecantNumber_three`), whereas $c_4 = 127 / 604800$ (`cosecantNumber_four`,
  `cosecantNumber_four_ne_paper_example`).
- In Section 2, Eq. (8) (lines 194–200 of `main.tex`), the text sets $\rho = -1$ while leaving
  $(\rho)_{N_k}$ unspecialized in the displayed sum; `sum_partitionMult_neg_one` proves the
  identity with $(-1)_{N_k}$.
-/

@[expose] public section

namespace Papers.arxiv_1702_04090

open scoped PowerSeries
open PowerSeries (HasSubst coeff constantCoeff derivative)

/-! ### 1. Partition Multiplicity Tuples and Equivalence with `Nat.Partition` -/

/-- Multiplicity vectors `m : Fin k → ℕ` of integer partitions summing to `k`, with each `m i`
bounded above by `k / (i.1 + 1)` and `∑ i : Fin k, (i.1 + 1) * m i = k`. -/
def partitionMultFinset (k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun i : Fin k ↦ Finset.range (k / (i.1 + 1) + 1)).filter
    fun m ↦ ∑ i : Fin k, (i.1 + 1) * m i = k

/-- Definitional unfolding of `partitionMultFinset`. -/
theorem partitionMultFinset_def (k : ℕ) :
    partitionMultFinset k =
      (Fintype.piFinset fun i : Fin k ↦ Finset.range (k / (i.1 + 1) + 1)).filter
        fun m ↦ ∑ i : Fin k, (i.1 + 1) * m i = k := rfl

/-- Membership in `partitionMultFinset k` is equivalent to the floor upper bounds
`m i ≤ k / (i.1 + 1)` together with `∑ i : Fin k, (i.1 + 1) * m i = k`. -/
@[simp]
theorem mem_partitionMultFinset_iff {k : ℕ} {m : Fin k → ℕ} :
    m ∈ partitionMultFinset k ↔
      (∀ i : Fin k, m i ≤ k / (i.1 + 1)) ∧ ∑ i : Fin k, (i.1 + 1) * m i = k := by
  simp [partitionMultFinset]

/-- The upper bounds `m i ≤ k / (i.1 + 1)` follow from `∑ i : Fin k, (i.1 + 1) * m i = k`. -/
theorem mem_partitionMultFinset_iff_sum {k : ℕ} {m : Fin k → ℕ} :
    m ∈ partitionMultFinset k ↔ ∑ i : Fin k, (i.1 + 1) * m i = k := by
  rw [mem_partitionMultFinset_iff]
  refine ⟨And.right, fun hsum ↦ ⟨fun i ↦ ?_, hsum⟩⟩
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos i.1), mul_comm]
  exact (Finset.single_le_sum (f := fun j : Fin k ↦ (j.1 + 1) * m j)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum

private lemma partitionMultFinset_zero : partitionMultFinset 0 = {Fin.elim0} := by
  ext m; simp [Subsingleton.elim m Fin.elim0]

/-- Total number of parts (length) $N_k = \sum_{i=1}^{k} \lambda_i$ of `m : Fin k → ℕ`. -/
def partitionLength {k : ℕ} (m : Fin k → ℕ) : ℕ := ∑ i : Fin k, m i

/-- Definitional unfolding of `partitionLength`. -/
theorem partitionLength_def {k : ℕ} (m : Fin k → ℕ) : partitionLength m = ∑ i : Fin k, m i := rfl

/-- Every multiplicity vector in `partitionMultFinset k` has total length at most `k`. -/
theorem partitionLength_le_of_mem {k : ℕ} {m : Fin k → ℕ} (hm : m ∈ partitionMultFinset k) :
    partitionLength m ≤ k := by
  rw [mem_partitionMultFinset_iff_sum] at hm
  calc
    partitionLength m = ∑ i : Fin k, 1 * m i := by simp [partitionLength]
    _ ≤ ∑ i : Fin k, (i.1 + 1) * m i :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right (m i) (Nat.succ_pos i.1)
    _ = k := hm

/-- For `0 < k`, every multiplicity vector in `partitionMultFinset k` has positive length. -/
theorem partitionLength_pos_of_mem {k : ℕ} (hk : 0 < k) {m : Fin k → ℕ}
    (hm : m ∈ partitionMultFinset k) : 0 < partitionLength m := by
  rw [mem_partitionMultFinset_iff_sum] at hm
  by_contra h0
  have hm0 : ∀ i : Fin k, m i = 0 := fun i ↦ by
    have hle := Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [← partitionLength_def] at hle; omega
  have hsum0 : ∑ i : Fin k, (i.1 + 1) * m i = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hm0 i]
  omega

private def iccOneEquivFin (k : ℕ) : Finset.Icc 1 k ≃ Fin k where
  toFun x := ⟨x.1 - 1, by have hx := Finset.mem_Icc.mp x.2; omega⟩
  invFun i := ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos i.1, i.2⟩⟩
  left_inv x := by ext; have hx := Finset.mem_Icc.mp x.2; dsimp; omega
  right_inv _ := rfl

private lemma sum_Icc_one_eq_sum_fin {α : Type*} [AddCommMonoid α] (k : ℕ) (f : ℕ → α) :
    ∑ x ∈ Finset.Icc 1 k, f x = ∑ i : Fin k, f (i.1 + 1) := by
  rw [← Finset.sum_coe_sort (Finset.Icc 1 k) f]
  exact Fintype.sum_equiv (iccOneEquivFin k) _ _ fun x ↦ by
    have hx := Finset.mem_Icc.mp x.2; dsimp [iccOneEquivFin]; rw [Nat.sub_add_cancel hx.1]

private lemma multisetOfMult_count {k : ℕ} (m : Fin k → ℕ) (x : ℕ) :
    Multiset.count x (∑ i : Fin k, Multiset.replicate (m i) (i.1 + 1)) =
      if h : 1 ≤ x ∧ x ≤ k then m ⟨x - 1, by omega⟩ else 0 := by
  rw [Multiset.count_sum']
  split_ifs with hx
  · rw [Finset.sum_eq_single ⟨x - 1, by omega⟩]
    · rw [Multiset.count_replicate, ite_eq_left (by dsimp; omega)]
    · intro i _ hne
      rw [Multiset.count_replicate, ite_eq_right]
      intro heq; apply hne; ext; dsimp; omega
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Multiset.count_replicate, ite_eq_right]
    have hi : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ k := ⟨Nat.succ_pos i.1, i.2⟩; omega

/-- Canonical bijection between `Nat.Partition k` and `{m : Fin k → ℕ // m ∈ partitionMultFinset k}`
mapping `p` to `fun i ↦ p.parts.count (i.1 + 1)`. -/
def partitionMultEquiv (k : ℕ) :
    Nat.Partition k ≃ {m : Fin k → ℕ // m ∈ partitionMultFinset k} where
  toFun p := ⟨fun i ↦ p.parts.count (i.1 + 1), by
    rw [mem_partitionMultFinset_iff_sum]
    have hsub : p.parts.toFinset ⊆ Finset.Icc 1 k := fun x hx ↦ by
      rw [Multiset.mem_toFinset] at hx
      exact Finset.mem_Icc.mpr ⟨p.parts_pos hx, p.le_of_mem_parts hx⟩
    rw [← sum_Icc_one_eq_sum_fin k (fun x ↦ x * p.parts.count x)]
    calc
      ∑ x ∈ Finset.Icc 1 k, x * p.parts.count x
          = ∑ x ∈ p.parts.toFinset, p.parts.count x • x := by
              rw [← Finset.sum_subset hsub]
              · exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_eq_mul, mul_comm]
              · intro x _ hx; rw [Multiset.mem_toFinset] at hx
                simp [Multiset.count_eq_zero.mpr hx]
      _ = p.parts.sum := (Finset.sum_multiset_count p.parts).symm
      _ = k := p.parts_sum⟩
  invFun m :=
    { parts := ∑ i : Fin k, Multiset.replicate (m.1 i) (i.1 + 1)
      parts_pos := fun {x} hx ↦ by
        rcases Nat.eq_zero_or_pos x with rfl | hpos
        · have hc := Multiset.count_pos.mpr hx; rw [multisetOfMult_count] at hc; simp at hc
        · exact hpos
      parts_sum := by
        rw [Multiset.sum_sum]; simp only [Multiset.sum_replicate, smul_eq_mul]
        calc
          ∑ i : Fin k, m.1 i * (i.1 + 1) = ∑ i : Fin k, (i.1 + 1) * m.1 i :=
              Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          _ = k := mem_partitionMultFinset_iff_sum.mp m.2 }
  left_inv p := by
    ext x; dsimp only; rw [multisetOfMult_count]
    split_ifs with hx
    · congr 1; dsimp; omega
    · symm; rw [Multiset.count_eq_zero]
      exact fun hmem ↦ hx ⟨p.parts_pos hmem, p.le_of_mem_parts hmem⟩
  right_inv m := by
    ext i; dsimp only; rw [multisetOfMult_count, dite_eq_left ⟨Nat.succ_pos i.1, i.2⟩]; simp

/-- Evaluating `partitionMultEquiv k p` at `i` gives the multiplicity of `i.1 + 1` in `p.parts`. -/
@[simp]
theorem partitionMultEquiv_apply_coe (k : ℕ) (p : Nat.Partition k) (i : Fin k) :
    (partitionMultEquiv k p).1 i = p.parts.count (i.1 + 1) := rfl

/-- The length `partitionLength` of `partitionMultEquiv k p` equals `p.parts.card`. -/
@[simp]
theorem partitionLength_partitionMultEquiv (k : ℕ) (p : Nat.Partition k) :
    partitionLength (partitionMultEquiv k p).1 = p.parts.card := by
  have hp := congrArg Nat.Partition.parts ((partitionMultEquiv k).symm_apply_apply p)
  dsimp [partitionMultEquiv] at hp; conv_rhs => rw [← hp]
  rw [Multiset.card_sum]; simp [partitionLength]

/-! ### 2. Gamma–Pochhammer Bridge and Falling/Rising Duality -/

/-- Sign duality $(-\rho)^{\underline{n}} = (-1)^n (\rho)_n$ between falling and rising Pochhammer
evaluations. -/
theorem descPochhammer_eval_neg_eq_ascPochhammer {R : Type*} [Ring R] (ρ : R) (n : ℕ) :
    (descPochhammer R n).eval (-ρ) = (-1 : R) ^ n * (ascPochhammer R n).eval ρ := by
  have h := ascPochhammer_eval_neg_eq_descPochhammer R (-ρ) n
  rw [neg_neg] at h
  have hinv : ∀ m : ℕ, (-1 : R) ^ m * (-1 : R) ^ m = 1 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      calc
        (-1 : R) ^ m * -1 * ((-1 : R) ^ m * -1)
          = (-1 : R) ^ m * (-1 * (-1 : R) ^ m * -1) := by simp only [mul_assoc]
        _ = (-1 : R) ^ m * (-(-1 * (-1 : R) ^ m)) := by simp only [mul_neg_one]
        _ = (-1 : R) ^ m * (-1 : R) ^ m := by rw [neg_one_mul, neg_neg]
        _ = 1 := ih
  calc
    (descPochhammer R n).eval (-ρ)
        = (-1 : R) ^ n * ((-1 : R) ^ n * (descPochhammer R n).eval (-ρ)) := by
            rw [← mul_assoc, hinv n, one_mul]
    _ = (-1 : R) ^ n * (ascPochhammer R n).eval ρ := by rw [← h]

/-- Complex Gamma-ratio identity $\Gamma(\rho + n) / \Gamma(\rho) = (\rho)_n$ away from the
non-positive integer poles of $\Gamma$. -/
theorem complex_gamma_add_nat_div_gamma {ρ : ℂ} (hρ : ∀ m : ℕ, ρ ≠ -(m : ℂ)) (n : ℕ) :
    Complex.Gamma (ρ + n) / Complex.Gamma ρ = (ascPochhammer ℂ n).eval ρ := by
  have hmul : Complex.Gamma (ρ + n) = (ascPochhammer ℂ n).eval ρ * Complex.Gamma ρ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hne : ρ + (n : ℂ) ≠ 0 := fun h0 ↦ hρ n (eq_neg_of_add_eq_zero_left h0)
      rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one (ρ + n) hne, ih,
        ascPochhammer_succ_eval]; ring
  rw [hmul, mul_div_cancel_right₀ _ (Complex.Gamma_ne_zero hρ)]

/-- Real Gamma-ratio identity $\Gamma(\rho + n) / \Gamma(\rho) = (\rho)_n$ away from the
non-positive integer poles of $\Gamma$. -/
theorem real_gamma_add_nat_div_gamma {ρ : ℝ} (hρ : ∀ m : ℕ, ρ ≠ -(m : ℝ)) (n : ℕ) :
    Real.Gamma (ρ + n) / Real.Gamma ρ = (ascPochhammer ℝ n).eval ρ := by
  have hmul : Real.Gamma (ρ + n) = (ascPochhammer ℝ n).eval ρ * Real.Gamma ρ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hne : ρ + (n : ℝ) ≠ 0 := fun h0 ↦ hρ n (eq_neg_of_add_eq_zero_left h0)
      rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hne, ih, ascPochhammer_succ_eval]; ring
  rw [hmul, mul_div_cancel_right₀ _ (Real.Gamma_ne_zero hρ)]

/-! ### 3. Formal Even Trigonometric Series and Logarithmic Series -/

/-- Formal even sinc power series $\sum_{i=0}^{\infty} \frac{(-1)^i}{(2i + 1)!} X^i$, representing
$\sin(\sqrt{X}) / \sqrt{X}$ over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def sincEvenSeries (R : Type*) [CommRing R] [Algebra ℚ R] : PowerSeries R :=
  PowerSeries.mk fun i ↦ algebraMap ℚ R ((-1 : ℚ) ^ i / ((2 * i + 1).factorial : ℚ))

/-- Definitional unfolding of `sincEvenSeries`. -/
theorem sincEvenSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    sincEvenSeries R =
      PowerSeries.mk fun i ↦ algebraMap ℚ R ((-1 : ℚ) ^ i / ((2 * i + 1).factorial : ℚ)) := rfl

/-- Coefficient of $X^i$ in `sincEvenSeries R`. -/
@[simp, grind =]
theorem coeff_sincEvenSeries {R : Type*} [CommRing R] [Algebra ℚ R] (i : ℕ) :
    coeff i (sincEvenSeries R) =
      algebraMap ℚ R ((-1 : ℚ) ^ i / ((2 * i + 1).factorial : ℚ)) := PowerSeries.coeff_mk _ _

/-- Constant term of `sincEvenSeries R` equals $1$. -/
@[simp]
theorem constantCoeff_sincEvenSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    constantCoeff (sincEvenSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_sincEvenSeries]; simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `sincEvenSeries`. -/
@[simp]
theorem map_sincEvenSeries {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) : PowerSeries.map f (sincEvenSeries R) = sincEvenSeries S := by
  ext i; simp [RingHom.map_rat_algebraMap]

private lemma constantCoeff_sincEvenSeries_sub_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    constantCoeff (sincEvenSeries R - 1) = 0 := by simp

private lemma hasSubst_sincEvenSeries_sub_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    HasSubst (sincEvenSeries R - 1) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_sincEvenSeries_sub_one R)

/-- Formal even cosine power series $\sum_{i=0}^{\infty} \frac{(-1)^i}{(2i)!} X^i$, representing
$\cos(\sqrt{X})$ over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def cosEvenSeries (R : Type*) [CommRing R] [Algebra ℚ R] : PowerSeries R :=
  PowerSeries.mk fun i ↦ algebraMap ℚ R ((-1 : ℚ) ^ i / ((2 * i).factorial : ℚ))

/-- Definitional unfolding of `cosEvenSeries`. -/
theorem cosEvenSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    cosEvenSeries R =
      PowerSeries.mk fun i ↦ algebraMap ℚ R ((-1 : ℚ) ^ i / ((2 * i).factorial : ℚ)) := rfl

/-- Coefficient of $X^i$ in `cosEvenSeries R`. -/
@[simp, grind =]
theorem coeff_cosEvenSeries {R : Type*} [CommRing R] [Algebra ℚ R] (i : ℕ) :
    coeff i (cosEvenSeries R) =
      algebraMap ℚ R ((-1 : ℚ) ^ i / ((2 * i).factorial : ℚ)) := PowerSeries.coeff_mk _ _

/-- Constant term of `cosEvenSeries R` equals $1$. -/
@[simp]
theorem constantCoeff_cosEvenSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    constantCoeff (cosEvenSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_cosEvenSeries]; simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `cosEvenSeries`. -/
@[simp]
theorem map_cosEvenSeries {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) : PowerSeries.map f (cosEvenSeries R) = cosEvenSeries S := by
  ext i; simp [RingHom.map_rat_algebraMap]

private lemma constantCoeff_cosEvenSeries_sub_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    constantCoeff (cosEvenSeries R - 1) = 0 := by simp

private lemma hasSubst_cosEvenSeries_sub_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    HasSubst (cosEvenSeries R - 1) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_cosEvenSeries_sub_one R)

/-- Formal power series $-\log(\mathrm{sinc}(\sqrt{X})) \in R\llbracket X \rrbracket$, defined by
`-(PowerSeries.log R).subst (sincEvenSeries R - 1)`. -/
noncomputable def negLogSincEvenSeries (R : Type*) [CommRing R] [Algebra ℚ R] : PowerSeries R :=
  -(PowerSeries.log R).subst (sincEvenSeries R - 1)

/-- Definitional unfolding of `negLogSincEvenSeries`. -/
theorem negLogSincEvenSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    negLogSincEvenSeries R = -(PowerSeries.log R).subst (sincEvenSeries R - 1) := rfl

/-- Constant term of `negLogSincEvenSeries R` vanishes. -/
@[simp]
theorem constantCoeff_negLogSincEvenSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    constantCoeff (negLogSincEvenSeries R) = 0 := by
  rw [negLogSincEvenSeries_def, map_neg, neg_eq_zero, PowerSeries.constantCoeff_eq]
  exact PowerSeries.constantCoeff_subst_eq_zero
    (by rw [← PowerSeries.constantCoeff_eq]; exact constantCoeff_sincEvenSeries_sub_one R)
    (PowerSeries.log R) PowerSeries.constantCoeff_log

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`negLogSincEvenSeries`. -/
@[simp]
theorem map_negLogSincEvenSeries {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) : PowerSeries.map f (negLogSincEvenSeries R) = negLogSincEvenSeries S := by
  rw [negLogSincEvenSeries_def, negLogSincEvenSeries_def, map_neg]; congr 1
  have h := PowerSeries.map_subst (h := f) (hasSubst_sincEvenSeries_sub_one R) (PowerSeries.log R)
  change PowerSeries.map f ((PowerSeries.log R).subst (sincEvenSeries R - 1)) =
    ((PowerSeries.log R).map f).subst ((PowerSeries.map f) (sincEvenSeries R - 1)) at h
  rw [h, PowerSeries.map_log, map_sub, map_sincEvenSeries, map_one]

/-- `negLogSincEvenSeries R` has zero constant term and is substitutable into power series. -/
theorem hasSubst_negLogSincEvenSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    HasSubst (negLogSincEvenSeries R) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_negLogSincEvenSeries R)

/-! ### 4. BRCP Partition Sums and Master Binomial-Partition Composition -/

/-- Symbolic bivariate recursive central partition (BRCP) sum of order `k`, summing
$\binom{N_k}{m_1, \dots, m_k} q_{N_k} a^{N_k} \prod_{i=1}^{k} p_i^{m_i}$ over
`m ∈ partitionMultFinset k`. -/
def brcpPartitionSum {R : Type*} [CommSemiring R] (k : ℕ) (p q : ℕ → R) (a : R) : R :=
  ∑ m ∈ partitionMultFinset k,
    (Nat.multinomial Finset.univ m : R) * q (partitionLength m) * a ^ partitionLength m *
      ∏ i : Fin k, p (i.1 + 1) ^ m i

/-- Definitional unfolding of `brcpPartitionSum`. -/
theorem brcpPartitionSum_def {R : Type*} [CommSemiring R] (k : ℕ) (p q : ℕ → R) (a : R) :
    brcpPartitionSum k p q a =
      ∑ m ∈ partitionMultFinset k,
        (Nat.multinomial Finset.univ m : R) * q (partitionLength m) * a ^ partitionLength m *
          ∏ i : Fin k, p (i.1 + 1) ^ m i := rfl

private lemma coeff_subst_eq_brcpPartitionSum {R : Type*} [CommRing R] (F G : PowerSeries R)
    (hG : constantCoeff G = 0) (k : ℕ) :
    coeff k (F.subst G) = brcpPartitionSum k (fun i ↦ coeff i G) (fun N ↦ coeff N F) 1 := by
  rw [PowerSeries.coeff_subst_eq_sum_range F hG k, brcpPartitionSum_def]
  have hpow_coeff : ∀ N : ℕ, coeff k (G ^ N) =
      ∑ m ∈ (Finset.piAntidiag Finset.univ N).filter (fun m : Fin k → ℕ ↦
          ∑ i : Fin k, (i.1 + 1) * m i = k),
        (Nat.multinomial Finset.univ m : R) * ∏ i : Fin k, (coeff (i.1 + 1) G) ^ m i := by
    intro N
    rw [PowerSeries.coeff_pow_of_constantCoeff_eq_zero hG k N,
      ← Polynomial.coeff_pow_sum_Icc_of_le (fun i ↦ coeff i G) le_rfl N,
      sum_Icc_one_eq_sum_fin k (fun j ↦ Polynomial.C (coeff j G) * Polynomial.X ^ j),
      Finset.sum_pow_eq_sum_piAntidiag, Polynomial.finsetSum_coeff, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hprod :
        ∏ i : Fin k, (Polynomial.C (coeff (i.1 + 1) G) * Polynomial.X ^ (i.1 + 1)) ^ m i =
          Polynomial.C (∏ i : Fin k, (coeff (i.1 + 1) G) ^ m i) *
            Polynomial.X ^ (∑ i : Fin k, (i.1 + 1) * m i) := by
      simp_rw [mul_pow, ← map_pow Polynomial.C, ← pow_mul, Finset.prod_mul_distrib,
        ← map_prod Polynomial.C, Finset.prod_pow_eq_pow_sum]
    rw [hprod, ← Polynomial.C_eq_natCast, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    by_cases hsum : ∑ i : Fin k, (i.1 + 1) * m i = k
    · simp [hsum]
    · simp [hsum, Ne.symm hsum]
  have hmaps : ∀ m ∈ partitionMultFinset k, partitionLength m ∈ Finset.range (k + 1) := fun m hm ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (partitionLength_le_of_mem hm))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  rw [smul_eq_mul, hpow_coeff N, Finset.mul_sum]
  have hset :
      (Finset.piAntidiag Finset.univ N).filter
          (fun m : Fin k → ℕ ↦ ∑ i : Fin k, (i.1 + 1) * m i = k) =
        (partitionMultFinset k).filter (fun m ↦ partitionLength m = N) := by
    ext m
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_piAntidiag,
      mem_partitionMultFinset_iff_sum, partitionLength_def]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨⟨h1, fun _ _ ↦ Finset.mem_univ _⟩, h2⟩⟩
  rw [hset]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [(Finset.mem_filter.mp hm).2, one_pow, mul_one]; ring

private lemma multinomial_div_factorial_eq_prod_inv {k : ℕ} (m : Fin k → ℕ) :
    (Nat.multinomial Finset.univ m : ℚ) * (1 / ((partitionLength m).factorial : ℚ)) =
      ∏ i : Fin k, (1 / ((m i).factorial : ℚ)) := by
  have hspec : (∏ i : Fin k, ((m i).factorial : ℚ)) * (Nat.multinomial Finset.univ m : ℚ) =
      ((partitionLength m).factorial : ℚ) := mod_cast Nat.multinomial_spec Finset.univ m
  have hprod_ne : (∏ i : Fin k, ((m i).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m i))
  have hlen_ne : ((partitionLength m).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (partitionLength m))
  simp only [one_div]
  rw [mul_inv_eq_iff_eq_mul₀ hlen_ne, ← hspec, ← mul_assoc]
  symm
  calc
    (∏ x : Fin k, ((m x).factorial : ℚ)⁻¹) * (∏ i : Fin k, ((m i).factorial : ℚ)) *
        (Nat.multinomial Finset.univ m : ℚ)
      = (∏ i : Fin k, ((m i).factorial : ℚ)⁻¹ * ((m i).factorial : ℚ)) *
          (Nat.multinomial Finset.univ m : ℚ) := by rw [← Finset.prod_mul_distrib]
    _ = (∏ _ : Fin k, (1 : ℚ)) * (Nat.multinomial Finset.univ m : ℚ) := by
          congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
          exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m i)))
    _ = (Nat.multinomial Finset.univ m : ℚ) := by simp

private noncomputable def partitionPochhammerPoly (w : ℕ → ℚ) (k : ℕ) : Polynomial ℚ :=
  Polynomial.C ((-1 : ℚ) ^ k) *
    ∑ m ∈ partitionMultFinset k,
      Polynomial.C ((-1 : ℚ) ^ partitionLength m *
        ∏ i : Fin k, (w (i.1 + 1)) ^ m i * (1 / ((m i).factorial : ℚ))) *
      ascPochhammer ℚ (partitionLength m)

private lemma partitionPochhammerPoly_zero (w : ℕ → ℚ) : partitionPochhammerPoly w 0 = 1 := by
  rw [partitionPochhammerPoly, partitionMultFinset_zero]; simp [partitionLength]

private lemma aeval_partitionPochhammerPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : ℕ → ℚ) (ρ : R) (k : ℕ) :
    Polynomial.aeval ρ (partitionPochhammerPoly w k) =
      (-1 : R) ^ k * ∑ m ∈ partitionMultFinset k,
        (-1 : R) ^ partitionLength m * (ascPochhammer R (partitionLength m)).eval ρ *
          ∏ i : Fin k, (algebraMap ℚ R (w (i.1 + 1))) ^ m i *
            algebraMap ℚ R (1 / ((m i).factorial : ℚ)) := by
  rw [partitionPochhammerPoly, map_mul, Polynomial.aeval_C, map_pow, map_neg, map_one, map_sum]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hp : Polynomial.aeval ρ (ascPochhammer ℚ (partitionLength m)) =
      (ascPochhammer R (partitionLength m)).eval ρ := by
    rw [Polynomial.aeval_def, ← ascPochhammer_eval₂ (algebraMap ℚ R)]
  rw [map_mul, Polynomial.aeval_C, hp, map_mul, map_pow, map_neg, map_one, map_prod]
  simp only [map_mul, map_pow]; ring

private lemma brcp_eq_aeval_partitionPochhammerPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : ℕ → ℚ) (ρ : R) (k : ℕ) :
    brcpPartitionSum k (fun i ↦ (-1 : R) ^ (i + 1) * algebraMap ℚ R (w i))
        (fun N ↦ (ascPochhammer R N).eval ρ * algebraMap ℚ R (1 / (N.factorial : ℚ))) 1 =
      Polynomial.aeval ρ (partitionPochhammerPoly w k) := by
  rw [brcpPartitionSum_def, aeval_partitionPochhammerPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hk_sum : ∑ i : Fin k, (i.1 + 1) * m i = k := mem_partitionMultFinset_iff_sum.mp hm
  have hsign : ∏ i : Fin k, ((-1 : R) ^ (i.1 + 1 + 1)) ^ m i =
      (-1 : R) ^ k * (-1 : R) ^ partitionLength m := by
    simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum]
    have hexp : ∑ i : Fin k, (i.1 + 1 + 1) * m i = k + partitionLength m := by
      calc
        ∑ i : Fin k, (i.1 + 1 + 1) * m i
          = ∑ i : Fin k, ((i.1 + 1) * m i + m i) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [add_mul, one_mul]
        _ = (∑ i : Fin k, (i.1 + 1) * m i) + ∑ i : Fin k, m i := Finset.sum_add_distrib
        _ = k + partitionLength m := by rw [hk_sum, partitionLength_def]
    rw [hexp, pow_add]
  have hmult : (Nat.multinomial Finset.univ m : R) *
      algebraMap ℚ R (1 / ((partitionLength m).factorial : ℚ)) =
        ∏ i : Fin k, algebraMap ℚ R (1 / ((m i).factorial : ℚ)) := by
    have hq := congrArg (algebraMap ℚ R) (multinomial_div_factorial_eq_prod_inv m)
    simpa only [map_mul, map_natCast, map_prod] using hq
  simp_rw [mul_pow]
  rw [one_pow, mul_one, Finset.prod_mul_distrib, hsign]
  calc
    (Nat.multinomial Finset.univ m : R) *
        ((ascPochhammer R (partitionLength m)).eval ρ *
          algebraMap ℚ R (1 / ↑(partitionLength m).factorial)) *
        ((-1 : R) ^ k * (-1 : R) ^ partitionLength m *
          ∏ i : Fin k, algebraMap ℚ R (w (i.1 + 1)) ^ m i)
      = (-1 : R) ^ k * ((-1 : R) ^ partitionLength m *
          (ascPochhammer R (partitionLength m)).eval ρ *
          ((∏ i : Fin k, algebraMap ℚ R (w (i.1 + 1)) ^ m i) *
            ((Nat.multinomial Finset.univ m : R) *
              algebraMap ℚ R (1 / ↑(partitionLength m).factorial)))) := by ring
    _ = _ := by rw [hmult, ← Finset.prod_mul_distrib]

private lemma coeff_subst_binomial_eq_partitionPochhammerPoly (w : ℕ → ℚ) (G : PowerSeries ℚ)
    (hG0 : constantCoeff G = 0) (hGc : ∀ i : ℕ, coeff (i + 1) G = (-1 : ℚ) ^ (i + 1) * w (i + 1))
    (q : ℚ) (k : ℕ) :
    coeff k ((PowerSeries.binomialSeries ℚ (-q)).subst G) =
      Polynomial.aeval q (partitionPochhammerPoly w k) := by
  rw [coeff_subst_eq_brcpPartitionSum _ _ hG0 k, brcpPartitionSum_def,
    aeval_partitionPochhammerPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hk_sum : ∑ i : Fin k, (i.1 + 1) * m i = k := mem_partitionMultFinset_iff_sum.mp hm
  rw [PowerSeries.coeff_binomialSeries_eq_descPochhammer (-q) (partitionLength m),
    descPochhammer_eval_neg_eq_ascPochhammer]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, one_pow, mul_one]
  have hp : ∏ i : Fin k, coeff (i.1 + 1) G ^ m i =
      (-1 : ℚ) ^ k * ∏ i : Fin k, w (i.1 + 1) ^ m i := by
    simp_rw [hGc, mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk_sum]
  rw [hp, Finset.prod_mul_distrib, ← multinomial_div_factorial_eq_prod_inv]; ring

/-! ### 5. Generalized Cosecant Polynomials, Numbers, Series, and Recurrence -/

/-- The $k$-th generalized cosecant polynomial $c_{X, k} \in \mathbb{Q}[X]$ of degree $k$, defined
over integer partitions of $k$ with rising Pochhammer factors $(X)_{N_k}$. -/
noncomputable def genCosecantPoly (k : ℕ) : Polynomial ℚ :=
  Polynomial.C ((-1 : ℚ) ^ k) *
    ∑ m ∈ partitionMultFinset k,
      Polynomial.C ((-1 : ℚ) ^ partitionLength m *
        ∏ i : Fin k,
          (1 / ((2 * (i.1 + 1) + 1).factorial : ℚ)) ^ m i * (1 / ((m i).factorial : ℚ))) *
      ascPochhammer ℚ (partitionLength m)

/-- Definitional unfolding of `genCosecantPoly`. -/
theorem genCosecantPoly_def (k : ℕ) :
    genCosecantPoly k =
      Polynomial.C ((-1 : ℚ) ^ k) *
        ∑ m ∈ partitionMultFinset k,
          Polynomial.C ((-1 : ℚ) ^ partitionLength m *
            ∏ i : Fin k,
              (1 / ((2 * (i.1 + 1) + 1).factorial : ℚ)) ^ m i * (1 / ((m i).factorial : ℚ))) *
          ascPochhammer ℚ (partitionLength m) := rfl

/-- Generalized cosecant number $c_{\rho, k} \in R$ over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def genCosecant {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) (k : ℕ) : R :=
  Polynomial.aeval ρ (genCosecantPoly k)

/-- Definitional unfolding of `genCosecant`. -/
theorem genCosecant_def {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) (k : ℕ) :
    genCosecant ρ k = Polynomial.aeval ρ (genCosecantPoly k) := rfl

/-- Formal generating series $\sum_{k=0}^{\infty} c_{\rho, k} X^k \in R\llbracket X \rrbracket$,
representing $\bigl(\sqrt{X} / \sin\sqrt{X}\bigr)^{\rho}$. -/
noncomputable def genCosecantSeries {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) :
    PowerSeries R := PowerSeries.mk (genCosecant ρ)

/-- Definitional unfolding of `genCosecantSeries`. -/
theorem genCosecantSeries_def {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) :
    genCosecantSeries ρ = PowerSeries.mk (genCosecant ρ) := rfl

/-- Coefficient of $X^k$ in `genCosecantSeries ρ` equals `genCosecant ρ k`. -/
@[simp, grind =]
theorem coeff_genCosecantSeries {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) (k : ℕ) :
    coeff k (genCosecantSeries ρ) = genCosecant ρ k := PowerSeries.coeff_mk _ _

private lemma genCosecantPoly_zero : genCosecantPoly 0 = 1 :=
  partitionPochhammerPoly_zero fun i ↦ 1 / ((2 * i + 1).factorial : ℚ)

/-- Zeroth generalized cosecant number $c_{\rho, 0} = 1$ for all $\rho$. -/
@[simp]
theorem genCosecant_zero_right {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) :
    genCosecant ρ 0 = 1 := by simp [genCosecant_def, genCosecantPoly_zero]

/-- Vanishing at $\rho = 0$ in positive degree: $c_{0, k + 1} = 0$. -/
@[simp]
theorem genCosecant_zero_left_succ {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    genCosecant (0 : R) (k + 1) = 0 := by
  have heval0 : Polynomial.aeval (0 : ℚ) (genCosecantPoly (k + 1)) = 0 := by
    rw [genCosecantPoly_def, map_mul, map_sum]
    suffices ∑ m ∈ partitionMultFinset (k + 1),
        Polynomial.aeval (0 : ℚ)
          (Polynomial.C ((-1 : ℚ) ^ partitionLength m *
            ∏ i : Fin (k + 1), (1 / ((2 * (i.1 + 1) + 1).factorial : ℚ)) ^ m i *
              (1 / ((m i).factorial : ℚ))) *
            ascPochhammer ℚ (partitionLength m)) = 0 by rw [this, mul_zero]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hpos : partitionLength m ≠ 0 := (partitionLength_pos_of_mem (Nat.succ_pos k) hm).ne'
    have hpoch : Polynomial.aeval (0 : ℚ) (ascPochhammer ℚ (partitionLength m)) = 0 := by
      rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
        ascPochhammer_ne_zero_eval_zero _ hpos]
    rw [map_mul, hpoch, mul_zero]
  rw [genCosecant_def, show (0 : R) = algebraMap ℚ R 0 by simp, Polynomial.aeval_algebraMap_apply,
    heval0, map_zero]

/-- Constant term of `genCosecantSeries ρ` equals $1$. -/
@[simp]
theorem constantCoeff_genCosecantSeries {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) :
    constantCoeff (genCosecantSeries ρ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_genCosecantSeries,
    genCosecant_zero_right]

private lemma map_aeval_rat_poly {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (p : Polynomial ℚ) (ρ : R) :
    f (Polynomial.aeval ρ p) = Polynomial.aeval (f ρ) p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  have hcomp : f.comp (algebraMap ℚ R) = algebraMap ℚ S := by
    ext q; exact RingHom.map_rat_algebraMap f q
  rw [hcomp]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `genCosecant`. -/
theorem map_genCosecant {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (ρ : R) (k : ℕ) : f (genCosecant ρ k) = genCosecant (f ρ) k :=
  map_aeval_rat_poly f (genCosecantPoly k) ρ

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `genCosecantSeries`. -/
theorem map_genCosecantSeries {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (ρ : R) : PowerSeries.map f (genCosecantSeries ρ) = genCosecantSeries (f ρ) := by
  ext k; simp [map_genCosecant]

/-- Over $\mathbb{Q}$, `genCosecant q k` equals `(genCosecantPoly k).eval q`. -/
theorem genCosecant_rat (q : ℚ) (k : ℕ) : genCosecant q k = (genCosecantPoly k).eval q := by
  simp [genCosecant_def]

/-- Evaluating `genCosecant` at `Polynomial.X : Polynomial ℚ` recovers `genCosecantPoly k`. -/
theorem genCosecant_X (k : ℕ) :
    genCosecant (Polynomial.X : Polynomial ℚ) k = genCosecantPoly k := by
  simp [genCosecant_def]

/-- Partition-multiplicity formula for the generalized cosecant numbers $c_{\rho, k}$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem genCosecant_eq_sum_partitionMult {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) (k : ℕ) :
    genCosecant ρ k =
      (-1 : R) ^ k * ∑ m ∈ partitionMultFinset k,
        (-1 : R) ^ partitionLength m * (ascPochhammer R (partitionLength m)).eval ρ *
          ∏ i : Fin k, (algebraMap ℚ R (1 / ((2 * (i.1 + 1) + 1).factorial : ℚ))) ^ m i *
            algebraMap ℚ R (1 / ((m i).factorial : ℚ)) :=
  aeval_partitionPochhammerPoly (fun i ↦ 1 / ((2 * i + 1).factorial : ℚ)) ρ k

/-- Partition formula for $c_{\rho, k}$ indexed directly by `p : Nat.Partition k`. -/
theorem genCosecant_eq_sum_partition {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) (k : ℕ) :
    genCosecant ρ k =
      (-1 : R) ^ k * ∑ p : Nat.Partition k,
        (-1 : R) ^ p.parts.card * (ascPochhammer R p.parts.card).eval ρ *
          ∏ i : Fin k,
            (algebraMap ℚ R (1 / ((2 * (i.1 + 1) + 1).factorial : ℚ))) ^
                (p.parts.count (i.1 + 1)) *
              algebraMap ℚ R (1 / (((p.parts.count (i.1 + 1)).factorial : ℚ))) := by
  rw [genCosecant_eq_sum_partitionMult, ← Finset.sum_coe_sort (partitionMultFinset k)]
  congr 1; exact (Fintype.sum_equiv (partitionMultEquiv k) _ _ fun p ↦ by simp).symm

/-- Complex Gamma-ratio partition formula for $c_{\rho, k}$ away from non-positive integers. -/
theorem genCosecant_complex_eq_sum_gamma {ρ : ℂ} (hρ : ∀ n : ℕ, ρ ≠ -(n : ℂ)) (k : ℕ) :
    genCosecant ρ k =
      (-1 : ℂ) ^ k * ∑ m ∈ partitionMultFinset k,
        (-1 : ℂ) ^ partitionLength m *
          (Complex.Gamma (ρ + partitionLength m) / Complex.Gamma ρ) *
          ∏ i : Fin k, (1 / ((2 * (i.1 + 1) + 1).factorial : ℂ)) ^ m i *
            (1 / ((m i).factorial : ℂ)) := by
  rw [genCosecant_eq_sum_partitionMult]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [complex_gamma_add_nat_div_gamma hρ]; simp

/-- Real Gamma-ratio partition formula for $c_{\rho, k}$ away from non-positive integers. -/
theorem genCosecant_real_eq_sum_gamma {ρ : ℝ} (hρ : ∀ n : ℕ, ρ ≠ -(n : ℝ)) (k : ℕ) :
    genCosecant ρ k =
      (-1 : ℝ) ^ k * ∑ m ∈ partitionMultFinset k,
        (-1 : ℝ) ^ partitionLength m *
          (Real.Gamma (ρ + partitionLength m) / Real.Gamma ρ) *
          ∏ i : Fin k, (1 / ((2 * (i.1 + 1) + 1).factorial : ℝ)) ^ m i *
            (1 / ((m i).factorial : ℝ)) := by
  rw [genCosecant_eq_sum_partitionMult]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [real_gamma_add_nat_div_gamma hρ]; simp

/-- Formal binomial-series composition over $\mathbb{Q}$:
$\sum_{k=0}^{\infty} c_{q, k} X^k = (1 + (\mathrm{sinc}(\sqrt{X}) - 1))^{-q}$. -/
theorem genCosecantSeries_eq_subst_binomial (q : ℚ) :
    genCosecantSeries q = (PowerSeries.binomialSeries ℚ (-q)).subst (sincEvenSeries ℚ - 1) := by
  ext k; rw [coeff_genCosecantSeries, genCosecant_def]; symm
  exact coeff_subst_binomial_eq_partitionPochhammerPoly
    (fun i ↦ 1 / ((2 * i + 1).factorial : ℚ)) (sincEvenSeries ℚ - 1)
    (constantCoeff_sincEvenSeries_sub_one ℚ)
    (fun i ↦ by
      rw [map_sub, coeff_sincEvenSeries, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero i), sub_zero]; simp [div_eq_mul_inv]) q k

private lemma rat_poly_eq_of_eval_eq (p₁ p₂ : Polynomial ℚ)
    (h : ∀ q : ℚ, p₁.eval q = p₂.eval q) : p₁ = p₂ :=
  Polynomial.eq_of_infinite_eval_eq p₁ p₂ (by simpa [h] using Set.infinite_univ)

private lemma coeff_subst_exp_C_mul_negLogSincEvenSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (s : S) (k : ℕ) :
    coeff k ((PowerSeries.exp S).subst (PowerSeries.C s * negLogSincEvenSeries S)) =
      Polynomial.aeval s
        (∑ n ∈ Finset.range (k + 1),
          Polynomial.C
              ((1 / (n.factorial : ℚ)) * coeff k (negLogSincEvenSeries ℚ ^ n)) *
            Polynomial.X ^ n) := by
  have hc0 : constantCoeff (PowerSeries.C s * negLogSincEvenSeries S) = 0 := by simp
  rw [PowerSeries.coeff_subst_eq_sum_range _ hc0 k, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hpow_map : negLogSincEvenSeries S ^ n =
      PowerSeries.map (algebraMap ℚ S) (negLogSincEvenSeries ℚ ^ n) := by
    rw [map_pow, map_negLogSincEvenSeries]
  rw [PowerSeries.coeff_exp, smul_eq_mul, mul_pow, ← map_pow PowerSeries.C,
    PowerSeries.coeff_C_mul, hpow_map, PowerSeries.coeff_map, map_mul (Polynomial.aeval s),
    Polynomial.aeval_C, map_mul (algebraMap ℚ S), map_pow (Polynomial.aeval s),
    Polynomial.aeval_X]
  ring

/-- Formal exponential-logarithmic representation of `genCosecantSeries` over any commutative
$\mathbb{Q}$-algebra $R$: $\sum_{k=0}^{\infty} c_{\rho, k} X^k =
\exp\bigl(-\rho \log(\mathrm{sinc}(\sqrt{X}))\bigr)$. -/
theorem genCosecantSeries_eq_subst_exp {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) :
    genCosecantSeries ρ =
      (PowerSeries.exp R).subst (PowerSeries.C ρ * negLogSincEvenSeries R) := by
  ext k
  have hrat_exp : ∀ q : ℚ,
      (PowerSeries.exp ℚ).subst (PowerSeries.C q * negLogSincEvenSeries ℚ) =
        genCosecantSeries q := fun q ↦ by
    have hsub1 : HasSubst (PowerSeries.C (-q) * PowerSeries.log ℚ) := HasSubst.log.mul_right
    have hsub2 : HasSubst (sincEvenSeries ℚ - 1) := hasSubst_sincEvenSeries_sub_one ℚ
    have hinner : (PowerSeries.C (-q) * PowerSeries.log ℚ).subst (sincEvenSeries ℚ - 1) =
        PowerSeries.C q * negLogSincEvenSeries ℚ := by
      rw [PowerSeries.subst_mul hsub2, PowerSeries.subst_C, negLogSincEvenSeries_def,
        ← PowerSeries.C_apply, map_neg]; ring
    rw [genCosecantSeries_eq_subst_binomial q, ← PowerSeries.subst_exp_C_mul_log (-q),
      PowerSeries.subst_comp_subst_apply hsub1 hsub2, hinner]
  let P : Polynomial ℚ := ∑ n ∈ Finset.range (k + 1),
    Polynomial.C ((1 / (n.factorial : ℚ)) * coeff k (negLogSincEvenSeries ℚ ^ n)) *
      Polynomial.X ^ n
  have hP_eq : genCosecantPoly k = P := rat_poly_eq_of_eval_eq _ _ fun q ↦ by
    have hq1 : coeff k ((PowerSeries.exp ℚ).subst (PowerSeries.C q * negLogSincEvenSeries ℚ)) =
        Polynomial.aeval q P := coeff_subst_exp_C_mul_negLogSincEvenSeries q k
    have hq2 := congrArg (coeff (R := ℚ) k) (hrat_exp q)
    rw [hq2, coeff_genCosecantSeries, genCosecant_rat, Polynomial.aeval_def,
      Algebra.algebraMap_self, Polynomial.eval₂_id] at hq1
    exact hq1
  rw [coeff_genCosecantSeries, genCosecant_def, hP_eq,
    ← coeff_subst_exp_C_mul_negLogSincEvenSeries ρ k]

/-- At $\rho = 0$, the generalized cosecant generating series equals $1$. -/
@[simp]
theorem genCosecantSeries_zero {R : Type*} [CommRing R] [Algebra ℚ R] :
    genCosecantSeries (0 : R) = 1 := by ext k; cases k <;> simp

/-- Exponential addition law `genCosecantSeries (ρ + σ) = genCosecantSeries ρ * genCosecantSeries σ`
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem genCosecantSeries_add {R : Type*} [CommRing R] [Algebra ℚ R] (ρ σ : R) :
    genCosecantSeries (ρ + σ) = genCosecantSeries ρ * genCosecantSeries σ := by
  have hL : HasSubst (negLogSincEvenSeries R) := hasSubst_negLogSincEvenSeries R
  have hresc : ∀ r : R,
      (PowerSeries.rescale r (PowerSeries.exp R)).subst (negLogSincEvenSeries R) =
        genCosecantSeries r := fun r ↦ by
    rw [PowerSeries.rescale_eq_subst,
      PowerSeries.subst_comp_subst_apply (HasSubst.smul_X' r) hL,
      PowerSeries.smul_eq_C_mul, PowerSeries.subst_mul hL, PowerSeries.subst_C,
      ← PowerSeries.C_apply, PowerSeries.subst_X hL, ← genCosecantSeries_eq_subst_exp]
  rw [← hresc (ρ + σ), ← PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.subst_mul hL, hresc ρ,
    hresc σ]

/-- At $\rho = -1$, `genCosecantSeries (-1)` recovers `sincEvenSeries R`. -/
@[simp]
theorem genCosecantSeries_neg_one {R : Type*} [CommRing R] [Algebra ℚ R] :
    genCosecantSeries (-1 : R) = sincEvenSeries R := by
  have hsub : HasSubst (sincEvenSeries R - 1) := hasSubst_sincEvenSeries_sub_one R
  rw [genCosecantSeries_eq_subst_exp, negLogSincEvenSeries_def]
  have harg : PowerSeries.C (-1 : R) * -(PowerSeries.log R).subst (sincEvenSeries R - 1) =
      (PowerSeries.log R).subst (sincEvenSeries R - 1) := by rw [map_neg, map_one]; ring
  rw [harg, ← PowerSeries.subst_comp_subst_apply HasSubst.log hsub,
    PowerSeries.subst_exp_log R, PowerSeries.subst_add hsub, PowerSeries.subst_one,
    PowerSeries.subst_X hsub]; ring

/-- Reciprocal power-series identity `sincEvenSeries R * genCosecantSeries 1 = 1`. -/
theorem sincEvenSeries_mul_genCosecantSeries_one {R : Type*} [CommRing R] [Algebra ℚ R] :
    sincEvenSeries R * genCosecantSeries (1 : R) = 1 := by
  rw [← genCosecantSeries_neg_one, ← genCosecantSeries_add, neg_add_cancel,
    genCosecantSeries_zero]

/-- Integer-power reciprocal identity `(sincEvenSeries R) ^ n * genCosecantSeries n = 1`. -/
theorem sincEvenSeries_pow_mul_genCosecantSeries_nat {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) : sincEvenSeries R ^ n * genCosecantSeries (n : R) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      sincEvenSeries R ^ (n + 1) * genCosecantSeries ((n + 1 : ℕ) : R)
          = (sincEvenSeries R ^ n * genCosecantSeries (n : R)) *
              (sincEvenSeries R * genCosecantSeries (1 : R)) := by
            rw [pow_succ, Nat.cast_add, Nat.cast_one, genCosecantSeries_add]; ring
      _ = 1 := by rw [ih, sincEvenSeries_mul_genCosecantSeries_one, one_mul]

private lemma derivative_X_mul_sincSubstSq :
    derivative (PowerSeries.X * (sincEvenSeries ℚ).subst (PowerSeries.X ^ 2 : PowerSeries ℚ)) =
      (cosEvenSeries ℚ).subst (PowerSeries.X ^ 2 : PowerSeries ℚ) := by
  have h2 : (2 : ℕ) ≠ 0 := by decide
  ext n; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_subst_X_pow h2, PowerSeries.coeff_subst_X_pow h2]
  by_cases hn : 2 ∣ n
  · obtain ⟨m, rfl⟩ := hn
    simp only [dvd_mul_right, ↓reduceIte, Algebra.algebraMap_self, RingHom.id_apply,
      Nat.mul_div_right _ (by decide : 0 < 2), coeff_sincEvenSeries, coeff_cosEvenSeries]
    have hfac : ((2 * m + 1).factorial : ℚ) = ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).factorial : ℚ) :=
      mod_cast Nat.factorial_succ (2 * m)
    have hne : ((2 * m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne2 : ((2 * m).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
    rw [hfac]; push_cast; field_simp
  · simp [hn]

private lemma derivative_cosSubstSq :
    derivative ((cosEvenSeries ℚ).subst (PowerSeries.X ^ 2 : PowerSeries ℚ)) =
      -(PowerSeries.X * (sincEvenSeries ℚ).subst (PowerSeries.X ^ 2 : PowerSeries ℚ)) := by
  have h2 : (2 : ℕ) ≠ 0 := by decide
  ext n; cases n with
  | zero =>
    rw [PowerSeries.coeff_derivative, map_neg, PowerSeries.coeff_zero_X_mul, neg_zero,
      PowerSeries.coeff_subst_X_pow h2]; simp
  | succ n =>
    rw [PowerSeries.coeff_derivative, map_neg, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_subst_X_pow h2, PowerSeries.coeff_subst_X_pow h2]
    by_cases hn : 2 ∣ n
    · obtain ⟨m, rfl⟩ := hn
      have hdvd : 2 ∣ 2 * m + 1 + 1 := ⟨m + 1, by ring⟩
      have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      simp only [dvd_mul_right, hdvd, ↓reduceIte, Algebra.algebraMap_self, RingHom.id_apply,
        Nat.mul_div_right _ (by decide : 0 < 2), hdiv, coeff_cosEvenSeries, coeff_sincEvenSeries]
      have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
      rw [h2m, Nat.factorial_succ (2 * m + 1), pow_succ (-1 : ℚ)]
      have hne : ((2 * m + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : ((2 * m + 1 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp
    · have hndvd : ¬(2 ∣ n + 1 + 1) := by omega
      simp [hn, hndvd]

private lemma cosSubstSq_sq_add_X_mul_sincSubstSq_sq :
    ((cosEvenSeries ℚ).subst (PowerSeries.X ^ 2 : PowerSeries ℚ)) ^ 2 +
        (PowerSeries.X * (sincEvenSeries ℚ).subst (PowerSeries.X ^ 2 : PowerSeries ℚ)) ^ 2 = 1 := by
  have : HasUniqueDiv ℚ := .of_module_rat ℚ
  let C_s : PowerSeries ℚ := (cosEvenSeries ℚ).subst (PowerSeries.X ^ 2 : PowerSeries ℚ)
  let X_S : PowerSeries ℚ :=
    PowerSeries.X * (sincEvenSeries ℚ).subst (PowerSeries.X ^ 2 : PowerSeries ℚ)
  refine PowerSeries.derivative.ext ?_ ?_
  · rw [map_add, PowerSeries.derivative_one, PowerSeries.derivative_pow,
      PowerSeries.derivative_pow]
    change (2 : ℕ) * C_s ^ 1 * derivative C_s + (2 : ℕ) * X_S ^ 1 * derivative X_S = 0
    rw [derivative_cosSubstSq, derivative_X_mul_sincSubstSq]
    change (2 : ℕ) * C_s ^ 1 * -X_S + (2 : ℕ) * X_S ^ 1 * C_s = 0; ring
  · have h2 : (2 : ℕ) ≠ 0 := by decide
    simp [h2]

private lemma genCosecantSubstSq_second_order_ode (q : ℚ) :
    let F : ℚ → PowerSeries ℚ := fun r ↦ (genCosecantSeries r).subst (PowerSeries.X ^ 2)
    PowerSeries.X ^ 2 * derivative (derivative (F q)) -
        2 * PowerSeries.C q * PowerSeries.X * derivative (F q) +
        PowerSeries.C q * (1 + PowerSeries.C q) * F q +
        PowerSeries.C q ^ 2 * PowerSeries.X ^ 2 * F q =
      PowerSeries.C q * (1 + PowerSeries.C q) * F (q + 2) := by
  intro F
  have hX2 : HasSubst (PowerSeries.X ^ 2 : PowerSeries ℚ) := HasSubst.X_pow (by decide)
  let S : PowerSeries ℚ := (sincEvenSeries ℚ).subst (PowerSeries.X ^ 2)
  let C_s : PowerSeries ℚ := (cosEvenSeries ℚ).subst (PowerSeries.X ^ 2)
  let L_Z : PowerSeries ℚ := (negLogSincEvenSeries ℚ).subst (PowerSeries.X ^ 2)
  have hS_sub : HasSubst (S - 1) := HasSubst.of_constantCoeff_zero' (by simp [S])
  have hLZ_eq : L_Z = -(PowerSeries.log ℚ).subst (S - 1) := by
    dsimp [L_Z, S]
    rw [negLogSincEvenSeries_def, ← PowerSeries.coe_substAlgHom hX2, map_neg,
      PowerSeries.coe_substAlgHom hX2,
      PowerSeries.subst_comp_subst_apply (hasSubst_sincEvenSeries_sub_one ℚ) hX2,
      PowerSeries.subst_sub hX2, PowerSeries.subst_one]
  have hX_DS : PowerSeries.X * derivative S = C_s - S := by
    have h := derivative_X_mul_sincSubstSq
    rw [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one] at h
    change PowerSeries.X * derivative S + S = C_s at h; linear_combination h
  have hS_DLZ : S * derivative L_Z = -derivative S := by
    rw [hLZ_eq, map_neg, PowerSeries.derivative_subst hS_sub, map_sub, PowerSeries.derivative_one,
      sub_zero]
    have hlog_inv : ((derivative (PowerSeries.log ℚ)).subst (S - 1)) * S = 1 := by
      have h1 : S = (1 + PowerSeries.X : PowerSeries ℚ).subst (S - 1) := by
        rw [PowerSeries.subst_add hS_sub, PowerSeries.subst_one, PowerSeries.subst_X hS_sub]; ring
      calc
        ((derivative (PowerSeries.log ℚ)).subst (S - 1)) * S
            = ((derivative (PowerSeries.log ℚ)).subst (S - 1)) *
                ((1 + PowerSeries.X : PowerSeries ℚ).subst (S - 1)) := by rw [← h1]
        _ = (derivative (PowerSeries.log ℚ) * (1 + PowerSeries.X)).subst (S - 1) := by
              rw [PowerSeries.subst_mul hS_sub]
        _ = 1 := by rw [PowerSeries.derivative_log_mul_one_add_X, PowerSeries.subst_one]
    calc
      S * -((derivative (PowerSeries.log ℚ)).subst (S - 1) * derivative S)
          = -(((derivative (PowerSeries.log ℚ)).subst (S - 1) * S) * derivative S) := by ring
      _ = -derivative S := by rw [hlog_inv, one_mul]
  have hFq_exp : F q = (PowerSeries.exp ℚ).subst (PowerSeries.C q * L_Z) := by
    dsimp [F, L_Z]
    rw [genCosecantSeries_eq_subst_exp,
      PowerSeries.subst_comp_subst_apply (hasSubst_negLogSincEvenSeries ℚ).mul_right hX2,
      PowerSeries.subst_mul hX2, PowerSeries.subst_C, ← PowerSeries.C_apply]
  have hS_DF : S * derivative (F q) = -PowerSeries.C q * derivative S * F q := by
    have hsub_qL : HasSubst (PowerSeries.C q * L_Z) :=
      (HasSubst.of_constantCoeff_zero' (by simp [L_Z])).mul_right
    have hDF : derivative (F q) = F q * (PowerSeries.C q * derivative L_Z) := by
      conv_lhs => rw [hFq_exp]
      rw [PowerSeries.derivative_subst hsub_qL, PowerSeries.derivative_exp, Derivation.leibniz,
        PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul, ← hFq_exp]
    rw [hDF]
    calc
      S * (F q * (PowerSeries.C q * derivative L_Z))
          = PowerSeries.C q * (S * derivative L_Z) * F q := by ring
      _ = -PowerSeries.C q * derivative S * F q := by rw [hS_DLZ]; ring
  let G_q : PowerSeries ℚ := PowerSeries.X * derivative (F q) - PowerSeries.C q * F q
  have hS_Gq : S * G_q = -PowerSeries.C q * C_s * F q := by
    dsimp [G_q]
    calc
      S * (PowerSeries.X * derivative (F q) - PowerSeries.C q * F q)
          = PowerSeries.X * (S * derivative (F q)) - PowerSeries.C q * S * F q := by ring
      _ = -PowerSeries.C q * (PowerSeries.X * derivative S) * F q - PowerSeries.C q * S * F q := by
            rw [hS_DF]; ring
      _ = -PowerSeries.C q * C_s * F q := by rw [hX_DS]; ring
  have hDGq : derivative G_q =
      PowerSeries.X * derivative (derivative (F q)) + (1 - PowerSeries.C q) * derivative (F q) := by
    dsimp [G_q]
    rw [map_sub, Derivation.leibniz, Derivation.leibniz, PowerSeries.derivative_X,
      PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  have hdiff := congrArg derivative hS_Gq
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hdiff
  have hRHS_diff : derivative (-PowerSeries.C q * C_s * F q) =
      PowerSeries.C q * PowerSeries.X * S * F q - PowerSeries.C q * C_s * derivative (F q) := by
    have h1 : -PowerSeries.C q * C_s * F q = -(PowerSeries.C q * (C_s * F q)) := by ring
    rw [h1, map_neg, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, derivative_cosSubstSq]
    change -(PowerSeries.C q * (C_s * derivative (F q) + F q * -(PowerSeries.X * S))) = _; ring
  rw [hRHS_diff] at hdiff
  have hpyth : C_s ^ 2 + PowerSeries.X ^ 2 * S ^ 2 = 1 := by
    simpa [C_s, S, mul_pow] using cosSubstSq_sq_add_X_mul_sincSubstSq_sq
  have hS2_ode : S ^ 2 * (PowerSeries.X ^ 2 * derivative (derivative (F q)) -
        2 * PowerSeries.C q * PowerSeries.X * derivative (F q) +
        PowerSeries.C q * (1 + PowerSeries.C q) * F q +
        PowerSeries.C q ^ 2 * PowerSeries.X ^ 2 * F q) =
      PowerSeries.C q * (1 + PowerSeries.C q) * F q := by
    have hSG_u : S * (PowerSeries.X * derivative (F q) - PowerSeries.C q * F q) =
        -PowerSeries.C q * C_s * F q := hS_Gq
    have hdiff_u : S * derivative G_q +
        (PowerSeries.X * derivative (F q) - PowerSeries.C q * F q) * derivative S =
        PowerSeries.C q * PowerSeries.X * S * F q - PowerSeries.C q * C_s * derivative (F q) :=
      hdiff
    have hXDS_mul :
        S * (PowerSeries.X * derivative (F q) - PowerSeries.C q * F q) *
            (PowerSeries.X * derivative S) =
          S * (PowerSeries.X * derivative (F q) - PowerSeries.C q * F q) * (C_s - S) :=
      congrArg _ hX_DS
    linear_combination
      PowerSeries.X * S * hdiff_u - hXDS_mul - PowerSeries.X * S ^ 2 * hDGq -
        (PowerSeries.C q * S + (1 + PowerSeries.C q) * C_s) * hSG_u +
        PowerSeries.C q * (1 + PowerSeries.C q) * F q * hpyth
  have hS2_F2 : S ^ 2 * F 2 = 1 := by
    dsimp [S, F]; rw [← PowerSeries.subst_pow hX2, ← PowerSeries.subst_mul hX2,
      show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, sincEvenSeries_pow_mul_genCosecantSeries_nat 2,
      PowerSeries.subst_one]
  have hFq_F2 : F q * F 2 = F (q + 2) := by
    dsimp [F]; rw [← PowerSeries.subst_mul hX2, ← genCosecantSeries_add]
  linear_combination
    F 2 * hS2_ode + PowerSeries.C q * (1 + PowerSeries.C q) * hFq_F2 -
      (PowerSeries.X ^ 2 * derivative (derivative (F q)) -
        2 * PowerSeries.C q * PowerSeries.X * derivative (F q) +
        PowerSeries.C q * (1 + PowerSeries.C q) * F q +
        PowerSeries.C q ^ 2 * PowerSeries.X ^ 2 * F q) * hS2_F2

/-- Fundamental second-order shift recurrence in $\rho$ for the generalized cosecant numbers over
any commutative $\mathbb{Q}$-algebra $R$:
$$\rho (\rho + 1)\, c_{\rho + 2, k + 1} =
  (2k + 2 - \rho)(2k + 1 - \rho)\, c_{\rho, k + 1} + \rho^2\, c_{\rho, k}.$$ -/
theorem genCosecant_add_two_recurrence {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) (k : ℕ) :
    ρ * (ρ + 1) * genCosecant (ρ + 2) (k + 1) =
      (2 * (k : R) + 2 - ρ) * (2 * (k : R) + 1 - ρ) * genCosecant ρ (k + 1) +
        ρ ^ 2 * genCosecant ρ k := by
  have hrat : ∀ q : ℚ,
      q * (q + 1) * genCosecant (q + 2) (k + 1) =
        (2 * (k : ℚ) + 2 - q) * (2 * (k : ℚ) + 1 - q) * genCosecant q (k + 1) +
          q ^ 2 * genCosecant q k := fun q ↦ by
    have hode := congrArg (coeff (2 * (k + 1))) (genCosecantSubstSq_second_order_ode q)
    have h2 : (2 : ℕ) ≠ 0 := by decide
    let F : ℚ → PowerSeries ℚ := fun r ↦ (genCosecantSeries r).subst (PowerSeries.X ^ 2)
    have hcoeff_F : ∀ (r : ℚ) (m : ℕ), coeff (2 * m) (F r) = genCosecant r m := fun r m ↦ by
      dsimp [F]; rw [PowerSeries.coeff_subst_X_pow h2]
      simp [Nat.mul_div_right _ (by decide : 0 < 2)]
    have hX2_D2 : coeff (2 * (k + 1)) (PowerSeries.X ^ 2 * derivative (derivative (F q))) =
        (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) * genCosecant q (k + 1) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, mul_comm (PowerSeries.X ^ 2),
        PowerSeries.coeff_mul_X_pow, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
        show 2 * k + 1 + 1 = 2 * (k + 1) by ring, hcoeff_F]; push_cast; ring
    have hX_D1 : coeff (2 * (k + 1)) (2 * PowerSeries.C q * PowerSeries.X * derivative (F q)) =
        2 * q * (2 * (k : ℚ) + 2) * genCosecant q (k + 1) := by
      have hrw : 2 * PowerSeries.C q * PowerSeries.X * derivative (F q) =
          PowerSeries.C (2 * q) * (PowerSeries.X * derivative (F q)) := by
        rw [map_mul, map_ofNat]; ring
      rw [hrw, PowerSeries.coeff_C_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        show 2 * k + 1 + 1 = 2 * (k + 1) by ring, hcoeff_F]; push_cast; ring
    have hF_term : ∀ r : ℚ, coeff (2 * (k + 1)) (PowerSeries.C q * (1 + PowerSeries.C q) * F r) =
        q * (1 + q) * genCosecant r (k + 1) := fun r ↦ by
      rw [show PowerSeries.C q * (1 + PowerSeries.C q) = PowerSeries.C (q * (1 + q)) by simp,
        PowerSeries.coeff_C_mul, hcoeff_F]
    have hX2_F : coeff (2 * (k + 1)) (PowerSeries.C q ^ 2 * PowerSeries.X ^ 2 * F q) =
        q ^ 2 * genCosecant q k := by
      have hrw : PowerSeries.C q ^ 2 * PowerSeries.X ^ 2 * F q =
          PowerSeries.C (q ^ 2) * (F q * PowerSeries.X ^ 2) := by rw [map_pow]; ring
      rw [hrw, PowerSeries.coeff_C_mul, show 2 * (k + 1) = 2 * k + 2 by ring,
        PowerSeries.coeff_mul_X_pow, hcoeff_F]
    change coeff (2 * (k + 1))
        (PowerSeries.X ^ 2 * derivative (derivative (F q)) -
          2 * PowerSeries.C q * PowerSeries.X * derivative (F q) +
          PowerSeries.C q * (1 + PowerSeries.C q) * F q +
          PowerSeries.C q ^ 2 * PowerSeries.X ^ 2 * F q) =
      coeff (2 * (k + 1)) (PowerSeries.C q * (1 + PowerSeries.C q) * F (q + 2)) at hode
    rw [map_add, map_add, map_sub, hX2_D2, hX_D1, hF_term q, hX2_F, hF_term (q + 2)] at hode
    linear_combination -hode
  let P_lhs : Polynomial ℚ :=
    Polynomial.X * (Polynomial.X + 1) * (genCosecantPoly (k + 1)).comp (Polynomial.X + 2)
  let P_rhs : Polynomial ℚ :=
    (2 * (k : Polynomial ℚ) + 2 - Polynomial.X) *
        (2 * (k : Polynomial ℚ) + 1 - Polynomial.X) * genCosecantPoly (k + 1) +
      Polynomial.X ^ 2 * genCosecantPoly k
  have hP : P_lhs = P_rhs := rat_poly_eq_of_eval_eq P_lhs P_rhs fun q ↦ by
    have hq := hrat q; simp only [genCosecant_rat] at hq
    simpa [P_lhs, P_rhs, Polynomial.eval_comp] using hq
  simpa only [P_lhs, P_rhs, genCosecant_def, Polynomial.aeval_comp, map_add, map_sub, map_mul,
    map_pow, map_one, map_ofNat, map_natCast, Polynomial.aeval_X] using
    congrArg (Polynomial.aeval ρ) hP

/-! ### 6. Classical Cosecant Numbers, Concrete Values, and the $\rho = -1$ Identity -/

/-- Classical cosecant numbers $c_k = c_{1, k} \in \mathbb{Q}$, coefficients of
$z \csc z = \sum_{k=0}^{\infty} c_k z^{2k}$. -/
noncomputable def cosecantNumber (k : ℕ) : ℚ := genCosecant (1 : ℚ) k

/-- Definitional unfolding of `cosecantNumber`. -/
theorem cosecantNumber_def (k : ℕ) : cosecantNumber k = genCosecant (1 : ℚ) k := rfl

/-- At $\rho = 1$ in any commutative $\mathbb{Q}$-algebra $R$, `genCosecant 1 k` is the image of
`cosecantNumber k`. -/
theorem genCosecant_one {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    genCosecant (1 : R) k = algebraMap ℚ R (cosecantNumber k) := by
  rw [cosecantNumber_def, map_genCosecant (algebraMap ℚ R) 1 k, map_one]

/-- Partition-multiplicity formula for the classical cosecant numbers $c_k$. -/
theorem cosecantNumber_eq_sum_partitionMult (k : ℕ) :
    cosecantNumber k =
      (-1 : ℚ) ^ k * ∑ m ∈ partitionMultFinset k,
        (-1 : ℚ) ^ partitionLength m * ((partitionLength m).factorial : ℚ) *
          ∏ i : Fin k, (1 / ((2 * (i.1 + 1) + 1).factorial : ℚ)) ^ m i *
            (1 / ((m i).factorial : ℚ)) := by
  rw [cosecantNumber_def, genCosecant_eq_sum_partitionMult]; simp [ascPochhammer_eval_one]

/-- Partition formula for the classical cosecant numbers $c_k$ indexed by `Nat.Partition k`. -/
theorem cosecantNumber_eq_sum_partition (k : ℕ) :
    cosecantNumber k =
      (-1 : ℚ) ^ k * ∑ p : Nat.Partition k,
        (-1 : ℚ) ^ p.parts.card * (p.parts.card.factorial : ℚ) *
          ∏ i : Fin k,
            (1 / ((2 * (i.1 + 1) + 1).factorial : ℚ)) ^ (p.parts.count (i.1 + 1)) *
              (1 / (((p.parts.count (i.1 + 1)).factorial : ℚ))) := by
  rw [cosecantNumber_def, genCosecant_eq_sum_partition]; simp [ascPochhammer_eval_one]

private lemma sum_sinc_mul_cosecantNumber_succ (n : ℕ) :
    ∑ j ∈ Finset.range (n + 2),
      ((-1 : ℚ) ^ j / ((2 * j + 1).factorial : ℚ)) * cosecantNumber (n + 1 - j) = 0 := by
  have h := congrArg (coeff (n + 1)) (sincEvenSeries_mul_genCosecantSeries_one (R := ℚ))
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n)] at h
  simpa [cosecantNumber_def] using h

/-- Concrete evaluation $c_0 = 1$. -/
@[simp]
theorem cosecantNumber_zero : cosecantNumber 0 = 1 := genCosecant_zero_right (1 : ℚ)

/-- Concrete evaluation $c_1 = 1 / 6$. -/
theorem cosecantNumber_one : cosecantNumber 1 = 1 / 6 := by
  have h := sum_sinc_mul_cosecantNumber_succ 0
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num [Nat.factorial] at h; linarith

/-- Concrete evaluation $c_2 = 7 / 360$. -/
theorem cosecantNumber_two : cosecantNumber 2 = 7 / 360 := by
  have h := sum_sinc_mul_cosecantNumber_succ 1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num [Nat.factorial] at h; rw [cosecantNumber_one] at h; linarith

/-- Concrete evaluation $c_3 = \frac{31}{3 \cdot 7!}$. -/
theorem cosecantNumber_three : cosecantNumber 3 = 31 / (3 * (Nat.factorial 7 : ℚ)) := by
  have h := sum_sinc_mul_cosecantNumber_succ 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  norm_num [Nat.factorial] at h ⊢
  rw [cosecantNumber_one, cosecantNumber_two] at h; linarith

/-- Reduced fraction form $c_3 = 31 / 15120$. -/
theorem cosecantNumber_three_eq : cosecantNumber 3 = 31 / 15120 := by
  rw [cosecantNumber_three]; norm_num [Nat.factorial]

/-- Concrete evaluation $c_4 = 127 / 604800$. -/
theorem cosecantNumber_four : cosecantNumber 4 = 127 / 604800 := by
  have h := sum_sinc_mul_cosecantNumber_succ 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num [Nat.factorial] at h
  rw [cosecantNumber_one, cosecantNumber_two, cosecantNumber_three_eq] at h
  linarith

/-- Witness for the introductory example discrepancy: $c_4 \ne 31 / (3 \cdot 7!)$. -/
theorem cosecantNumber_four_ne_paper_example :
    cosecantNumber 4 ≠ 31 / (3 * (Nat.factorial 7 : ℚ)) := by
  rw [cosecantNumber_four]; norm_num [Nat.factorial]

/-- Specialization of `genCosecant` at $\rho = -1$: $c_{-1, k} = \frac{(-1)^k}{(2k + 1)!}$. -/
theorem genCosecant_neg_one {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    genCosecant (-1 : R) k = (-1 : R) ^ k * algebraMap ℚ R (1 / ((2 * k + 1).factorial : ℚ)) := by
  have h := congrArg (coeff k) (genCosecantSeries_neg_one (R := R))
  rw [coeff_genCosecantSeries, coeff_sincEvenSeries, div_eq_mul_inv, ← one_div, map_mul,
    map_pow, map_neg, map_one] at h
  exact h

/-- Reciprocal odd-factorial partition identity at $\rho = -1$:
$\sum_{m \in \mathrm{partitionMultFinset}(k)} (-1)^{N_k} (-1)_{N_k}
  \prod_{i=1}^{k} \bigl(\frac{1}{(2i + 1)!}\bigr)^{m_i} \frac{1}{m_i!} = \frac{1}{(2k + 1)!}$. -/
theorem sum_partitionMult_neg_one (k : ℕ) :
    ∑ m ∈ partitionMultFinset k,
      (-1 : ℚ) ^ partitionLength m * (ascPochhammer ℚ (partitionLength m)).eval (-1) *
        ∏ i : Fin k, (1 / ((2 * (i.1 + 1) + 1).factorial : ℚ)) ^ m i *
          (1 / ((m i).factorial : ℚ)) =
      1 / ((2 * k + 1).factorial : ℚ) := by
  have h1 := genCosecant_neg_one (R := ℚ) k
  rw [genCosecant_eq_sum_partitionMult] at h1
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
  have hinv : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = (-1 : ℚ) ^ k * ((-1 : ℚ) ^ k * _) := by rw [← mul_assoc, hinv, one_mul]
    _ = (-1 : ℚ) ^ k * ((-1 : ℚ) ^ k * (1 / ((2 * k + 1).factorial : ℚ))) := by rw [h1]
    _ = 1 / ((2 * k + 1).factorial : ℚ) := by rw [← mul_assoc, hinv, one_mul]

/-! ### 7. Generalized Secant Numbers and BRCP `DS[6]` Expansion -/

/-- The $k$-th generalized secant polynomial $d_{X, k} \in \mathbb{Q}[X]$ with part weights
$\frac{1}{(2i)!}$ and rising Pochhammer factors $(X)_{N_k}$. -/
noncomputable def genSecantPoly (k : ℕ) : Polynomial ℚ :=
  Polynomial.C ((-1 : ℚ) ^ k) *
    ∑ m ∈ partitionMultFinset k,
      Polynomial.C ((-1 : ℚ) ^ partitionLength m *
        ∏ i : Fin k, (1 / ((2 * (i.1 + 1)).factorial : ℚ)) ^ m i * (1 / ((m i).factorial : ℚ))) *
      ascPochhammer ℚ (partitionLength m)

/-- Definitional unfolding of `genSecantPoly`. -/
theorem genSecantPoly_def (k : ℕ) :
    genSecantPoly k =
      Polynomial.C ((-1 : ℚ) ^ k) *
        ∑ m ∈ partitionMultFinset k,
          Polynomial.C ((-1 : ℚ) ^ partitionLength m *
            ∏ i : Fin k,
              (1 / ((2 * (i.1 + 1)).factorial : ℚ)) ^ m i * (1 / ((m i).factorial : ℚ))) *
          ascPochhammer ℚ (partitionLength m) := rfl

/-- Generalized secant number $d_{\rho, k} \in R$ over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def genSecant {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) (k : ℕ) : R :=
  Polynomial.aeval ρ (genSecantPoly k)

/-- Definitional unfolding of `genSecant`. -/
theorem genSecant_def {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) (k : ℕ) :
    genSecant ρ k = Polynomial.aeval ρ (genSecantPoly k) := rfl

/-- Formal generating series $\sum_{k=0}^{\infty} d_{\rho, k} X^k \in R\llbracket X \rrbracket$,
representing $\sec^{\rho}(\sqrt{X})$. -/
noncomputable def genSecantSeries {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) :
    PowerSeries R := PowerSeries.mk (genSecant ρ)

/-- Definitional unfolding of `genSecantSeries`. -/
theorem genSecantSeries_def {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) :
    genSecantSeries ρ = PowerSeries.mk (genSecant ρ) := rfl

/-- Coefficient of $X^k$ in `genSecantSeries ρ` equals `genSecant ρ k`. -/
@[simp, grind =]
theorem coeff_genSecantSeries {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) (k : ℕ) :
    coeff k (genSecantSeries ρ) = genSecant ρ k := PowerSeries.coeff_mk _ _

private lemma genSecantPoly_zero : genSecantPoly 0 = 1 :=
  partitionPochhammerPoly_zero fun i ↦ 1 / ((2 * i).factorial : ℚ)

/-- Zeroth generalized secant number $d_{\rho, 0} = 1$ for all $\rho$. -/
@[simp]
theorem genSecant_zero_right {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) :
    genSecant ρ 0 = 1 := by simp [genSecant_def, genSecantPoly_zero]

/-- Constant term of `genSecantSeries ρ` equals $1$. -/
@[simp]
theorem constantCoeff_genSecantSeries {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) :
    constantCoeff (genSecantSeries ρ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_genSecantSeries,
    genSecant_zero_right]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `genSecant`. -/
theorem map_genSecant {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (ρ : R) (k : ℕ) : f (genSecant ρ k) = genSecant (f ρ) k :=
  map_aeval_rat_poly f (genSecantPoly k) ρ

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `genSecantSeries`. -/
theorem map_genSecantSeries {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (ρ : R) : PowerSeries.map f (genSecantSeries ρ) = genSecantSeries (f ρ) := by
  ext k; simp [map_genSecant]

/-- Partition-multiplicity formula for the generalized secant numbers $d_{\rho, k}$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem genSecant_eq_sum_partitionMult {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) (k : ℕ) :
    genSecant ρ k =
      (-1 : R) ^ k * ∑ m ∈ partitionMultFinset k,
        (-1 : R) ^ partitionLength m * (ascPochhammer R (partitionLength m)).eval ρ *
          ∏ i : Fin k, (algebraMap ℚ R (1 / ((2 * (i.1 + 1)).factorial : ℚ))) ^ m i *
            algebraMap ℚ R (1 / ((m i).factorial : ℚ)) :=
  aeval_partitionPochhammerPoly (fun i ↦ 1 / ((2 * i).factorial : ℚ)) ρ k

/-- Partition formula for $d_{\rho, k}$ indexed directly by `p : Nat.Partition k`. -/
theorem genSecant_eq_sum_partition {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) (k : ℕ) :
    genSecant ρ k =
      (-1 : R) ^ k * ∑ p : Nat.Partition k,
        (-1 : R) ^ p.parts.card * (ascPochhammer R p.parts.card).eval ρ *
          ∏ i : Fin k,
            (algebraMap ℚ R (1 / ((2 * (i.1 + 1)).factorial : ℚ))) ^
                (p.parts.count (i.1 + 1)) *
              algebraMap ℚ R (1 / (((p.parts.count (i.1 + 1)).factorial : ℚ))) := by
  rw [genSecant_eq_sum_partitionMult, ← Finset.sum_coe_sort (partitionMultFinset k)]
  congr 1; exact (Fintype.sum_equiv (partitionMultEquiv k) _ _ fun p ↦ by simp).symm

/-- Formal binomial-series composition for `genSecantSeries` over $\mathbb{Q}$:
$\sum_{k=0}^{\infty} d_{q, k} X^k = (1 + (\cos(\sqrt{X}) - 1))^{-q}$. -/
theorem genSecantSeries_eq_subst_binomial (q : ℚ) :
    genSecantSeries q = (PowerSeries.binomialSeries ℚ (-q)).subst (cosEvenSeries ℚ - 1) := by
  ext k; rw [coeff_genSecantSeries, genSecant_def]; symm
  exact coeff_subst_binomial_eq_partitionPochhammerPoly
    (fun i ↦ 1 / ((2 * i).factorial : ℚ)) (cosEvenSeries ℚ - 1)
    (constantCoeff_cosEvenSeries_sub_one ℚ)
    (fun i ↦ by
      rw [map_sub, coeff_cosEvenSeries, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero i), sub_zero]; simp [div_eq_mul_inv]) q k

/-- Integer-power reciprocal identity `(cosEvenSeries R) ^ n * genSecantSeries n = 1` over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem cosEvenSeries_pow_mul_genSecantSeries_nat {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    cosEvenSeries R ^ n * genSecantSeries (n : R) = 1 := by
  have hrat : cosEvenSeries ℚ ^ n * genSecantSeries (n : ℚ) = 1 := by
    have hsub : HasSubst (cosEvenSeries ℚ - 1) := hasSubst_cosEvenSeries_sub_one ℚ
    have hcos_pow : cosEvenSeries ℚ ^ n =
        (PowerSeries.binomialSeries ℚ (n : ℚ)).subst (cosEvenSeries ℚ - 1) := by
      rw [PowerSeries.binomialSeries_nat, PowerSeries.subst_pow hsub, PowerSeries.subst_add hsub,
        PowerSeries.subst_one, PowerSeries.subst_X hsub]; ring
    rw [hcos_pow, genSecantSeries_eq_subst_binomial, ← PowerSeries.subst_mul hsub,
      ← PowerSeries.binomialSeries_add, add_neg_cancel, PowerSeries.binomialSeries_zero,
      PowerSeries.subst_one]
  simpa [map_pow, map_cosEvenSeries, map_genSecantSeries] using
    congrArg (PowerSeries.map (algebraMap ℚ R)) hrat

/-- Specializing `brcpPartitionSum` to inner weights $p_i = (-1)^{i + 1} / (2i + 1)!$, outer
binomial weights $q_N = (\rho)_N / N!$, and $a = 1$ yields `genCosecant ρ k`. -/
theorem brcpPartitionSum_eq_genCosecant {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) (k : ℕ) :
    brcpPartitionSum k
        (fun i ↦ (-1 : R) ^ (i + 1) * algebraMap ℚ R (1 / ((2 * i + 1).factorial : ℚ)))
        (fun N ↦ (ascPochhammer R N).eval ρ * algebraMap ℚ R (1 / (N.factorial : ℚ)))
        (1 : R) = genCosecant ρ k :=
  brcp_eq_aeval_partitionPochhammerPoly (fun i ↦ 1 / ((2 * i + 1).factorial : ℚ)) ρ k

/-- Specializing `brcpPartitionSum` to inner weights $p_i = (-1)^{i + 1} / (2i)!$, outer binomial
weights $q_N = (\rho)_N / N!$, and $a = 1$ yields `genSecant ρ k`. -/
theorem brcpPartitionSum_eq_genSecant {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) (k : ℕ) :
    brcpPartitionSum k
        (fun i ↦ (-1 : R) ^ (i + 1) * algebraMap ℚ R (1 / ((2 * i).factorial : ℚ)))
        (fun N ↦ (ascPochhammer R N).eval ρ * algebraMap ℚ R (1 / (N.factorial : ℚ)))
        (1 : R) = genSecant ρ k :=
  brcp_eq_aeval_partitionPochhammerPoly (fun i ↦ 1 / ((2 * i).factorial : ℚ)) ρ k

private lemma eq_vec6_iff (m : Fin 6 → ℕ) (c₀ c₁ c₂ c₃ c₄ c₅ : ℕ) :
    m = ![c₀, c₁, c₂, c₃, c₄, c₅] ↔
      m 0 = c₀ ∧ m 1 = c₁ ∧ m 2 = c₂ ∧ m 3 = c₃ ∧ m 4 = c₄ ∧ m 5 = c₅ :=
  ⟨by rintro rfl; simp, fun ⟨h0, h1, h2, h3, h4, h5⟩ ↦ by ext i; fin_cases i <;> assumption⟩

/-- Table 1 enumeration of all $11$ partition multiplicity tuples summing to $6$. -/
theorem partitionMultFinset_six :
    partitionMultFinset 6 =
      {![0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 1, 0], ![2, 0, 0, 1, 0, 0], ![3, 0, 1, 0, 0, 0],
        ![4, 1, 0, 0, 0, 0], ![6, 0, 0, 0, 0, 0], ![2, 2, 0, 0, 0, 0], ![1, 1, 1, 0, 0, 0],
        ![0, 1, 0, 1, 0, 0], ![0, 3, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0]} := by
  ext m
  simp only [mem_partitionMultFinset_iff_sum, Fin.sum_univ_six, Fin.isValue, Fin.val_zero,
    Fin.val_one, Fin.val_two, Finset.mem_insert, Finset.mem_singleton, eq_vec6_iff]
  change 1 * m 0 + 2 * m 1 + 3 * m 2 + (3 + 1) * m 3 + (4 + 1) * m 4 + (5 + 1) * m 5 = 6 ↔ _
  constructor
  · intro h
    match h5 : m 5 with
    | 0 =>
      match h4 : m 4 with
      | 0 =>
        match h3 : m 3 with
        | 0 =>
          match h2 : m 2 with
          | 0 =>
            match h1 : m 1 with
            | 0 => simp [show m 0 = 6 by omega]
            | 1 => simp [show m 0 = 4 by omega]
            | 2 => simp [show m 0 = 2 by omega]
            | 3 => simp [show m 0 = 0 by omega]
            | _ + 4 => omega
          | 1 =>
            match h1 : m 1 with
            | 0 => simp [show m 0 = 3 by omega]
            | 1 => simp [show m 0 = 1 by omega]
            | _ + 2 => omega
          | 2 => have h0 : m 0 = 0 ∧ m 1 = 0 := by omega
                 simp [h0.1, h0.2]
          | _ + 3 => omega
        | 1 =>
          match h1 : m 1 with
          | 0 => have h0 : m 0 = 2 ∧ m 2 = 0 := by omega
                 simp [h0.1, h0.2]
          | 1 => have h0 : m 0 = 0 ∧ m 2 = 0 := by omega
                 simp [h0.1, h0.2]
          | _ + 2 => omega
        | _ + 2 => omega
      | 1 => have h0 : m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 := by omega
             simp [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
      | _ + 2 => omega
    | 1 => have h0 : m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 ∧ m 4 = 0 := by omega
           simp [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2]
    | _ + 2 => omega
  · rintro (h | h | h | h | h | h | h | h | h | h | h) <;>
      rcases h with ⟨h0, h1, h2, h3, h4, h5⟩ <;> omega

/-- There are exactly $p(6) = 11$ partition multiplicity tuples of $6$ (Table 1). -/
theorem card_partitionMultFinset_six : (partitionMultFinset 6).card = 11 := by
  rw [partitionMultFinset_six]
  decide

/-- Table 1 multinomial example (lines 177–179 of `main.tex`): the partition $\{2, 1, 1, 1, 1\}$
has multiplicity tuple $(4, 1, 0, 0, 0, 0)$, length $N_6 = 5$, and multinomial factor
$5! / (4! \cdot 1!) = 5$. -/
theorem multinomial_partition_six_example :
    partitionLength (![4, 1, 0, 0, 0, 0] : Fin 6 → ℕ) = 5 ∧
      Nat.multinomial Finset.univ (![4, 1, 0, 0, 0, 0] : Fin 6 → ℕ) = 5 := by
  constructor
  · simp [partitionLength_def, Fin.sum_univ_six]
  · decide

/-- Explicit 11-partition symbolic BRCP expansion `DS[6]` at order $k = 6$ over any commutative
semiring $R$. -/
theorem brcpPartitionSum_six {R : Type*} [CommSemiring R] (p q : ℕ → R) (a : R) :
    brcpPartitionSum 6 p q a =
      p 6 * q 1 * a + 2 * p 1 * p 5 * q 2 * a ^ 2 + 3 * p 1 ^ 2 * p 4 * q 3 * a ^ 3 +
        4 * p 1 ^ 3 * p 3 * q 4 * a ^ 4 + 5 * p 1 ^ 4 * p 2 * q 5 * a ^ 5 +
        p 1 ^ 6 * q 6 * a ^ 6 + 6 * p 1 ^ 2 * p 2 ^ 2 * q 4 * a ^ 4 +
        6 * p 1 * p 2 * p 3 * q 3 * a ^ 3 + 2 * p 2 * p 4 * q 2 * a ^ 2 +
        p 2 ^ 3 * q 3 * a ^ 3 + p 3 ^ 2 * q 2 * a ^ 2 := by
  rw [brcpPartitionSum_def, partitionMultFinset_six]
  have hm1 : Nat.multinomial Finset.univ (![0, 0, 0, 0, 0, 1] : Fin 6 → ℕ) = 1 := by decide
  have hm2 : Nat.multinomial Finset.univ (![1, 0, 0, 0, 1, 0] : Fin 6 → ℕ) = 2 := by decide
  have hm3 : Nat.multinomial Finset.univ (![2, 0, 0, 1, 0, 0] : Fin 6 → ℕ) = 3 := by decide
  have hm4 : Nat.multinomial Finset.univ (![3, 0, 1, 0, 0, 0] : Fin 6 → ℕ) = 4 := by decide
  have hm5 : Nat.multinomial Finset.univ (![4, 1, 0, 0, 0, 0] : Fin 6 → ℕ) = 5 := by decide
  have hm6 : Nat.multinomial Finset.univ (![6, 0, 0, 0, 0, 0] : Fin 6 → ℕ) = 1 := by decide
  have hm7 : Nat.multinomial Finset.univ (![2, 2, 0, 0, 0, 0] : Fin 6 → ℕ) = 6 := by decide
  have hm8 : Nat.multinomial Finset.univ (![1, 1, 1, 0, 0, 0] : Fin 6 → ℕ) = 6 := by decide
  have hm9 : Nat.multinomial Finset.univ (![0, 1, 0, 1, 0, 0] : Fin 6 → ℕ) = 2 := by decide
  have hm10 : Nat.multinomial Finset.univ (![0, 3, 0, 0, 0, 0] : Fin 6 → ℕ) = 1 := by decide
  have hm11 : Nat.multinomial Finset.univ (![0, 0, 2, 0, 0, 0] : Fin 6 → ℕ) = 1 := by decide
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, partitionLength_def,
    Fin.sum_univ_six, Fin.prod_univ_six, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Nat.cast_one, Nat.cast_ofNat]
  change (1 : R) * q 1 * a ^ 1 * (p 1 ^ 0 * p 2 ^ 0 * p 3 ^ 0 * p 4 ^ 0 * p 5 ^ 0 * p 6 ^ 1) +
    ((2 : R) * q 2 * a ^ 2 * (p 1 ^ 1 * p 2 ^ 0 * p 3 ^ 0 * p 4 ^ 0 * p 5 ^ 1 * p 6 ^ 0) +
    ((3 : R) * q 3 * a ^ 3 * (p 1 ^ 2 * p 2 ^ 0 * p 3 ^ 0 * p 4 ^ 1 * p 5 ^ 0 * p 6 ^ 0) +
    ((4 : R) * q 4 * a ^ 4 * (p 1 ^ 3 * p 2 ^ 0 * p 3 ^ 1 * p 4 ^ 0 * p 5 ^ 0 * p 6 ^ 0) +
    ((5 : R) * q 5 * a ^ 5 * (p 1 ^ 4 * p 2 ^ 1 * p 3 ^ 0 * p 4 ^ 0 * p 5 ^ 0 * p 6 ^ 0) +
    ((1 : R) * q 6 * a ^ 6 * (p 1 ^ 6 * p 2 ^ 0 * p 3 ^ 0 * p 4 ^ 0 * p 5 ^ 0 * p 6 ^ 0) +
    ((6 : R) * q 4 * a ^ 4 * (p 1 ^ 2 * p 2 ^ 2 * p 3 ^ 0 * p 4 ^ 0 * p 5 ^ 0 * p 6 ^ 0) +
    ((6 : R) * q 3 * a ^ 3 * (p 1 ^ 1 * p 2 ^ 1 * p 3 ^ 1 * p 4 ^ 0 * p 5 ^ 0 * p 6 ^ 0) +
    ((2 : R) * q 2 * a ^ 2 * (p 1 ^ 0 * p 2 ^ 1 * p 3 ^ 0 * p 4 ^ 1 * p 5 ^ 0 * p 6 ^ 0) +
    ((1 : R) * q 3 * a ^ 3 * (p 1 ^ 0 * p 2 ^ 3 * p 3 ^ 0 * p 4 ^ 0 * p 5 ^ 0 * p 6 ^ 0) +
    (1 : R) * q 2 * a ^ 2 *
      (p 1 ^ 0 * p 2 ^ 0 * p 3 ^ 2 * p 4 ^ 0 * p 5 ^ 0 * p 6 ^ 0)))))))))) = _
  ring

end Papers.arxiv_1702_04090

end
