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
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The Field $\mathbb{F}_4$ and Trace-Orthogonal Basis $\{\omega, \omega^2\}$

Shared finite-field setup $\mathbb{F}_4 = \{0, 1, \omega, \omega^2\}$ (`GaloisField 2 2`) and
its trace-orthogonal basis `basisF4 = {ω, ω^2}` over $\mathbb{F}_2$ used in `Example 5.5` and
`Example 6.6` of `arXiv:1712.02081v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1712_02081.F4`, `Papers.arxiv_1712_02081.card_F4`,
  `Papers.arxiv_1712_02081.omegaF4`, `Papers.arxiv_1712_02081.omegaF4_spec`,
  `Papers.arxiv_1712_02081.omegaF4_sq`, `Papers.arxiv_1712_02081.omegaF4_cube`,
  `Papers.arxiv_1712_02081.omegaF4_add_omegaF4_sq`.
* `Papers.arxiv_1712_02081.basisF4`, `Papers.arxiv_1712_02081.isTraceOrthogonalBasis_basisF4`,
  `Papers.arxiv_1712_02081.basisF4_equivFun_zero`,
  `Papers.arxiv_1712_02081.basisF4_equivFun_omega`,
  `Papers.arxiv_1712_02081.basisF4_equivFun_omega_sq`,
  `Papers.arxiv_1712_02081.basisF4_equivFun_omega_add_one`,
  `Papers.arxiv_1712_02081.basisF4_equivFun_one_add_omega`,
  `Papers.arxiv_1712_02081.basisF4_equivFun_one`.
* `Papers.arxiv_1712_02081.grayMap_basisF4_block`,
  `Papers.arxiv_1712_02081.dualNumber_F4_span_eq`,
  `Papers.arxiv_1712_02081.poly_dualNumber_sub_eq_add`,
  `Papers.arxiv_1712_02081.linearCode_hammingMinDist_eq_sInf`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1712.02081v2`), Examples 5.5
and 6.6 ($\mathbb{F}_4 = \{0, 1, \omega, \omega^2\}$ with $\omega^2 = 1 + \omega$ and TOB
$\{\omega, \omega^2\}$).
-/

public section

namespace Papers.arxiv_1712_02081

open Finset Module Polynomial

/-! ### 1. Finite Field $\mathbb{F}_4$ and Primitive Element $\omega$ -/

section FieldF4Setup

/-- The finite field $\mathbb{F}_4 = \mathrm{GaloisField}\ 2\ 2$. -/
abbrev F4 : Type := GaloisField 2 2

/-- Cardinality `Nat.card F4 = 4`. -/
theorem card_F4 : Nat.card F4 = 4 := by
  simpa using GaloisField.card 2 2 (by decide : (2 : ℕ) ≠ 0)

private lemma exists_omega_F4 : ∃ ω : F4, ω ^ 2 + ω + 1 = 0 := by
  classical
  have _ : Fintype F4 := Fintype.ofFinite F4
  have hcard : Fintype.card F4 = 4 := by rw [← Nat.card_eq_fintype_card, card_F4]
  by_contra hall
  push Not at hall
  have hsub : ∀ x : F4, x ∈ ({0, 1} : Finset F4) := by
    intro x
    have hpow : x ^ 4 = x := by
      simpa [hcard] using FiniteField.pow_card x
    have hfac : x * (x + 1) * (x ^ 2 + x + 1) = 0 := by
      have hid : x * (x + 1) * (x ^ 2 + x + 1) = (x ^ 4 + x) + (2 : F4) * (x ^ 3 + x ^ 2) := by
        ring
      rw [hid, CharTwo.two_eq_zero (R := F4), zero_mul, add_zero, hpow,
        CharTwo.add_self_eq_zero]
    rcases mul_eq_zero.mp hfac with h01 | hquad
    · rcases mul_eq_zero.mp h01 with rfl | hx1
      · simp
      · have hx_eq : x = 1 := by
          have := congrArg (fun z ↦ z + 1) hx1
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
          exact this
        simp [hx_eq]
    · exact absurd hquad (hall x)
  have hle : Fintype.card F4 ≤ ({0, 1} : Finset F4).card :=
    Finset.card_le_card fun x _ ↦ hsub x
  have h2 : ({0, 1} : Finset F4).card ≤ 2 := Finset.card_le_two
  omega

/-- A primitive element $\omega \in \mathbb{F}_4$ satisfying $\omega^2 + \omega + 1 = 0$. -/
noncomputable def omegaF4 : F4 :=
  Classical.choose exists_omega_F4

/-- Defining quadratic equation $\omega^2 + \omega + 1 = 0$ in `F4`. -/
theorem omegaF4_spec : omegaF4 ^ 2 + omegaF4 + 1 = 0 :=
  Classical.choose_spec exists_omega_F4

/-- In `F4`, $\omega^2 = \omega + 1$. -/
@[simp, grind =]
theorem omegaF4_sq : omegaF4 ^ 2 = omegaF4 + 1 := by
  have h := congrArg (fun z ↦ z + (omegaF4 + 1)) omegaF4_spec
  have hlin : (omegaF4 ^ 2 + omegaF4 + 1) + (omegaF4 + 1) = omegaF4 ^ 2 := by
    calc
      (omegaF4 ^ 2 + omegaF4 + 1) + (omegaF4 + 1)
          = omegaF4 ^ 2 + ((omegaF4 + omegaF4) + (1 + 1)) := by ring
      _ = omegaF4 ^ 2 := by simp [CharTwo.add_self_eq_zero]
  rw [hlin, zero_add] at h
  exact h

/-- In `F4`, $\omega + \omega^2 = 1$. -/
theorem omegaF4_add_omegaF4_sq : omegaF4 + omegaF4 ^ 2 = 1 := by
  rw [omegaF4_sq, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- In `F4`, $\omega^3 = 1$. -/
@[simp, grind =]
theorem omegaF4_cube : omegaF4 ^ 3 = 1 := by
  calc
    omegaF4 ^ 3 = omegaF4 * omegaF4 ^ 2 := by ring
    _ = omegaF4 * (omegaF4 + 1) := by rw [omegaF4_sq]
    _ = omegaF4 ^ 2 + omegaF4 := by ring
    _ = 1 := by rw [add_comm, omegaF4_add_omegaF4_sq]

/-- `ω * ω^2 = 1` in `F4`. -/
theorem omegaF4_mul_sq : omegaF4 * omegaF4 ^ 2 = 1 := by
  rw [← pow_succ', omegaF4_cube]

/-- `ω^2 * ω = 1` in `F4`. -/
theorem omegaF4_sq_mul : omegaF4 ^ 2 * omegaF4 = 1 := by
  rw [mul_comm, omegaF4_mul_sq]

/-- `ω^2 * ω^2 = ω` in `F4`. -/
theorem omegaF4_sq_mul_sq : omegaF4 ^ 2 * omegaF4 ^ 2 = omegaF4 := by
  calc
    omegaF4 ^ 2 * omegaF4 ^ 2 = (omegaF4 ^ 2 * omegaF4) * omegaF4 := by ring
    _ = omegaF4 := by rw [omegaF4_sq_mul, one_mul]

/-- `ω * ω = ω + 1` in `F4`. -/
theorem omegaF4_mul_self : omegaF4 * omegaF4 = omegaF4 + 1 := by
  rw [← sq, omegaF4_sq]

/-- `ω * (ω + 1) = 1` in `F4`. -/
theorem omegaF4_mul_add_one : omegaF4 * (omegaF4 + 1) = 1 := by
  rw [← omegaF4_sq, omegaF4_mul_sq]

/-- `(ω + 1) * ω = 1` in `F4`. -/
theorem add_one_mul_omegaF4 : (omegaF4 + 1) * omegaF4 = 1 := by
  rw [mul_comm, omegaF4_mul_add_one]

/-- `(ω + 1) * (ω + 1) = ω` in `F4`. -/
theorem add_one_mul_self_F4 : (omegaF4 + 1) * (omegaF4 + 1) = omegaF4 := by
  rw [← omegaF4_sq, omegaF4_sq_mul_sq]

/-- `ω ≠ 0` in `F4`. -/
theorem omegaF4_ne_zero : omegaF4 ≠ 0 := by
  intro h0
  have h := omegaF4_cube
  rw [h0, zero_pow (by decide : 3 ≠ 0)] at h
  exact zero_ne_one h

/-- `ω^2 ≠ 0` in `F4`. -/
theorem omegaF4_sq_ne_zero : omegaF4 ^ 2 ≠ 0 :=
  pow_ne_zero 2 omegaF4_ne_zero

end FieldF4Setup

/-! ### 2. Trace-Orthogonal Basis $\{\omega, \omega^2\}$ and Gray Map Coordinates -/

section TraceOrthogonalBasisF4

private lemma basisF4_linearIndependent :
    LinearIndependent (ZMod 2) (![omegaF4, omegaF4 ^ 2] : Fin 2 → F4) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hz : ∀ a b : ZMod 2, a • omegaF4 + b • omegaF4 ^ 2 = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact ⟨rfl, rfl⟩
    · change (0 : ZMod 2) • omegaF4 + (1 : ZMod 2) • omegaF4 ^ 2 = 0 at hab
      rw [zero_smul, zero_add, one_smul] at hab
      exact absurd hab omegaF4_sq_ne_zero
    · change (1 : ZMod 2) • omegaF4 + (0 : ZMod 2) • omegaF4 ^ 2 = 0 at hab
      rw [one_smul, zero_smul, add_zero] at hab
      exact absurd hab omegaF4_ne_zero
    · change (1 : ZMod 2) • omegaF4 + (1 : ZMod 2) • omegaF4 ^ 2 = 0 at hab
      rw [one_smul, one_smul, omegaF4_add_omegaF4_sq] at hab
      exact absurd hab one_ne_zero
  obtain ⟨h0, h1⟩ := hz (g 0) (g 1) hg
  intro i; fin_cases i
  · exact h0
  · exact h1

private lemma basisF4_span_top :
    ⊤ ≤ Submodule.span (ZMod 2) (Set.range (![omegaF4, omegaF4 ^ 2] : Fin 2 → F4)) := by
  have hfin : Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (![omegaF4, omegaF4 ^ 2] : Fin 2 → F4))) = Module.finrank (ZMod 2) F4 := by
    rw [finrank_span_eq_card basisF4_linearIndependent, Fintype.card_fin,
      GaloisField.finrank (p := 2) (by decide : (2 : ℕ) ≠ 0)]
  exact (Submodule.eq_top_of_finrank_eq hfin).ge

/-- The trace-orthogonal basis `B = {ω, ω^2}` of `F4` over `ZMod 2`. -/
noncomputable def basisF4 : Module.Basis (Fin 2) (ZMod 2) F4 :=
  Module.Basis.mk basisF4_linearIndependent basisF4_span_top

@[simp]
theorem basisF4_zero : basisF4 0 = omegaF4 := by simp [basisF4]

@[simp]
theorem basisF4_one : basisF4 1 = omegaF4 ^ 2 := by simp [basisF4]

private lemma basisF4_repr_omega : basisF4.repr omegaF4 = Finsupp.single 0 1 := by
  rw [← basisF4_zero, Basis.repr_self]

private lemma basisF4_repr_omega_sq : basisF4.repr (omegaF4 ^ 2) = Finsupp.single 1 1 := by
  rw [← basisF4_one, Basis.repr_self]

private lemma basisF4_repr_one :
    basisF4.repr 1 = Finsupp.single 0 1 + Finsupp.single 1 1 := by
  rw [← omegaF4_add_omegaF4_sq, map_add, basisF4_repr_omega, basisF4_repr_omega_sq]

private lemma trace_F4_omega : Algebra.trace (ZMod 2) F4 omegaF4 = 1 := by
  rw [Algebra.trace_eq_matrix_trace basisF4, Algebra.leftMulMatrix_apply]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, LinearMap.toMatrix_apply,
    basisF4_zero, basisF4_one]
  change basisF4.repr (omegaF4 * omegaF4) 0 + basisF4.repr (omegaF4 * omegaF4 ^ 2) 1 = 1
  rw [← sq, omegaF4_mul_sq, basisF4_repr_omega_sq, basisF4_repr_one]
  simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne]

private lemma trace_F4_omega_sq : Algebra.trace (ZMod 2) F4 (omegaF4 ^ 2) = 1 := by
  rw [Algebra.trace_eq_matrix_trace basisF4, Algebra.leftMulMatrix_apply]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, LinearMap.toMatrix_apply,
    basisF4_zero, basisF4_one]
  change basisF4.repr (omegaF4 ^ 2 * omegaF4) 0 + basisF4.repr (omegaF4 ^ 2 * omegaF4 ^ 2) 1 = 1
  rw [omegaF4_sq_mul, omegaF4_sq_mul_sq, basisF4_repr_one, basisF4_repr_omega]
  simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne]

private lemma trace_F4_one : Algebra.trace (ZMod 2) F4 1 = 0 := by
  rw [Algebra.trace_eq_matrix_trace basisF4, Algebra.leftMulMatrix_apply]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, LinearMap.toMatrix_apply,
    basisF4_zero, basisF4_one]
  change basisF4.repr (1 * omegaF4) 0 + basisF4.repr (1 * omegaF4 ^ 2) 1 = 0
  rw [one_mul, one_mul, basisF4_repr_omega, basisF4_repr_omega_sq]
  simp [Finsupp.single_eq_same, CharTwo.add_self_eq_zero]

/-- The basis `basisF4 = {ω, ω^2}` is a trace-orthogonal basis of `F4` over `ZMod 2`. -/
theorem isTraceOrthogonalBasis_basisF4 : IsTraceOrthogonalBasis F4 2 basisF4 := by
  rw [isTraceOrthogonalBasis_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, basisF4_zero, basisF4_one]
  · rw [← sq]; exact trace_F4_omega_sq
  · rw [omegaF4_mul_sq]; exact trace_F4_one
  · rw [omegaF4_sq_mul]; exact trace_F4_one
  · rw [omegaF4_sq_mul_sq]; exact trace_F4_omega

/-- Coordinate vector of `0 : F4` in `basisF4`. -/
theorem basisF4_equivFun_zero : basisF4.equivFun 0 = ![0, 0] := by
  ext j; fin_cases j <;> simp

/-- Coordinate vector of `omegaF4 : F4` in `basisF4`. -/
theorem basisF4_equivFun_omega : basisF4.equivFun omegaF4 = ![1, 0] := by
  ext j; rw [Basis.equivFun_apply, basisF4_repr_omega]
  fin_cases j <;> simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne]

/-- Coordinate vector of `omegaF4 ^ 2 : F4` in `basisF4`. -/
theorem basisF4_equivFun_omega_sq : basisF4.equivFun (omegaF4 ^ 2) = ![0, 1] := by
  ext j; rw [Basis.equivFun_apply, basisF4_repr_omega_sq]
  fin_cases j <;> simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne]

/-- Coordinate vector of `omegaF4 + 1 : F4` in `basisF4`. -/
theorem basisF4_equivFun_omega_add_one : basisF4.equivFun (omegaF4 + 1) = ![0, 1] := by
  rw [← omegaF4_sq, basisF4_equivFun_omega_sq]

/-- Coordinate vector of `1 + omegaF4 : F4` in `basisF4`. -/
theorem basisF4_equivFun_one_add_omega : basisF4.equivFun (1 + omegaF4) = ![0, 1] := by
  rw [add_comm, basisF4_equivFun_omega_add_one]

/-- Coordinate vector of `1 : F4` in `basisF4`. -/
theorem basisF4_equivFun_one : basisF4.equivFun 1 = ![1, 1] := by
  rw [← omegaF4_add_omegaF4_sq, map_add, basisF4_equivFun_omega, basisF4_equivFun_omega_sq]
  ext j; fin_cases j <;> rfl

/-- Block-coordinate evaluation of `grayMap basisF4 n`. -/
theorem grayMap_basisF4_block {n : ℕ} (c : Fin n → DualNumber F4)
    (b : Fin 2) (i : Fin n) (j : Fin 2) :
    grayMap basisF4 n c (blockIndexEquiv 2 n ((b, i), j)) =
      if b = 0 then basisF4.equivFun (c i).snd j
      else basisF4.equivFun ((c i).fst + (c i).snd) j := by
  split_ifs with h
  · rw [h, grayMap_apply_fst_block]
  · have hb1 : b = 1 := by omega
    rw [hb1, grayMap_apply_snd_block]

/-- Decomposition of any element of `DualNumber F4` over the `ZMod 2`-basis
`{1, ω, u, u * ω}`. -/
theorem dualNumber_F4_span_eq (r : DualNumber F4) :
    ∃ a b c d : ZMod 2,
      r = a • (1 : DualNumber F4) + b • TrivSqZeroExt.inl omegaF4 +
        c • DualNumber.eps + d • (DualNumber.eps * TrivSqZeroExt.inl omegaF4) := by
  obtain ⟨c0, c1, hf⟩ : ∃ c0 c1 : ZMod 2, r.fst = c0 • omegaF4 + c1 • omegaF4 ^ 2 := by
    refine ⟨basisF4.equivFun r.fst 0, basisF4.equivFun r.fst 1, ?_⟩
    have hsum := basisF4.sum_equivFun r.fst
    rw [Fin.sum_univ_two, basisF4_zero, basisF4_one] at hsum
    exact hsum.symm
  obtain ⟨d0, d1, hs⟩ : ∃ d0 d1 : ZMod 2, r.snd = d0 • omegaF4 + d1 • omegaF4 ^ 2 := by
    refine ⟨basisF4.equivFun r.snd 0, basisF4.equivFun r.snd 1, ?_⟩
    have hsum := basisF4.sum_equivFun r.snd
    rw [Fin.sum_univ_two, basisF4_zero, basisF4_one] at hsum
    exact hsum.symm
  refine ⟨c1, c0 + c1, d1, d0 + d1, ?_⟩
  ext
  · dsimp only [DualNumber.eps]
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_one,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_mul, hf, omegaF4_sq,
      smul_add, add_smul, smul_zero, zero_mul, add_zero]
    abel
  · dsimp only [DualNumber.eps]
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_one, smul_zero,
      zero_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, mul_zero, add_zero, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul, hs, omegaF4_sq, smul_add,
      add_smul]
    abel

/-- In characteristic `2`, `x + x = 0` in `DualNumber F`. -/
theorem dualNumber_add_self {F : Type*} [Ring F] [CharP F 2] (x : DualNumber F) :
    x + x = 0 := by
  ext <;> simp [CharTwo.add_self_eq_zero]

/-- In characteristic `2`, polynomial subtraction equals addition over `DualNumber F`. -/
theorem poly_dualNumber_sub_eq_add {F : Type*} [CommRing F] [CharP F 2]
    (p q : (DualNumber F)[X]) : p - q = p + q := by
  have hq : -q = q := neg_eq_of_add_eq_zero_right (by
    rw [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
    intro i
    simp [dualNumber_add_self])
  rw [sub_eq_add_neg, hq]

/-- Minimum Hamming distance of a binary linear code equals the infimum of nonzero Hamming
weights. -/
theorem linearCode_hammingMinDist_eq_sInf {N : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin N)) :
    Set.hammingMinDist (C : Set (Fin N → ZMod 2)) =
      sInf {d : ℕ | ∃ v ∈ C, v ≠ 0 ∧ hammingNorm v = d} := by
  rw [Set.hammingMinDist_def]
  congr 1
  ext d
  constructor
  · rintro ⟨v₁, hv₁, v₂, hv₂, hne, rfl⟩
    refine ⟨v₁ - v₂, C.sub_mem hv₁ hv₂, sub_ne_zero.mpr hne, ?_⟩
    rw [hammingDist_eq_hammingNorm]
    simp only [hammingNorm, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, ne_eq, neg_add_eq_sub,
      sub_eq_zero, eq_comm]
  · rintro ⟨v, hv, hne, rfl⟩
    have hneg : hammingNorm (-v) = hammingNorm v := by
      simp only [hammingNorm, Pi.neg_apply, ne_eq, neg_eq_zero]
    exact ⟨v, hv, 0, C.zero_mem, hne, by simp [hammingDist_eq_hammingNorm, hneg]⟩

end TraceOrthogonalBasisF4

end Papers.arxiv_1712_02081
