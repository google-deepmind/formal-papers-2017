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
public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import PaperLib.InformationTheory.Coding.CyclicCode
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Reciprocal Polynomials, Constacyclic Polynomial Codes, and Odd-Length Twist Isomorphism

Foundational polynomial-ring constructions for odd-length $(1 + u)$-constacyclic codes over
$R = \mathbb{F}_{2^m} + u\mathbb{F}_{2^m}$ (`DualNumber F`), formalizing the algebraic
preliminaries of Section 6 of `arXiv:1712.02081v2` under standard Lean axioms:

1. **Reciprocal polynomials (`reciprocalPoly`)**: definition
   $f^*(x) = a_0^{-1} x^{\deg f} f(x^{-1})$ for polynomials with invertible constant term $a_0$,
   monicity, degree preservation, involution $(f^*)^* = f$, multiplicativity $(fg)^* = f^* g^*$,
   and self-reciprocity of $x^n - (1 + u)$.
2. **Polynomial-ideal constacyclic codes (`constacyclicPolyCode`)**: realization of
   $\langle p_1, p_2 \rangle \subseteq R[x]/(x^n - (1 + u))$ as a $(1 + u)$-constacyclic linear code
   over $R$ and correspondence with ideals of $R[x]/(x^n - (1 + u))$.
3. **Odd-length twist isomorphism (`oddTwistAlgEquiv`, `twistMonic`, `oddTwistQuotEquiv`)**:
   the $R$-algebra involution $x \mapsto (1 + u)x$ on $R[x]$ carrying cyclic ideals in
   $R[x]/(x^n - 1)$ to $(1 + u)$-constacyclic ideals in $R[x]/(x^n - (1 + u))$ for odd $n$.

## Main declarations

* `Papers.arxiv_1712_02081.reciprocalPoly`, `Papers.arxiv_1712_02081.reciprocalPoly_def`,
  `Papers.arxiv_1712_02081.reciprocalPoly_monic`,
  `Papers.arxiv_1712_02081.reciprocalPoly_natDegree`,
  `Papers.arxiv_1712_02081.reciprocalPoly_isUnit_coeff_zero`,
  `Papers.arxiv_1712_02081.reciprocalPoly_reciprocalPoly`,
  `Papers.arxiv_1712_02081.reciprocalPoly_mul`,
  `Papers.arxiv_1712_02081.reciprocalPoly_X_pow_sub_onePlusU`.
* `Papers.arxiv_1712_02081.constacyclicPolyCode`,
  `Papers.arxiv_1712_02081.constacyclicPolyCode_def`,
  `Papers.arxiv_1712_02081.mem_constacyclicPolyCode`,
  `Papers.arxiv_1712_02081.isConstacyclicCode_constacyclicPolyCode`.
* `Papers.arxiv_1712_02081.oddTwistAlgEquiv`, `Papers.arxiv_1712_02081.twistMonic`,
  `Papers.arxiv_1712_02081.oddTwistQuotEquiv`,
  `Papers.arxiv_1712_02081.oddTwistQuotEquiv_map_span_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1712.02081v2`), Section 6:
* Reciprocal polynomials $f^*(x) = a_0^{-1} x^{\deg f} f(x^{-1})$ and their basic identities:
  `reciprocalPoly`, `reciprocalPoly_monic`, `reciprocalPoly_natDegree`,
  `reciprocalPoly_reciprocalPoly`, `reciprocalPoly_mul`, `reciprocalPoly_X_pow_sub_onePlusU`.
* Ideal representation of $(1+u)$-constacyclic codes in $R[x]/(x^n - (1+u))$:
  `constacyclicPolyCode`, `isConstacyclicCode_constacyclicPolyCode`, `constacyclic_ideal_of_code`.
* Odd-length ring isomorphism $R[x]/(x^n - 1) \cong R[x]/(x^n - (1 + u))$ via $x \mapsto (1 + u)x$:
  `oddTwistAlgEquiv`, `twistMonic`, `oddTwistQuotEquiv`, `oddTwistQuotEquiv_map_span_two`.
-/

public section

namespace Papers.arxiv_1712_02081

open Polynomial

/-! ### 1. Reciprocal polynomials over commutative rings -/

section ReciprocalPolynomial

/-- The reciprocal polynomial `f*(x) = a₀⁻¹ x^{deg f} f(x⁻¹)` of `f : R[X]` whose constant
coefficient `a₀ = f.coeff 0` is a unit in `R` (`Section 6`). -/
@[expose] noncomputable def reciprocalPoly {R : Type*} [Semiring R] (f : R[X])
    (h0 : IsUnit (f.coeff 0)) : R[X] :=
  Polynomial.C ((h0.unit⁻¹ : Rˣ) : R) * f.reverse

/-- Definitional unfolding of `reciprocalPoly`. -/
theorem reciprocalPoly_def {R : Type*} [Semiring R] (f : R[X]) (h0 : IsUnit (f.coeff 0)) :
    reciprocalPoly f h0 = Polynomial.C ((h0.unit⁻¹ : Rˣ) : R) * f.reverse := rfl

variable {R : Type*} [CommRing R]

private lemma natTrailingDegree_eq_zero_of_isUnit_coeff_zero [Nontrivial R] {f : R[X]}
    (h0 : IsUnit (f.coeff 0)) : f.natTrailingDegree = 0 :=
  Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr h0.ne_zero)

private lemma reverse_leadingCoeff_eq_coeff_zero [Nontrivial R] {f : R[X]}
    (h0 : IsUnit (f.coeff 0)) : f.reverse.leadingCoeff = f.coeff 0 := by
  rw [Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff,
    natTrailingDegree_eq_zero_of_isUnit_coeff_zero h0]

private lemma reverse_natDegree_eq_of_isUnit_coeff_zero [Nontrivial R] {f : R[X]}
    (h0 : IsUnit (f.coeff 0)) : f.reverse.natDegree = f.natDegree := by
  rw [Polynomial.reverse_natDegree, natTrailingDegree_eq_zero_of_isUnit_coeff_zero h0,
    Nat.sub_zero]

private lemma inv_unit_mul_reverse_leadingCoeff [Nontrivial R] {f : R[X]}
    (h0 : IsUnit (f.coeff 0)) : ((h0.unit⁻¹ : Rˣ) : R) * f.reverse.leadingCoeff = 1 := by
  rw [reverse_leadingCoeff_eq_coeff_zero h0]
  exact Units.inv_mul_of_eq h0.unit_spec

/-- `reciprocalPoly f h0` is always monic (`Section 6`). -/
theorem reciprocalPoly_monic (f : R[X]) (h0 : IsUnit (f.coeff 0)) :
    (reciprocalPoly f h0).Monic := by
  nontriviality R
  rw [reciprocalPoly_def, Polynomial.Monic]
  have hmul :
      (Polynomial.C ((h0.unit⁻¹ : Rˣ) : R)).leadingCoeff * f.reverse.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff_C]
    exact inv_unit_mul_reverse_leadingCoeff h0
  rw [Polynomial.leadingCoeff_mul' (by rw [hmul]; exact one_ne_zero), hmul]

/-- The degree of `reciprocalPoly f h0` equals `f.natDegree`. -/
theorem reciprocalPoly_natDegree (f : R[X]) (h0 : IsUnit (f.coeff 0)) :
    (reciprocalPoly f h0).natDegree = f.natDegree := by
  nontriviality R
  rw [reciprocalPoly_def]
  have hmul :
      (Polynomial.C ((h0.unit⁻¹ : Rˣ) : R)).leadingCoeff * f.reverse.leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_C, inv_unit_mul_reverse_leadingCoeff h0]
    exact one_ne_zero
  rw [Polynomial.natDegree_mul' hmul, Polynomial.natDegree_C, zero_add,
    reverse_natDegree_eq_of_isUnit_coeff_zero h0]

/-- When `f` is monic, the constant coefficient of `reciprocalPoly f h0` is a unit. -/
theorem reciprocalPoly_isUnit_coeff_zero (f : R[X]) (h0 : IsUnit (f.coeff 0)) (hm : f.Monic) :
    IsUnit ((reciprocalPoly f h0).coeff 0) := by
  rw [reciprocalPoly_def, Polynomial.coeff_C_mul, Polynomial.coeff_zero_reverse,
    hm.leadingCoeff, mul_one]
  exact h0.unit⁻¹.isUnit

/-- Reversing a polynomial twice recovers it when its constant coefficient is a unit. -/
theorem reverse_reverse_of_isUnit_coeff_zero [Nontrivial R] {f : R[X]}
    (h0 : IsUnit (f.coeff 0)) : f.reverse.reverse = f := by
  ext k
  rw [Polynomial.coeff_reverse, Polynomial.coeff_reverse,
    reverse_natDegree_eq_of_isUnit_coeff_zero h0]
  by_cases hk : k ≤ f.natDegree
  · rw [Polynomial.revAt_invol]
  · have hlt : f.natDegree < k := Nat.lt_of_not_ge hk
    rw [Polynomial.revAt_eq_self_of_lt hlt, Polynomial.revAt_eq_self_of_lt hlt,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

/-- Taking the reciprocal polynomial twice recovers any monic polynomial `f` (`(f*)* = f`). -/
theorem reciprocalPoly_reciprocalPoly (f : R[X]) (h0 : IsUnit (f.coeff 0)) (hm : f.Monic) :
    reciprocalPoly (reciprocalPoly f h0) (reciprocalPoly_isUnit_coeff_zero f h0 hm) = f := by
  nontriviality R
  set hr0 := reciprocalPoly_isUnit_coeff_zero f h0 hm
  have hunit : hr0.unit = h0.unit⁻¹ := by
    apply Units.ext
    rw [IsUnit.unit_spec hr0, reciprocalPoly_def, Polynomial.coeff_C_mul,
      Polynomial.coeff_zero_reverse, hm.leadingCoeff, mul_one]
  have hdeg_eq : (reciprocalPoly f h0).natDegree = f.reverse.natDegree := by
    rw [reciprocalPoly_natDegree f h0, reverse_natDegree_eq_of_isUnit_coeff_zero h0]
  have hrev_eq : (reciprocalPoly f h0).reverse =
      Polynomial.C ((h0.unit⁻¹ : Rˣ) : R) * f.reverse.reverse := by
    rw [Polynomial.reverse, hdeg_eq, reciprocalPoly_def, Polynomial.reflect_C_mul,
      ← Polynomial.reverse]
  rw [reciprocalPoly_def, hunit, inv_inv, hrev_eq,
    reverse_reverse_of_isUnit_coeff_zero h0, ← mul_assoc, ← map_mul, Units.mul_inv,
    map_one, one_mul]

private lemma coeff_zero_mul (f g : R[X]) : (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  simp only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul]

/-- The reciprocal polynomial of a product of monic polynomials is the product of their
reciprocal polynomials (`(fg)* = f* g*`). -/
theorem reciprocalPoly_mul {f g : R[X]} (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0))
    (hmf : f.Monic) (hmg : g.Monic) :
    reciprocalPoly (f * g) (by rw [coeff_zero_mul]; exact hf0.mul hg0) =
      reciprocalPoly f hf0 * reciprocalPoly g hg0 := by
  nontriviality R
  set hfg0 : IsUnit ((f * g).coeff 0) := by rw [coeff_zero_mul]; exact hf0.mul hg0
  have hunit : hfg0.unit = hf0.unit * hg0.unit := by
    apply Units.ext
    rw [IsUnit.unit_spec hfg0, Units.val_mul, IsUnit.unit_spec hf0, IsUnit.unit_spec hg0,
      coeff_zero_mul]
  have hlc : f.leadingCoeff * g.leadingCoeff ≠ 0 := by
    rw [hmf.leadingCoeff, hmg.leadingCoeff, mul_one]; exact one_ne_zero
  rw [reciprocalPoly_def, reciprocalPoly_def, reciprocalPoly_def, hunit, mul_inv,
    Units.val_mul, map_mul, Polynomial.reverse_mul hlc]
  ring

/-- A factor `q` of a monic polynomial `g = f * q` by a monic polynomial `f` is monic. -/
theorem monic_quotient_of_dvd {f g q : R[X]} (hmf : f.Monic) (hmg : g.Monic)
    (hq : g = f * q) : q.Monic := by
  nontriviality R
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hmg.ne_zero hq
  have hlc : f.leadingCoeff * q.leadingCoeff ≠ 0 := by
    rw [hmf.leadingCoeff, one_mul]; exact Polynomial.leadingCoeff_ne_zero.mpr hq0
  have h1 := congrArg Polynomial.leadingCoeff hq
  rw [hmg.leadingCoeff, Polynomial.leadingCoeff_mul' hlc, hmf.leadingCoeff, one_mul] at h1
  exact h1.symm

/-- `DualNumber F` has characteristic `2` whenever `F` is a field of characteristic `2`. -/
theorem charP_two_dualNumber (F : Type*) [Field F] [CharP F 2] :
    CharP (DualNumber F) 2 :=
  ⟨fun n ↦ by rw [← CharP.cast_eq_zero_iff F 2, TrivSqZeroExt.ext_iff]; simp⟩

/-- Over `DualNumber F` in characteristic `2` (`1 ≤ n`), `X ^ n - C (onePlusU F)` is
self-reciprocal. -/
theorem reciprocalPoly_X_pow_sub_onePlusU {F : Type*} [Field F] [CharP F 2] {n : ℕ} (hn : 1 ≤ n)
    (h0 : IsUnit ((X ^ n - Polynomial.C (onePlusU F)).coeff 0)) :
    reciprocalPoly (X ^ n - Polynomial.C (onePlusU F)) h0 =
      X ^ n - Polynomial.C (onePlusU F) := by
  have _ : CharP (DualNumber F) 2 := charP_two_dualNumber F
  have hn0 : n ≠ 0 := by omega
  have hsub_eq : (X ^ n - Polynomial.C (onePlusU F) : (DualNumber F)[X]) =
      X ^ n + Polynomial.C (onePlusU F) := by
    rw [sub_eq_add_neg, ← map_neg, CharTwo.neg_eq]
  have hunit : h0.unit = onePlusUUnit F := by
    apply Units.ext
    rw [IsUnit.unit_spec h0, hsub_eq, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hn0.symm), zero_add, Polynomial.coeff_C_zero,
      onePlusUUnit_val]
  have hrev_pow : (X ^ n : (DualNumber F)[X]).reverse = 1 := by
    rw [← one_mul (X ^ n : (DualNumber F)[X]), Polynomial.reverse_mul_X_pow,
      ← Polynomial.C_1, Polynomial.reverse_C, Polynomial.C_1]
  rw [reciprocalPoly_def, hunit, onePlusUUnit_inv, onePlusUUnit_val, hsub_eq,
    Polynomial.reverse_add_C, hrev_pow, Polynomial.natDegree_X_pow, mul_add, mul_one,
    ← mul_assoc, ← map_mul, onePlusU_sq F, map_one, one_mul, add_comm]

end ReciprocalPolynomial

/-! ### 2. Polynomial-ideal representation of `(1+u)`-constacyclic codes -/

section PolyIdealCode

/-- The linear code of length `n` over `DualNumber F` consisting of codewords whose polynomial
representative belongs to `Ideal.span {p₁, p₂, X ^ n - C (onePlusU F)}` (`Section 6`). -/
@[expose] noncomputable def constacyclicPolyCode {F : Type*} [Field F] (n : ℕ)
    (p₁ p₂ : (DualNumber F)[X]) : TauCeti.LinearCode (DualNumber F) (Fin n) where
  carrier := {v : Fin n → DualNumber F |
    TauCeti.codewordToPoly v ∈
      Ideal.span ({p₁, p₂, X ^ n - Polynomial.C (onePlusU F)} : Set (DualNumber F)[X])}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq] at hu hv ⊢; rw [map_add]; exact Submodule.add_mem _ hu hv
  smul_mem' c {v} hv := by
    rw [Set.mem_ofPred_eq] at hv ⊢; rw [map_smul, Polynomial.smul_eq_C_mul]
    exact Ideal.mul_mem_left _ (Polynomial.C c) hv

/-- Definitional unfolding of `constacyclicPolyCode`. -/
theorem constacyclicPolyCode_def {F : Type*} [Field F] (n : ℕ)
    (p₁ p₂ : (DualNumber F)[X]) :
    constacyclicPolyCode n p₁ p₂ =
      { carrier := {v : Fin n → DualNumber F |
          TauCeti.codewordToPoly v ∈
            Ideal.span ({p₁, p₂, X ^ n - Polynomial.C (onePlusU F)} : Set (DualNumber F)[X])}
        zero_mem' := (constacyclicPolyCode n p₁ p₂).zero_mem'
        add_mem' := (constacyclicPolyCode n p₁ p₂).add_mem'
        smul_mem' := (constacyclicPolyCode n p₁ p₂).smul_mem' } := rfl

/-- Membership characterization for `constacyclicPolyCode`. -/
@[simp, grind =]
theorem mem_constacyclicPolyCode {F : Type*} [Field F] {n : ℕ}
    {p₁ p₂ : (DualNumber F)[X]} {v : Fin n → DualNumber F} :
    v ∈ constacyclicPolyCode n p₁ p₂ ↔
      TauCeti.codewordToPoly v ∈
        Ideal.span ({p₁, p₂, X ^ n - Polynomial.C (onePlusU F)} : Set (DualNumber F)[X]) :=
  Iff.rfl

/-- Every `constacyclicPolyCode n p₁ p₂` (`n ≠ 0`) is a `(1+u)`-constacyclic linear code. -/
theorem isConstacyclicCode_constacyclicPolyCode {F : Type*} [Field F] [CharP F 2] {n : ℕ}
    [NeZero n] (p₁ p₂ : (DualNumber F)[X]) :
    TauCeti.IsConstacyclicCode (onePlusUUnit F) (constacyclicPolyCode n p₁ p₂) := by
  intro v hv
  rw [mem_constacyclicPolyCode] at hv ⊢
  rw [TauCeti.codewordToPoly_constacyclicShift (onePlusUUnit F) v, onePlusUUnit_val]
  exact Submodule.sub_mem _ (Ideal.mul_mem_left _ X hv)
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

/-- The canonical `R`-linear isomorphism `(Fin n → R) ≃ₗ[R] R[X] ⧸ Ideal.span {X ^ n - C c}`
sending a codeword to its polynomial class modulo `X ^ n - C c`. -/
noncomputable def codewordQuotEquiv {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ)
    [NeZero n] (c : Rˣ) :
    (Fin n → R) ≃ₗ[R] (R[X] ⧸ Ideal.span ({X ^ n - Polynomial.C (c : R)} : Set R[X])) := by
  set M : R[X] := X ^ n - Polynomial.C (c : R)
  set J : Ideal R[X] := Ideal.span {M}
  have hM_monic : M.Monic := Polynomial.monic_X_pow_sub_C (c : R) (NeZero.ne n)
  let φ : (Fin n → R) →ₗ[R] (R[X] ⧸ J) :=
    (Ideal.Quotient.mkₐ R J).toLinearMap.comp TauCeti.codewordToPoly
  refine LinearEquiv.ofBijective φ ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    change Ideal.Quotient.mk J (TauCeti.codewordToPoly v) = 0 at hv
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hv
    obtain ⟨q, hq⟩ := hv
    apply TauCeti.codewordToPoly_injective
    rw [map_zero]
    by_contra hv0
    have hq0 : q ≠ 0 := fun h ↦ hv0 (by simpa [h] using hq)
    have hlc : M.leadingCoeff * q.leadingCoeff ≠ 0 := by
      rw [hM_monic.leadingCoeff, one_mul]; exact Polynomial.leadingCoeff_ne_zero.mpr hq0
    have hdeg_le : n ≤ (TauCeti.codewordToPoly v).natDegree := by
      rw [hq, Polynomial.natDegree_mul' hlc,
        Polynomial.natDegree_X_pow_sub_C (n := n) (a := (c : R))]
      exact Nat.le_add_right n q.natDegree
    exact not_lt_of_ge hdeg_le (TauCeti.natDegree_codewordToPoly_lt v)
  · intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hrem_deg : (p %ₘ M).degree < (n : WithBot ℕ) := by
      rw [← Polynomial.degree_X_pow_sub_C (NeZero.pos n) (c : R)]
      exact Polynomial.degree_modByMonic_lt p hM_monic
    refine ⟨TauCeti.polyToCodeword n (p %ₘ M), ?_⟩
    change Ideal.Quotient.mk J (TauCeti.codewordToPoly (TauCeti.polyToCodeword n (p %ₘ M))) =
      Ideal.Quotient.mk J p
    rw [TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hrem_deg, Ideal.Quotient.eq]
    have hdiff : p %ₘ M - p = M * (-(p /ₘ M)) := by
      calc p %ₘ M - p = p %ₘ M - (p %ₘ M + M * (p /ₘ M)) := by
            nth_rw 2 [← Polynomial.modByMonic_add_div p M]
        _ = M * (-(p /ₘ M)) := by ring
    rw [hdiff, Ideal.mem_span_singleton]
    exact dvd_mul_right M _

/-- Evaluation formula for `codewordQuotEquiv`. -/
@[simp, grind =]
theorem codewordQuotEquiv_apply {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ)
    [NeZero n] (c : Rˣ) (v : Fin n → R) :
    codewordQuotEquiv n c v =
      Ideal.Quotient.mk (Ideal.span ({X ^ n - Polynomial.C (c : R)} : Set R[X]))
        (TauCeti.codewordToPoly v) := by
  change Ideal.Quotient.mkₐ R _ (TauCeti.codewordToPoly v) = _
  rw [Ideal.Quotient.mkₐ_eq_mk]

/-- Every `c`-constacyclic linear code corresponds to an ideal of
`R[X] ⧸ Ideal.span {X ^ n - C c}` under `codewordQuotEquiv`. -/
theorem constacyclic_ideal_of_code {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    [NeZero n] {c : Rˣ} (C : TauCeti.LinearCode R (Fin n))
    (hC : TauCeti.IsConstacyclicCode c C) :
    ∃ I : Ideal (R[X] ⧸ Ideal.span ({X ^ n - Polynomial.C (c : R)} : Set R[X])),
      ∀ v : Fin n → R, v ∈ C ↔ codewordQuotEquiv n c v ∈ I := by
  set J : Ideal R[X] := Ideal.span {X ^ n - Polynomial.C (c : R)}
  let S : Submodule R (R[X] ⧸ J) := C.map (codewordQuotEquiv n c).toLinearMap
  have hmulX : ∀ x ∈ S, Ideal.Quotient.mk J X * x ∈ S := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨TauCeti.constacyclicShift R n c v, hC v hv, ?_⟩
    change codewordQuotEquiv n c (TauCeti.constacyclicShift R n c v) =
      Ideal.Quotient.mk J X * codewordQuotEquiv n c v
    rw [codewordQuotEquiv_apply, codewordQuotEquiv_apply]
    change Ideal.Quotient.mk J (TauCeti.codewordToPoly (TauCeti.constacyclicShift R n c v)) =
      Ideal.Quotient.mk J X * Ideal.Quotient.mk J (TauCeti.codewordToPoly v)
    rw [TauCeti.codewordToPoly_constacyclicShift c v, ← map_mul, Ideal.Quotient.eq]
    have hdiff :
        Polynomial.X * TauCeti.codewordToPoly v -
            Polynomial.C (v ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) *
              (Polynomial.X ^ n - Polynomial.C (c : R)) -
          Polynomial.X * TauCeti.codewordToPoly v =
        -(Polynomial.C (v ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) *
            (Polynomial.X ^ n - Polynomial.C (c : R))) := by ring
    rw [hdiff, Ideal.mem_span_singleton]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  have hmulp : ∀ (p : R[X]) (x : R[X] ⧸ J), x ∈ S → Ideal.Quotient.mk J p * x ∈ S := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      intro x hx; rw [map_add, add_mul]; exact S.add_mem (ihp x hx) (ihq x hx)
    | monomial k a =>
      intro x hx
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_assoc]
      have hpow : ∀ m : ℕ, Ideal.Quotient.mk J X ^ m * x ∈ S := fun m ↦ by
        induction m with
        | zero => simpa using hx
        | succ m ihm => rw [pow_succ', mul_assoc]; exact hmulX _ ihm
      have hsmul : Ideal.Quotient.mk J (Polynomial.C a) * (Ideal.Quotient.mk J X ^ k * x) =
          a • (Ideal.Quotient.mk J X ^ k * x) := by
        rw [Polynomial.C_eq_algebraMap, Ideal.Quotient.mk_algebraMap,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rw [hsmul]
      exact S.smul_mem a (hpow k)
  let I : Ideal (R[X] ⧸ J) :=
    { carrier := S
      zero_mem' := S.zero_mem
      add_mem' := S.add_mem
      smul_mem' := fun r {x} hx ↦ by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
        exact hmulp p x hx }
  refine ⟨I, fun v ↦ ?_⟩
  change v ∈ C ↔ (codewordQuotEquiv n c) v ∈ S
  exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨w, hw, heq⟩ ↦ by
    rwa [← (codewordQuotEquiv n c).injective heq]⟩

/-- Membership of `q mod M` in the quotient ideal `⟨p₁ mod M, p₂ mod M⟩` is equivalent to
`q ∈ Ideal.span {p₁, p₂, M}`. -/
theorem mem_span_two_quot_iff {R : Type*} [CommRing R] (M p₁ p₂ q : R[X]) :
    Ideal.Quotient.mk (Ideal.span ({M} : Set R[X])) q ∈
      Ideal.span
        ({Ideal.Quotient.mk (Ideal.span ({M} : Set R[X])) p₁,
          Ideal.Quotient.mk (Ideal.span ({M} : Set R[X])) p₂} :
          Set (R[X] ⧸ Ideal.span ({M} : Set R[X]))) ↔
    q ∈ Ideal.span ({p₁, p₂, M} : Set R[X]) := by
  set J : Ideal R[X] := Ideal.span {M}
  set K : Ideal R[X] := Ideal.span {p₁, p₂, M}
  have hJK : J ≤ K := (Ideal.span_singleton_le_iff_mem K).mpr (Ideal.subset_span (by simp))
  have hM0 : Ideal.Quotient.mk J M = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hmap :
      K.map (Ideal.Quotient.mk J) =
        Ideal.span ({Ideal.Quotient.mk J p₁, Ideal.Quotient.mk J p₂} : Set (R[X] ⧸ J)) := by
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, hM0]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ (rfl | rfl | rfl)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Submodule.zero_mem _
    · rintro _ (rfl | rfl) <;> exact Ideal.subset_span (by simp)
  rw [← hmap, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  refine ⟨?_, fun hq ↦ ⟨q, hq, rfl⟩⟩
  rintro ⟨q', hq', hqq'⟩
  have hdiff : q - q' ∈ J := Ideal.Quotient.eq.mp hqq'.symm
  rw [show q = q' + (q - q') by ring]
  exact K.add_mem hq' (hJK hdiff)

/-- A polynomial remainder `q %ₘ (X ^ n - C (onePlusU F))` produces a codeword in
`constacyclicPolyCode n p₁ p₂` if and only if `q ∈ Ideal.span {p₁, p₂, X ^ n - C (onePlusU F)}`. -/
theorem polyToCodeword_modByMonic_mem {F : Type*} [Field F] {n : ℕ}
    [NeZero n] (p₁ p₂ q : (DualNumber F)[X]) :
    TauCeti.polyToCodeword n (q %ₘ (X ^ n - Polynomial.C (onePlusU F))) ∈
      constacyclicPolyCode n p₁ p₂ ↔
    q ∈ Ideal.span ({p₁, p₂, X ^ n - Polynomial.C (onePlusU F)} : Set (DualNumber F)[X]) := by
  set M : (DualNumber F)[X] := X ^ n - Polynomial.C (onePlusU F)
  have hM_monic : M.Monic := Polynomial.monic_X_pow_sub_C _ (NeZero.ne n)
  have hrem_deg : (q %ₘ M).degree < (n : WithBot ℕ) := by
    rw [← Polynomial.degree_X_pow_sub_C (NeZero.pos n) (onePlusU F)]
    exact Polynomial.degree_modByMonic_lt q hM_monic
  have hdiff : q %ₘ M - q = M * (-(q /ₘ M)) := by
    calc q %ₘ M - q = q %ₘ M - (q %ₘ M + M * (q /ₘ M)) := by
          nth_rw 2 [← Polynomial.modByMonic_add_div q M]
      _ = M * (-(q /ₘ M)) := by ring
  rw [mem_constacyclicPolyCode, TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hrem_deg]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [show q = (q %ₘ M) - (q %ₘ M - q) by ring, hdiff]
    exact Submodule.sub_mem _ h (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp [M])))
  · rw [show q %ₘ M = q + (q %ₘ M - q) by ring, hdiff]
    exact Submodule.add_mem _ h (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp [M])))

end PolyIdealCode

/-! ### 3. Odd-length twist isomorphism -/

section OddTwist

/-- The involutive `(DualNumber F)`-algebra automorphism of `(DualNumber F)[X]` sending
`X ↦ C (onePlusU F) * X` (`Section 6`). -/
@[expose] noncomputable def oddTwistAlgEquiv (F : Type*) [Field F] [CharP F 2] :
    (DualNumber F)[X] ≃ₐ[DualNumber F] (DualNumber F)[X] :=
  let φ : (DualNumber F)[X] →ₐ[DualNumber F] (DualNumber F)[X] :=
    Polynomial.aeval (Polynomial.C (onePlusU F) * X)
  have hinv : ∀ p : (DualNumber F)[X], φ (φ p) = p := fun p ↦ by
    change (φ.comp φ) p = AlgHom.id (DualNumber F) (DualNumber F)[X] p
    congr 1
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, Polynomial.aeval_X, map_mul,
      Polynomial.aeval_C, Polynomial.algebraMap_eq]
    rw [← mul_assoc, ← Polynomial.C_mul, onePlusU_sq, Polynomial.C_1, one_mul]
  { toFun := φ
    invFun := φ
    left_inv := hinv
    right_inv := hinv
    map_mul' := map_mul φ
    map_add' := map_add φ
    commutes' := fun r ↦ by simp [φ] }

/-- Evaluation formula for `oddTwistAlgEquiv`. -/
theorem oddTwistAlgEquiv_apply (F : Type*) [Field F] [CharP F 2]
    (p : (DualNumber F)[X]) :
    oddTwistAlgEquiv F p = Polynomial.aeval (Polynomial.C (onePlusU F) * X) p := rfl

/-- Coefficient formula for `oddTwistAlgEquiv`. -/
@[simp, grind =]
theorem coeff_oddTwistAlgEquiv {F : Type*} [Field F] [CharP F 2]
    (p : (DualNumber F)[X]) (k : ℕ) :
    (oddTwistAlgEquiv F p).coeff k = onePlusU F ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial m r =>
    rw [oddTwistAlgEquiv_apply, Polynomial.aeval_monomial, Polynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, mul_pow, ← mul_assoc, ← map_pow, ← map_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases hkm : k = m
    · subst hkm; simp; ring
    · simp [hkm]

/-- `oddTwistAlgEquiv` is an involution. -/
@[simp]
theorem oddTwistAlgEquiv_invol (F : Type*) [Field F] [CharP F 2]
    (p : (DualNumber F)[X]) :
    oddTwistAlgEquiv F (oddTwistAlgEquiv F p) = p := by
  rw [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
  intro k
  rw [coeff_oddTwistAlgEquiv, coeff_oddTwistAlgEquiv, ← mul_assoc, ← pow_add, ← two_mul,
    onePlusU_pow_even F (even_two_mul k), one_mul]

/-- `oddTwistAlgEquiv` preserves `natDegree`. -/
@[simp, grind =]
theorem natDegree_oddTwistAlgEquiv {F : Type*} [Field F] [CharP F 2]
    (p : (DualNumber F)[X]) : (oddTwistAlgEquiv F p).natDegree = p.natDegree := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN; rw [coeff_oddTwistAlgEquiv, Polynomial.coeff_eq_zero_of_natDegree_lt hN, mul_zero]
  · by_cases hp : p = 0
    · simp [hp]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [coeff_oddTwistAlgEquiv]
      intro h0
      have hlc0 : p.coeff p.natDegree = 0 := by
        calc p.coeff p.natDegree
            = ((onePlusUUnit F ^ p.natDegree)⁻¹ : (DualNumber F)ˣ) *
                (onePlusU F ^ p.natDegree * p.coeff p.natDegree) := by
              rw [← mul_assoc, ← onePlusUUnit_val F, ← Units.val_pow_eq_pow_val,
                ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          _ = 0 := by rw [h0, mul_zero]
      exact Polynomial.leadingCoeff_ne_zero.mpr hp hlc0

/-- Image of `X ^ n - 1` under `oddTwistAlgEquiv` when `n` is odd. -/
theorem oddTwistAlgEquiv_X_pow_sub_one {F : Type*} [Field F] [CharP F 2] {n : ℕ}
    (hn : Odd n) :
    oddTwistAlgEquiv F (X ^ n - 1) =
      Polynomial.C (onePlusU F) * (X ^ n - Polynomial.C (onePlusU F)) := by
  rw [oddTwistAlgEquiv_apply, map_sub, map_pow, Polynomial.aeval_X, map_one, mul_pow,
    ← map_pow, onePlusU_pow_odd F hn, mul_sub, ← map_mul, onePlusU_sq F, map_one]

/-- Monic normalization `(1 + u)^{deg p} p((1 + u)X)` of the twisted polynomial (`Section 6`). -/
@[expose] noncomputable def twistMonic {F : Type*} [Field F] [CharP F 2]
    (p : (DualNumber F)[X]) : (DualNumber F)[X] :=
  Polynomial.C (onePlusU F ^ p.natDegree) * oddTwistAlgEquiv F p

/-- Definitional unfolding of `twistMonic`. -/
theorem twistMonic_def {F : Type*} [Field F] [CharP F 2] (p : (DualNumber F)[X]) :
    twistMonic p = Polynomial.C (onePlusU F ^ p.natDegree) * oddTwistAlgEquiv F p := rfl

/-- `twistMonic p` is monic whenever `p` is monic. -/
theorem twistMonic_monic {F : Type*} [Field F] [CharP F 2] {p : (DualNumber F)[X]}
    (hm : p.Monic) : (twistMonic p).Monic := by
  rw [twistMonic, Polynomial.Monic]
  have hlc_tw : (oddTwistAlgEquiv F p).leadingCoeff = onePlusU F ^ p.natDegree := by
    rw [Polynomial.leadingCoeff, natDegree_oddTwistAlgEquiv, coeff_oddTwistAlgEquiv,
      Polynomial.coeff_natDegree, hm.leadingCoeff, mul_one]
  have hmul :
      (Polynomial.C (onePlusU F ^ p.natDegree)).leadingCoeff *
        (oddTwistAlgEquiv F p).leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff_C, hlc_tw, ← pow_add, ← two_mul,
      ← onePlusU_pow_even F (even_two_mul _)]
  rw [Polynomial.leadingCoeff_mul' (by rw [hmul]; exact one_ne_zero), hmul]

/-- `twistMonic p` has the same degree as `p` whenever `p` is monic. -/
theorem twistMonic_natDegree {F : Type*} [Field F] [CharP F 2] {p : (DualNumber F)[X]}
    (hm : p.Monic) : (twistMonic p).natDegree = p.natDegree := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [twistMonic]
    exact Polynomial.natDegree_C_mul_le _ _ |>.trans (natDegree_oddTwistAlgEquiv p).le
  · rw [twistMonic, Polynomial.coeff_C_mul, coeff_oddTwistAlgEquiv, Polynomial.coeff_natDegree,
      hm.leadingCoeff, mul_one, ← pow_add, ← two_mul, onePlusU_pow_even F (even_two_mul _)]
    exact one_ne_zero

/-- `twistMonic` is an involution on monic polynomials. -/
theorem twistMonic_invol {F : Type*} [Field F] [CharP F 2] {p : (DualNumber F)[X]}
    (hm : p.Monic) : twistMonic (twistMonic p) = p := by
  rw [twistMonic, twistMonic_natDegree hm, twistMonic, map_mul]
  have hcomm :
      (oddTwistAlgEquiv F) (Polynomial.C (onePlusU F ^ p.natDegree)) =
        Polynomial.C (onePlusU F ^ p.natDegree) := by
    rw [Polynomial.C_eq_algebraMap]
    exact AlgEquiv.commutes (oddTwistAlgEquiv F) (onePlusU F ^ p.natDegree)
  rw [hcomm, oddTwistAlgEquiv_invol, ← mul_assoc, ← map_mul, ← pow_add, ← two_mul,
    onePlusU_pow_even F (even_two_mul _), map_one, one_mul]

/-- `twistMonic` is multiplicative on monic polynomials. -/
theorem twistMonic_mul {F : Type*} [Field F] [CharP F 2] {p q : (DualNumber F)[X]}
    (hmp : p.Monic) (hmq : q.Monic) :
    twistMonic (p * q) = twistMonic p * twistMonic q := by
  rw [twistMonic, twistMonic, twistMonic, hmp.natDegree_mul hmq, pow_add, map_mul, map_mul]; ring

/-- `twistMonic` commutes with multiplication by `C DualNumber.eps` on monic products. -/
theorem twistMonic_C_eps_mul {F : Type*} [Field F] [CharP F 2] {p q : (DualNumber F)[X]}
    (hmp : p.Monic) (hmq : q.Monic) :
    twistMonic (Polynomial.C DualNumber.eps * p * q) =
      Polynomial.C DualNumber.eps * twistMonic p * twistMonic q := by
  have hdeg : (Polynomial.C DualNumber.eps * p * q).natDegree = p.natDegree + q.natDegree := by
    rw [show Polynomial.C DualNumber.eps * p * q = Polynomial.C DualNumber.eps * (p * q) by ring]
    apply le_antisymm
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (hmp.natDegree_mul hmq).le
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_C_mul, ← hmp.natDegree_mul hmq, Polynomial.coeff_natDegree,
        (hmp.mul hmq).leadingCoeff, mul_one]
      intro h0
      have hsnd := congrArg TrivSqZeroExt.snd h0
      simp at hsnd
  rw [twistMonic, hdeg, pow_add, twistMonic, twistMonic, mul_assoc (Polynomial.C DualNumber.eps),
    map_mul]
  have hcomm :
      (oddTwistAlgEquiv F) (Polynomial.C DualNumber.eps) = Polynomial.C DualNumber.eps := by
    rw [Polynomial.C_eq_algebraMap]
    exact AlgEquiv.commutes (oddTwistAlgEquiv F) DualNumber.eps
  rw [map_mul, hcomm, map_mul]; ring

/-- `twistMonic` preserves and reflects coprimality. -/
theorem twistMonic_isCoprime_iff {F : Type*} [Field F] [CharP F 2]
    {p q : (DualNumber F)[X]} :
    IsCoprime (twistMonic p) (twistMonic q) ↔ IsCoprime p q := by
  rw [twistMonic, twistMonic]
  have hu1 : IsUnit (Polynomial.C (onePlusU F ^ p.natDegree)) :=
    ((onePlusUUnit F ^ p.natDegree).map
      (Polynomial.C : DualNumber F →+* (DualNumber F)[X]).toMonoidHom).isUnit
  have hu2 : IsUnit (Polynomial.C (onePlusU F ^ q.natDegree)) :=
    ((onePlusUUnit F ^ q.natDegree).map
      (Polynomial.C : DualNumber F →+* (DualNumber F)[X]).toMonoidHom).isUnit
  rw [isCoprime_mul_units_left hu1 hu2]
  refine ⟨fun h ↦ ?_, fun h ↦ h.map (oddTwistAlgEquiv F).toRingHom⟩
  have h' := h.map (oddTwistAlgEquiv F).toRingHom
  change IsCoprime (oddTwistAlgEquiv F (oddTwistAlgEquiv F p))
    (oddTwistAlgEquiv F (oddTwistAlgEquiv F q)) at h'
  rwa [oddTwistAlgEquiv_invol, oddTwistAlgEquiv_invol] at h'

/-- `twistMonic` maps a monic factorization `f₀ * g₀ * h₀ = X ^ n - 1` (`Odd n`) to a monic
factorization of `X ^ n - C (onePlusU F)`. -/
theorem twistMonic_triple_X_pow_sub_one {F : Type*} [Field F] [CharP F 2] {n : ℕ}
    (hn : Odd n) {f₀ g₀ h₀ : (DualNumber F)[X]} (hmf : f₀.Monic) (hmg : g₀.Monic)
    (hmh : h₀.Monic) (hfgh : f₀ * g₀ * h₀ = X ^ n - 1) :
    twistMonic f₀ * twistMonic g₀ * twistMonic h₀ = X ^ n - Polynomial.C (onePlusU F) := by
  rw [← twistMonic_mul hmf hmg, ← twistMonic_mul (hmf.mul hmg) hmh, hfgh, twistMonic,
    ← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C, Polynomial.C_1,
    onePlusU_pow_odd F hn, oddTwistAlgEquiv_X_pow_sub_one hn, ← mul_assoc, ← map_mul,
    onePlusU_sq F, map_one, one_mul]

/-- `twistMonic` maps a monic factorization `f * g * h = X ^ n - C (onePlusU F)` (`Odd n`) to a
monic factorization of `X ^ n - 1`. -/
theorem twistMonic_triple_X_pow_sub_onePlusU {F : Type*} [Field F] [CharP F 2] {n : ℕ}
    (hn : Odd n) {f g h : (DualNumber F)[X]} (hmf : f.Monic) (hmg : g.Monic) (hmh : h.Monic)
    (hfgh : f * g * h = X ^ n - Polynomial.C (onePlusU F)) :
    twistMonic f * twistMonic g * twistMonic h = X ^ n - 1 := by
  rw [← twistMonic_mul hmf hmg, ← twistMonic_mul (hmf.mul hmg) hmh, hfgh, twistMonic,
    Polynomial.natDegree_X_pow_sub_C, onePlusU_pow_odd F hn]
  have hinv : oddTwistAlgEquiv F (X ^ n - Polynomial.C (onePlusU F)) =
      Polynomial.C (onePlusU F) * (X ^ n - 1) := by
    apply (oddTwistAlgEquiv F).injective
    have hcomm :
        (oddTwistAlgEquiv F) (Polynomial.C (onePlusU F)) = Polynomial.C (onePlusU F) := by
      rw [Polynomial.C_eq_algebraMap]
      exact AlgEquiv.commutes (oddTwistAlgEquiv F) (onePlusU F)
    rw [oddTwistAlgEquiv_invol, map_mul, hcomm, oddTwistAlgEquiv_X_pow_sub_one hn, ← mul_assoc,
      ← map_mul, onePlusU_sq F, map_one, one_mul]
  rw [hinv, ← mul_assoc, ← map_mul, onePlusU_sq F, map_one, one_mul]

/-- The quotient ring isomorphism
`(DualNumber F)[X] ⧸ Ideal.span {X ^ n - 1} ≃+* (DualNumber F)[X] ⧸ Ideal.span {X ^ n - (1 + u)}`
induced by `oddTwistAlgEquiv F` for odd `n` (`Section 6`). -/
noncomputable def oddTwistQuotEquiv {F : Type*} [Field F] [CharP F 2] {n : ℕ} (hn : Odd n) :
    ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])) ≃+*
      ((DualNumber F)[X] ⧸
        Ideal.span ({X ^ n - Polynomial.C (onePlusU F)} : Set (DualNumber F)[X])) := by
  have hideal :
      Ideal.span ({X ^ n - Polynomial.C (onePlusU F)} : Set (DualNumber F)[X]) =
        (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])).map
          (oddTwistAlgEquiv F : (DualNumber F)[X] →+* (DualNumber F)[X]) := by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {X ^ n - Polynomial.C (onePlusU F)} =
      Ideal.span {oddTwistAlgEquiv F (X ^ n - 1)}
    rw [oddTwistAlgEquiv_X_pow_sub_one hn]
    refine le_antisymm
      ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · rw [Ideal.mem_span_singleton]
      refine ⟨Polynomial.C (onePlusU F), ?_⟩
      calc X ^ n - Polynomial.C (onePlusU F)
          = (Polynomial.C (onePlusU F) * Polynomial.C (onePlusU F)) *
              (X ^ n - Polynomial.C (onePlusU F)) := by
            rw [← Polynomial.C_mul, onePlusU_sq F, Polynomial.C_1, one_mul]
        _ = (Polynomial.C (onePlusU F) * (X ^ n - Polynomial.C (onePlusU F))) *
              Polynomial.C (onePlusU F) := by ring
    · rw [Ideal.mem_span_singleton]
      exact ⟨Polynomial.C (onePlusU F), mul_comm _ _⟩
  exact (Ideal.quotientEquivAlg (Ideal.span {X ^ n - 1})
    (Ideal.span {X ^ n - Polynomial.C (onePlusU F)}) (oddTwistAlgEquiv F) hideal).toRingEquiv

/-- Under `oddTwistQuotEquiv (F := F) hn`, the cyclic ideal generated by
`(twistMonic p₁, twistMonic p₂)` maps onto the `(1 + u)`-constacyclic ideal generated by
`(p₁, p₂)`. -/
theorem oddTwistQuotEquiv_map_span_two {F : Type*} [Field F] [CharP F 2] {n : ℕ}
    (hn : Odd n) (p₁ p₂ : (DualNumber F)[X]) :
    (Ideal.span
      ({Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])) (twistMonic p₁),
        Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])) (twistMonic p₂)} :
        Set ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])))).map
      (oddTwistQuotEquiv (F := F) hn).toRingHom =
    Ideal.span
      ({Ideal.Quotient.mk
          (Ideal.span ({X ^ n - Polynomial.C (onePlusU F)} : Set (DualNumber F)[X])) p₁,
        Ideal.Quotient.mk
          (Ideal.span ({X ^ n - Polynomial.C (onePlusU F)} : Set (DualNumber F)[X])) p₂} :
        Set ((DualNumber F)[X] ⧸
          Ideal.span ({X ^ n - Polynomial.C (onePlusU F)} : Set (DualNumber F)[X]))) := by
  set J1 : Ideal (DualNumber F)[X] := Ideal.span {X ^ n - 1}
  set Ja : Ideal (DualNumber F)[X] := Ideal.span {X ^ n - Polynomial.C (onePlusU F)}
  let e : ((DualNumber F)[X] ⧸ J1) ≃+* ((DualNumber F)[X] ⧸ Ja) := oddTwistQuotEquiv (F := F) hn
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  have hmk_tw : ∀ q : (DualNumber F)[X],
      Ideal.span (Set.singleton (e.toRingHom (Ideal.Quotient.mk J1 (twistMonic q)))) =
      Ideal.span (Set.singleton (Ideal.Quotient.mk Ja q)) := fun q ↦ by
    have heq : e.toRingHom (Ideal.Quotient.mk J1 (twistMonic q)) =
        Ideal.Quotient.mk Ja (Polynomial.C (onePlusU F ^ q.natDegree)) *
          Ideal.Quotient.mk Ja q := by
      change Ideal.Quotient.mk Ja (oddTwistAlgEquiv F (twistMonic q)) = _
      have hcomm :
          (oddTwistAlgEquiv F) (Polynomial.C (onePlusU F ^ q.natDegree)) =
            Polynomial.C (onePlusU F ^ q.natDegree) := by
        rw [Polynomial.C_eq_algebraMap]
        exact AlgEquiv.commutes (oddTwistAlgEquiv F) (onePlusU F ^ q.natDegree)
      rw [twistMonic, map_mul, hcomm, oddTwistAlgEquiv_invol, map_mul]
    rw [heq]
    refine le_antisymm
      ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · exact Ideal.mul_mem_left _ _
        (Ideal.subset_span (Set.mem_singleton (Ideal.Quotient.mk Ja q)))
    · change Ideal.Quotient.mk Ja q ∈ Ideal.span ({_} : Set ((DualNumber F)[X] ⧸ Ja))
      rw [Ideal.mem_span_singleton]
      refine ⟨Ideal.Quotient.mk Ja (Polynomial.C (onePlusU F ^ q.natDegree)), ?_⟩
      calc Ideal.Quotient.mk Ja q
          = Ideal.Quotient.mk Ja
              (Polynomial.C (onePlusU F ^ q.natDegree) *
                Polynomial.C (onePlusU F ^ q.natDegree) * q) := by
            rw [← Polynomial.C_mul, ← pow_add, ← two_mul,
              onePlusU_pow_even F (even_two_mul _), Polynomial.C_1, one_mul]
        _ = _ := by rw [map_mul, map_mul]; ring
  have hspan2 : ∀ x y : (DualNumber F)[X] ⧸ Ja,
      Ideal.span ({x, y} : Set _) = Ideal.span (Set.singleton x) ⊔ Ideal.span (Set.singleton y) :=
    fun x y ↦ by rw [Ideal.span_insert]; rfl
  rw [hspan2, hspan2, hmk_tw p₁, hmk_tw p₂]

end OddTwist

end Papers.arxiv_1712_02081
