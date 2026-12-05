module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Christian Ikenmeyer, Jeroen
   Zuiddam, "On Algebraic Branching Programs of Small Width", lipics-ccc-2017-20, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2017.20. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2017_20.Defs
public import Papers.lipics_ccc_2017_20.FormulaSimAndInterp
public import Papers.lipics_ccc_2017_20.ApproxWidthTwo

import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Fibonacci Polynomials, Closure Equalities, Symmetry, and Planarity

This module formalizes Section 3.2 (Corollaries 3.8 and 3.9, Definition 3.10, Theorem 3.11,
odd-index completeness `(F_{2n+1})`, cyclic symmetry `C_n`, supporting-set closed forms, and
planarity of width-2 primitive Q-matrix ABPs) of Bringmann, Ikenmeyer, and Zuiddam
(LIPIcs CCC 2017, doi:10.4230/LIPIcs.CCC.2017.20) on standard Lean axioms.
-/

public section

namespace Papers.lipics_ccc_2017_20

open PaperLib Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial
open scoped Matrix

universe u

/-! ### 1. Corollaries 3.8 and 3.9 and Odd Primitive Q-Matrix Approximation -/

section Corollaries3_8_3_9

private lemma affineForm_toMvPolynomial_injective {F σ : Type*} [CommSemiring F] :
    Function.Injective (AffineForm.toMvPolynomial : AffineForm F σ → MvPolynomial σ F) := by
  classical
  intro a b hab
  refine AffineForm.ext ?_ (Finsupp.ext fun y ↦ ?_)
  · have h0 := congrArg (fun p : MvPolynomial σ F ↦ p.coeff 0) hab
    rw [AffineForm.toMvPolynomial_mk, AffineForm.toMvPolynomial_mk, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, MvPolynomial.coeff_C,
      MvPolynomial.coeff_C] at h0
    simp only [ite_true] at h0
    have hsum0 : ∀ f : σ →₀ F, (f.sum fun x c ↦ MvPolynomial.C c * MvPolynomial.X x).coeff 0 = 0 :=
      fun f ↦ by
        rw [Finsupp.sum, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        have hne : Finsupp.single x 1 ≠ (0 : σ →₀ ℕ) := Finsupp.single_ne_zero.mpr (by decide)
        simp [hne]
    rw [hsum0, hsum0, add_zero, add_zero] at h0
    exact h0
  · have hy := congrArg (fun p : MvPolynomial σ F ↦ p.coeff (Finsupp.single y 1)) hab
    rw [AffineForm.toMvPolynomial_mk, AffineForm.toMvPolynomial_mk, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, MvPolynomial.coeff_C,
      MvPolynomial.coeff_C] at hy
    have hne : (0 : σ →₀ ℕ) ≠ Finsupp.single y 1 :=
      Ne.symm (Finsupp.single_ne_zero.mpr (by decide))
    simp only [hne, ↓reduceIte, zero_add] at hy
    have hsumy : ∀ f : σ →₀ F,
        (f.sum fun x c ↦ MvPolynomial.C c * MvPolynomial.X x).coeff (Finsupp.single y 1) = f y :=
      fun f ↦ by
        rw [Finsupp.sum, MvPolynomial.coeff_sum]
        simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        by_cases hmem : y ∈ f.support
        · rw [Finset.sum_eq_single y]
          · simp
          · intro z _ hzy
            have hne' : Finsupp.single z (1 : ℕ) ≠ Finsupp.single y 1 := fun h ↦
              hzy ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp h)
            simp [hne']
          · intro h; exact absurd hmem h
        · rw [Finset.sum_eq_zero]
          · symm; exact Finsupp.notMem_support_iff.mp hmem
          · intro z hz
            have hzy : z ≠ y := fun h ↦ hmem (h ▸ hz)
            have hne' : Finsupp.single z (1 : ℕ) ≠ Finsupp.single y 1 := fun h ↦
              hzy ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp h)
            simp [hne']
    rwa [hsumy, hsumy] at hy

private lemma ringChar_ratFunc_ne_two {F : Type u} [Field F] (hchar : ringChar F ≠ 2) :
    ringChar (RatFunc F) ≠ 2 := by
  intro h
  have hinj := (algebraMap F (RatFunc F)).injective
  have h0 : ((2 : ℕ) : RatFunc F) = 0 := (ringChar.spec (RatFunc F) 2).mpr (h ▸ dvd_rfl)
  rw [Nat.cast_ofNat] at h0
  have h0' : algebraMap F (RatFunc F) (2 : F) = 0 := by rw [map_ofNat]; exact h0
  exact Ring.two_ne_zero hchar (hinj (h0'.trans (map_zero _).symm))

private noncomputable def evalRatSubring {F : Type u} [Field F] (α : RatFunc F) :
    Subring (RatFunc (RatFunc F)) where
  carrier := { r | r.denom.eval α ≠ 0 }
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' {r} hr := by
    change (-r).denom.eval α ≠ 0
    rcases (RatFunc.denom_dvd r.denom_ne_zero).mpr ⟨-r.num, by
      rw [map_neg, neg_div, RatFunc.num_div_denom]⟩ with ⟨d, hd⟩
    intro h0; exact hr (by rw [hd, Polynomial.eval_mul, h0, zero_mul])
  add_mem' {x y} hx hy := by
    change (x + y).denom.eval α ≠ 0
    have hxy : (x + y).denom ∣ x.denom * y.denom := by
      refine (RatFunc.denom_dvd (mul_ne_zero x.denom_ne_zero y.denom_ne_zero)).mpr
        ⟨x.num * y.denom + y.num * x.denom, ?_⟩
      have hx0 : algebraMap (Polynomial (RatFunc F)) (RatFunc (RatFunc F)) x.denom ≠ 0 := by
        rw [ne_eq, map_eq_zero_iff _
          (IsFractionRing.injective (Polynomial (RatFunc F)) (RatFunc (RatFunc F)))]
        exact x.denom_ne_zero
      have hy0 : algebraMap (Polynomial (RatFunc F)) (RatFunc (RatFunc F)) y.denom ≠ 0 := by
        rw [ne_eq, map_eq_zero_iff _
          (IsFractionRing.injective (Polynomial (RatFunc F)) (RatFunc (RatFunc F)))]
        exact y.denom_ne_zero
      conv_lhs => rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y]
      rw [div_add_div _ _ hx0 hy0, map_add, map_mul, map_mul, map_mul]
      congr 1; ring
    rcases hxy with ⟨d, hd⟩
    intro h0; have : (x.denom * y.denom).eval α = 0 := by
      rw [hd, Polynomial.eval_mul, h0, zero_mul]
    rw [Polynomial.eval_mul, mul_eq_zero] at this
    exact this.elim hx hy
  mul_mem' {x y} hx hy := by
    change (x * y).denom.eval α ≠ 0
    have hxy : (x * y).denom ∣ x.denom * y.denom := by
      refine (RatFunc.denom_dvd (mul_ne_zero x.denom_ne_zero y.denom_ne_zero)).mpr
        ⟨x.num * y.num, ?_⟩
      conv_lhs => rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y]
      rw [div_mul_div_comm, map_mul, map_mul]
    rcases hxy with ⟨d, hd⟩
    intro h0; have : (x.denom * y.denom).eval α = 0 := by
      rw [hd, Polynomial.eval_mul, h0, zero_mul]
    rw [Polynomial.eval_mul, mul_eq_zero] at this
    exact this.elim hx hy

private lemma algebraMap_mem_evalRatSubring {F : Type u} [Field F] (α c : RatFunc F) :
    algebraMap (RatFunc F) (RatFunc (RatFunc F)) c ∈ evalRatSubring α := by
  change (algebraMap (RatFunc F) (RatFunc (RatFunc F)) c).denom.eval α ≠ 0
  have hdiv : (algebraMap (RatFunc F) (RatFunc (RatFunc F)) c).denom ∣ 1 := by
    refine (RatFunc.denom_dvd one_ne_zero).mpr ⟨Polynomial.C c, ?_⟩
    simp [IsScalarTower.algebraMap_apply (RatFunc F) (Polynomial (RatFunc F))
      (RatFunc (RatFunc F))]
  rcases hdiv with ⟨d, hd⟩
  intro h0; have h1 : (1 : Polynomial (RatFunc F)).eval α = 0 := by
    rw [hd, Polynomial.eval_mul, h0, zero_mul]
  simp at h1

private lemma eps_mem_evalRatSubring {F : Type u} [Field F] (α : RatFunc F) :
    eps (RatFunc F) ∈ evalRatSubring α := by
  change (eps (RatFunc F)).denom.eval α ≠ 0
  have hdiv : (eps (RatFunc F)).denom ∣ 1 := by
    refine (RatFunc.denom_dvd one_ne_zero).mpr ⟨Polynomial.X, ?_⟩
    rw [map_one, div_one, eps_eq]
  rcases hdiv with ⟨d, hd⟩
  intro h0; have h1 : (1 : Polynomial (RatFunc F)).eval α = 0 := by
    rw [hd, Polynomial.eval_mul, h0, zero_mul]
  simp at h1

private noncomputable def toEvalRatSubring {F : Type u} [Field F] (α : RatFunc F) :
    RatFunc F →+* evalRatSubring α where
  toFun c := ⟨algebraMap (RatFunc F) (RatFunc (RatFunc F)) c,
    algebraMap_mem_evalRatSubring α c⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

private noncomputable def evalRatHom {F : Type u} [Field F] (α : RatFunc F) :
    evalRatSubring α →+* RatFunc F where
  toFun x := x.1.num.eval α / x.1.denom.eval α
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by
    let φ : Polynomial (RatFunc F) →+* RatFunc (RatFunc F) := algebraMap _ _
    have hx0 : φ x.1.denom ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _
        (IsFractionRing.injective (Polynomial (RatFunc F)) (RatFunc (RatFunc F)))]
      exact x.1.denom_ne_zero
    have hy0 : φ y.1.denom ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _
        (IsFractionRing.injective (Polynomial (RatFunc F)) (RatFunc (RatFunc F)))]
      exact y.1.denom_ne_zero
    have hxy0 : φ (x.1.denom * y.1.denom) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hx0 hy0
    have heq : (x.1 + y.1).num * (x.1.denom * y.1.denom) =
        (x.1.num * y.1.denom + y.1.num * x.1.denom) * (x.1 + y.1).denom := by
      refine IsFractionRing.injective (Polynomial (RatFunc F)) (RatFunc (RatFunc F)) ?_
      have hsum : x.1 + y.1 = φ (x.1.num * y.1.denom + y.1.num * x.1.denom) /
          φ (x.1.denom * y.1.denom) := by
        conv_lhs => rw [← RatFunc.num_div_denom x.1, ← RatFunc.num_div_denom y.1]
        change φ x.1.num / φ x.1.denom + φ y.1.num / φ y.1.denom = _
        rw [div_add_div _ _ hx0 hy0, map_add, map_mul, map_mul, map_mul]
        congr 1; ring
      have hsum' : φ (x.1 + y.1).num / φ (x.1 + y.1).denom =
          φ (x.1.num * y.1.denom + y.1.num * x.1.denom) / φ (x.1.denom * y.1.denom) := by
        rw [RatFunc.num_div_denom, hsum]
      have hden0 : φ (x.1 + y.1).denom ≠ 0 := by
        rw [ne_eq, map_eq_zero_iff _
          (IsFractionRing.injective (Polynomial (RatFunc F)) (RatFunc (RatFunc F)))]
        exact (x.1 + y.1).denom_ne_zero
      simpa [φ, map_mul] using (div_eq_div_iff hden0 hxy0).mp hsum'
    have heval := congrArg (Polynomial.eval α) heq
    simp only [Polynomial.eval_mul, Polynomial.eval_add] at heval
    have hsumα : (x.1 + y.1).denom.eval α ≠ 0 := (evalRatSubring α).add_mem x.2 y.2
    rw [div_add_div _ _ x.2 y.2]
    simpa [mul_comm] using (div_eq_div_iff hsumα (mul_ne_zero x.2 y.2)).mpr heval
  map_mul' x y := by
    let φ : Polynomial (RatFunc F) →+* RatFunc (RatFunc F) := algebraMap _ _
    have hx0 : φ x.1.denom ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _
        (IsFractionRing.injective (Polynomial (RatFunc F)) (RatFunc (RatFunc F)))]
      exact x.1.denom_ne_zero
    have hy0 : φ y.1.denom ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _
        (IsFractionRing.injective (Polynomial (RatFunc F)) (RatFunc (RatFunc F)))]
      exact y.1.denom_ne_zero
    have hxy0 : φ (x.1.denom * y.1.denom) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hx0 hy0
    have heq : (x.1 * y.1).num * (x.1.denom * y.1.denom) =
        (x.1.num * y.1.num) * (x.1 * y.1).denom := by
      refine IsFractionRing.injective (Polynomial (RatFunc F)) (RatFunc (RatFunc F)) ?_
      have hprod : x.1 * y.1 = φ (x.1.num * y.1.num) / φ (x.1.denom * y.1.denom) := by
        conv_lhs => rw [← RatFunc.num_div_denom x.1, ← RatFunc.num_div_denom y.1]
        change (φ x.1.num / φ x.1.denom) * (φ y.1.num / φ y.1.denom) = _
        rw [div_mul_div_comm, map_mul, map_mul]
      have hprod' : φ (x.1 * y.1).num / φ (x.1 * y.1).denom =
          φ (x.1.num * y.1.num) / φ (x.1.denom * y.1.denom) := by
        rw [RatFunc.num_div_denom, hprod]
      have hden0 : φ (x.1 * y.1).denom ≠ 0 := by
        rw [ne_eq, map_eq_zero_iff _
          (IsFractionRing.injective (Polynomial (RatFunc F)) (RatFunc (RatFunc F)))]
        exact (x.1 * y.1).denom_ne_zero
      simpa [φ, map_mul] using (div_eq_div_iff hden0 hxy0).mp hprod'
    have heval := congrArg (Polynomial.eval α) heq
    simp only [Polynomial.eval_mul] at heval
    have hprodα : (x.1 * y.1).denom.eval α ≠ 0 := (evalRatSubring α).mul_mem x.2 y.2
    rw [div_mul_div_comm]
    exact (div_eq_div_iff hprodα (mul_ne_zero x.2 y.2)).mpr heval

private lemma evalRatHom_toSubring {F : Type u} [Field F] (α c : RatFunc F) :
    evalRatHom α (toEvalRatSubring α c) = c := by
  dsimp only [evalRatHom, toEvalRatSubring]
  have hden0 : algebraMap (Polynomial (RatFunc F)) (RatFunc (RatFunc F))
      (algebraMap (RatFunc F) (RatFunc (RatFunc F)) c).denom ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _
      (IsFractionRing.injective (Polynomial (RatFunc F)) (RatFunc (RatFunc F)))]
    exact (algebraMap (RatFunc F) (RatFunc (RatFunc F)) c).denom_ne_zero
  have heq : (algebraMap (RatFunc F) (RatFunc (RatFunc F)) c).num =
      Polynomial.C c * (algebraMap (RatFunc F) (RatFunc (RatFunc F)) c).denom := by
    refine IsFractionRing.injective (Polynomial (RatFunc F)) (RatFunc (RatFunc F)) ?_
    have h1 : algebraMap (Polynomial (RatFunc F)) (RatFunc (RatFunc F))
        (algebraMap (RatFunc F) (RatFunc (RatFunc F)) c).num /
        algebraMap (Polynomial (RatFunc F)) (RatFunc (RatFunc F))
          (algebraMap (RatFunc F) (RatFunc (RatFunc F)) c).denom =
        algebraMap (Polynomial (RatFunc F)) (RatFunc (RatFunc F)) (Polynomial.C c) := by
      rw [RatFunc.num_div_denom]; rfl
    rw [map_mul]; exact (div_eq_iff hden0).mp h1
  have heval := congrArg (Polynomial.eval α) heq
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at heval
  exact (div_eq_iff (algebraMap_mem_evalRatSubring α c)).mpr heval

private lemma evalRatHom_eps {F : Type u} [Field F] (α : RatFunc F) :
    evalRatHom α ⟨eps (RatFunc F), eps_mem_evalRatSubring α⟩ = α := by
  dsimp only [evalRatHom]
  have hden0 : algebraMap (Polynomial (RatFunc F)) (RatFunc (RatFunc F))
      (eps (RatFunc F)).denom ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _
      (IsFractionRing.injective (Polynomial (RatFunc F)) (RatFunc (RatFunc F)))]
    exact (eps (RatFunc F)).denom_ne_zero
  have heq : (eps (RatFunc F)).num = Polynomial.X * (eps (RatFunc F)).denom := by
    refine IsFractionRing.injective (Polynomial (RatFunc F)) (RatFunc (RatFunc F)) ?_
    have h1 : algebraMap (Polynomial (RatFunc F)) (RatFunc (RatFunc F)) (eps (RatFunc F)).num /
        algebraMap (Polynomial (RatFunc F)) (RatFunc (RatFunc F)) (eps (RatFunc F)).denom =
        algebraMap (Polynomial (RatFunc F)) (RatFunc (RatFunc F)) Polynomial.X := by
      rw [RatFunc.num_div_denom, eps_eq]
    rw [map_mul]; exact (div_eq_iff hden0).mp h1
  have heval := congrArg (Polynomial.eval α) heq
  simp only [Polynomial.eval_mul, Polynomial.eval_X] at heval
  exact (div_eq_iff (eps_mem_evalRatSubring α)).mpr heval

private lemma exists_denom_clearing_poly_pair {F : Type u} [Field F] {v e : ℕ}
    (ds₁ ds₂ : Fin (e + 1) → MvPolynomial (Fin v) (RatFunc F)) :
    ∃ Q : Polynomial F, Q ≠ 0 ∧
      (∀ j : Fin (e + 1), ∃ P : MvPolynomial (Fin v) (Polynomial F),
        MvPolynomial.C (algebraMap (Polynomial F) (RatFunc F) Q) * ds₁ j =
          MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F)) P) ∧
      (∀ j : Fin (e + 1), ∃ P : MvPolynomial (Fin v) (Polynomial F),
        MvPolynomial.C (algebraMap (Polynomial F) (RatFunc F) Q) * ds₂ j =
          MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F)) P) := by
  classical
  let Q₁ : Polynomial F := ∏ j : Fin (e + 1), ∏ m ∈ (ds₁ j).support, ((ds₁ j).coeff m).denom
  let Q₂ : Polynomial F := ∏ j : Fin (e + 1), ∏ m ∈ (ds₂ j).support, ((ds₂ j).coeff m).denom
  let Q : Polynomial F := Q₁ * Q₂
  have hQ₁ : Q₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ RatFunc.denom_ne_zero _
  have hQ₂ : Q₂ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ RatFunc.denom_ne_zero _
  have hQ : Q ≠ 0 := mul_ne_zero hQ₁ hQ₂
  have hclear : ∀ (ds : Fin (e + 1) → MvPolynomial (Fin v) (RatFunc F)),
      (∀ j m, m ∈ (ds j).support → ((ds j).coeff m).denom ∣ Q) →
      ∀ j : Fin (e + 1), ∃ P : MvPolynomial (Fin v) (Polynomial F),
        MvPolynomial.C (algebraMap (Polynomial F) (RatFunc F) Q) * ds j =
          MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F)) P := by
    intro ds hdvd j
    let cPoly : (Fin v →₀ ℕ) → Polynomial F := fun m ↦
      if m ∈ (ds j).support then ((ds j).coeff m).num * (Q / ((ds j).coeff m).denom) else 0
    let P : MvPolynomial (Fin v) (Polynomial F) :=
      ∑ m ∈ (ds j).support, MvPolynomial.monomial m (cPoly m)
    refine ⟨P, ?_⟩
    ext m
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    by_cases hm : m ∈ (ds j).support
    · simp only [hm, ↓reduceIte, cPoly]
      obtain ⟨R, hR⟩ := hdvd j m hm
      have hmul_div : Q / ((ds j).coeff m).denom = R := by
        rw [hR, mul_div_cancel_left₀ _ ((ds j).coeff m).denom_ne_zero]
      rw [hmul_div, hR, map_mul, map_mul]
      have hden0 : algebraMap (Polynomial F) (RatFunc F) ((ds j).coeff m).denom ≠ 0 := by
        rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))]
        exact ((ds j).coeff m).denom_ne_zero
      conv_lhs => rhs; rw [← RatFunc.num_div_denom ((ds j).coeff m)]
      rw [mul_comm (algebraMap _ _ ((ds j).coeff m).denom) (algebraMap _ _ R), mul_assoc,
        mul_div_cancel₀ _ hden0, mul_comm]
    · simp only [hm, ↓reduceIte, map_zero]
      rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]
  refine ⟨Q, hQ,
    hclear ds₁ (fun j m hm ↦ dvd_mul_of_dvd_left
      (dvd_trans (Finset.dvd_prod_of_mem (fun m ↦ ((ds₁ j).coeff m).denom) hm)
        (Finset.dvd_prod_of_mem (fun j ↦ ∏ m ∈ (ds₁ j).support, ((ds₁ j).coeff m).denom)
          (Finset.mem_univ j))) _),
    hclear ds₂ (fun j m hm ↦ dvd_mul_of_dvd_right
      (dvd_trans (Finset.dvd_prod_of_mem (fun m ↦ ((ds₂ j).coeff m).denom) hm)
        (Finset.dvd_prod_of_mem (fun j ↦ ∏ m ∈ (ds₂ j).support, ((ds₂ j).coeff m).denom)
          (Finset.mem_univ j))) _)⟩

private lemma matMap_mul {A B H : Type*} [Semiring A] [Semiring B]
    [FunLike H A B] [RingHomClass H A B] {k : ℕ} (φ : H)
    (M N : Matrix (Fin k) (Fin k) A) :
    (M * N).map φ = M.map φ * N.map φ :=
  Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, map_sum, map_mul]

private noncomputable def mapAffineRingHom {A B : Type*} [CommSemiring A] [CommSemiring B]
    {σ : Type*} (φ : A →+* B) (L : AffineForm A σ) : AffineForm B σ :=
  ⟨φ L.const, L.linear.mapRange φ (map_zero φ)⟩

private lemma toMvPolynomial_mapAffineRingHom {A B : Type*} [CommSemiring A] [CommSemiring B]
    {σ : Type*} (φ : A →+* B) (L : AffineForm A σ) :
    (mapAffineRingHom φ L).toMvPolynomial = MvPolynomial.map φ L.toMvPolynomial := by
  rw [AffineForm.toMvPolynomial_mk, AffineForm.toMvPolynomial_mk, map_add, MvPolynomial.map_C]
  congr 1; dsimp only [mapAffineRingHom]
  rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
  simp only [Finsupp.sum, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]

private lemma prod_map_mapAffineRingHom {R S : Type*} [CommSemiring R] [CommSemiring S] {v : ℕ}
    (φ : R →+* S) (L : List (Matrix (Fin 2) (Fin 2) (AffineForm R (Fin v)))) :
    ((L.map (Matrix.map · (mapAffineRingHom φ))).map LayeredABP.layerMatrix).prod =
      ((L.map LayeredABP.layerMatrix).prod).map (MvPolynomial.map φ) := by
  induction L with
  | nil => exact Matrix.ext fun a b ↦ by fin_cases a <;> fin_cases b <;> simp
  | cons A As ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih, matMap_mul]
    congr 1; exact Matrix.ext fun a b ↦ toMvPolynomial_mapAffineRingHom _ (A a b)

private lemma satisfiesLabel_wst_mapAffineRingHom {A B : Type*} [CommSemiring A] [CommSemiring B]
    {σ : Type*} (φ : A →+* B) {L : AffineForm A σ} (hL : SatisfiesLabel .wst L) :
    SatisfiesLabel .wst (mapAffineRingHom φ L) := by
  rw [satisfiesLabel_wst_iff] at hL ⊢
  rcases hL with h0 | ⟨x, hc, hlin⟩
  · exact Or.inl (by simp [mapAffineRingHom, h0])
  · exact Or.inr ⟨x, by simp [mapAffineRingHom, hc],
      by simp [mapAffineRingHom, hlin, Finsupp.mapRange_single]⟩

private lemma polyApprox_tail_expansion {F : Type u} [Field F] {v : ℕ} (k : ℕ)
    (P : MvPolynomial (Fin v) (Polynomial F)) :
    ∃ M : ℕ, ∃ ts : Fin (k + M + 1) → MvPolynomial (Fin v) F,
      (∀ r : Fin (k + M + 1), r.val < k → ts r = 0) ∧
      MvPolynomial.C (eps F ^ k) * MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F)) P =
        ∑ r : Fin (k + M + 1),
          MvPolynomial.C (eps F ^ r.val) * MvPolynomial.map (algebraMap F (RatFunc F)) (ts r) := by
  classical
  let M : ℕ := P.support.sup fun m ↦ (P.coeff m).natDegree
  let ts : Fin (k + M + 1) → MvPolynomial (Fin v) F := fun r ↦
    if k ≤ r.val then ∑ m ∈ P.support, MvPolynomial.monomial m ((P.coeff m).coeff (r.val - k))
    else 0
  refine ⟨M, ts, fun r hr ↦ by simp [ts, Nat.not_le_of_lt hr], ?_⟩
  ext m
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, ts]
  by_cases hm : m ∈ P.support
  · have hm_deg : (P.coeff m).natDegree ≤ M :=
      Finset.le_sup (f := fun m ↦ (P.coeff m).natDegree) hm
    have hcoeff_eq : algebraMap (Polynomial F) (RatFunc F) (P.coeff m) =
        ∑ j : Fin (M + 1), eps F ^ j.val *
          algebraMap F (RatFunc F) ((P.coeff m).coeff j.val) := by
      conv_lhs => rw [Polynomial.as_sum_range' (P.coeff m) (M + 1) (by omega)]
      rw [map_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, eps_eq,
        ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply F (Polynomial F) (RatFunc F), mul_comm]
    rw [hcoeff_eq, Finset.mul_sum]
    have hleft : (∑ j : Fin (M + 1), eps F ^ k * (eps F ^ j.val *
          algebraMap F (RatFunc F) ((P.coeff m).coeff j.val))) =
        ∑ r : Fin (k + M + 1), if k ≤ r.val then
          eps F ^ r.val * algebraMap F (RatFunc F) ((P.coeff m).coeff (r.val - k)) else 0 := by
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun r hr ↦ ⟨r.val - k, by
          have := (Finset.mem_filter.mp hr).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb hab ↦ by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          ext; have := congrArg Fin.val hab; dsimp at this; omega)
        (fun j _ ↦ ⟨⟨k + j.val, by have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; simp⟩)
        (fun r hr ↦ by
          have hr' := (Finset.mem_filter.mp hr).2
          dsimp; rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hr'])
    rw [hleft]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hr
    · simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
        Finset.sum_ite_eq', hm, ↓reduceIte]
    · simp
  · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero, mul_zero]
    symm; refine Finset.sum_eq_zero fun r _ ↦ ?_
    split_ifs
    · simp [MvPolynomial.coeff_monomial, hm]
    · simp

private lemma approxPoly_add_sum_tail {F : Type u} [Field F] {v : ℕ}
    {f₀ : MvPolynomial (Fin v) F} {e₁ : ℕ} {g₀ : MvPolynomial (Fin v) (RatFunc F)}
    (hg₀ : ApproxPoly f₀ e₁ g₀)
    {m : ℕ} (hs : Fin m → MvPolynomial (Fin v) (RatFunc F))
    (htail : ∀ i : Fin m, ∃ E : ℕ, ∃ ts : Fin (E + 1) → MvPolynomial (Fin v) F,
      (∀ r : Fin (E + 1), r.val ≤ e₁ → ts r = 0) ∧
      hs i = ∑ r : Fin (E + 1),
        MvPolynomial.C (eps F ^ r.val) * MvPolynomial.map (algebraMap F (RatFunc F)) (ts r)) :
    ∃ E : ℕ, ApproxPoly f₀ E (g₀ + ∑ i : Fin m, hs i) := by
  classical
  choose Es tss hzero hseq using htail
  let E : ℕ := max e₁ (Finset.univ.sup Es)
  let pad : ∀ (d : ℕ) (cs : Fin (d + 1) → MvPolynomial (Fin v) F) (hd : d ≤ E),
      Fin (E + 1) → MvPolynomial (Fin v) F := fun d cs _ r ↦
    if h : r.val ≤ d then cs ⟨r.val, Nat.lt_succ_of_le h⟩ else 0
  have hpad_sum : ∀ (d : ℕ) (cs : Fin (d + 1) → MvPolynomial (Fin v) F) (hd : d ≤ E),
      (∑ r : Fin (d + 1),
        MvPolynomial.C (eps F ^ r.val) * MvPolynomial.map (algebraMap F (RatFunc F)) (cs r)) =
      ∑ r : Fin (E + 1),
        MvPolynomial.C (eps F ^ r.val) *
          MvPolynomial.map (algebraMap F (RatFunc F)) (pad d cs hd r) := by
    intro d cs hd
    symm
    have hsplit : (∑ r : Fin (E + 1),
        MvPolynomial.C (eps F ^ r.val) *
          MvPolynomial.map (algebraMap F (RatFunc F)) (pad d cs hd r)) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (E + 1) ↦ r.val ≤ d),
          MvPolynomial.C (eps F ^ r.val) *
            MvPolynomial.map (algebraMap F (RatFunc F)) (pad d cs hd r) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
      have hnot : ¬ r.val ≤ d := fun hle ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      simp [pad, hnot]
    rw [hsplit]
    refine Finset.sum_bij (fun r hr ↦ ⟨r.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hr).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ by ext; simpa using congrArg Fin.val h)
      (fun r _ ↦ ⟨⟨r.val, by have := r.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := r.isLt; omega⟩, by ext; rfl⟩)
      (fun r hr ↦ by simp [pad, (Finset.mem_filter.mp hr).2])
  obtain ⟨cs₀, hcs₀0, hg₀_eq⟩ := approxPoly_iff.mp hg₀
  have hle_e₁ : e₁ ≤ E := le_max_left _ _
  have hle_Es : ∀ i : Fin m, Es i ≤ E := fun i ↦
    le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _)
  let cs : Fin (E + 1) → MvPolynomial (Fin v) F := fun r ↦
    pad e₁ cs₀ hle_e₁ r + ∑ i : Fin m, pad (Es i) (tss i) (hle_Es i) r
  refine ⟨E, approxPoly_iff.mpr ⟨cs, ?_, ?_⟩⟩
  · have hz : ∀ i : Fin m, pad (Es i) (tss i) (hle_Es i) 0 = 0 := fun i ↦ by
      dsimp only [pad]
      split_ifs with h
      · exact hzero i ⟨0, Nat.lt_succ_of_le h⟩ (Nat.zero_le _)
      · rfl
    have hpad0 : pad e₁ cs₀ hle_e₁ 0 = f₀ := by
      dsimp only [pad]
      split_ifs with h
      · exact hcs₀0
      · exact absurd (Nat.zero_le e₁) h
    simp only [cs, hpad0, hz, Finset.sum_const_zero, add_zero]
  · rw [hg₀_eq, hpad_sum e₁ cs₀ hle_e₁]
    have hsum_hs : (∑ i : Fin m, hs i) = ∑ r : Fin (E + 1),
        MvPolynomial.C (eps F ^ r.val) * MvPolynomial.map (algebraMap F (RatFunc F))
          (∑ i : Fin m, pad (Es i) (tss i) (hle_Es i) r) := by
      calc (∑ i : Fin m, hs i)
          = ∑ i : Fin m, ∑ r : Fin (E + 1), MvPolynomial.C (eps F ^ r.val) *
              MvPolynomial.map (algebraMap F (RatFunc F))
                (pad (Es i) (tss i) (hle_Es i) r) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hseq i, hpad_sum (Es i) (tss i) (hle_Es i)]
        _ = ∑ r : Fin (E + 1), ∑ i : Fin m, MvPolynomial.C (eps F ^ r.val) *
              MvPolynomial.map (algebraMap F (RatFunc F))
                (pad (Es i) (tss i) (hle_Es i) r) := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp [map_sum, Finset.mul_sum]
    rw [hsum_hs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [cs, map_add, mul_add]

private lemma approxClosure_VPe_primQMat_odd {F : Type u} [Field F] (hchar : ringChar F ≠ 2)
    {f : PolynomialFamily F} (hf : f ∈ approxClosure VPe F) :
    ∃ (L : ℕ → ℕ), PolynomiallyBounded L ∧
      ∀ n, ∃ (Ms : List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin (f.vars n)))))
        (e₀ e₁ : ℕ), (∀ M ∈ Ms, IsPrimitiveQMat M) ∧ Ms.length % 2 = 1 ∧ Ms.length ≤ L n ∧
        ApproxPoly (f.poly n) e₀ ((Ms.map LayeredABP.layerMatrix).prod 0 0) ∧
        ApproxPoly (f.poly n) e₁ (Matrix.trace (Ms.map LayeredABP.layerMatrix).prod) := by
  classical
  obtain ⟨e₁, g, hg, hv, happ⟩ := hf
  have hchar_rat := ringChar_ratFunc_ne_two hchar
  obtain ⟨L, e₂, hL, _, hMs_rat⟩ := proposition_3_6 hchar_rat hg
  refine ⟨L, hL, fun n ↦ ?_⟩
  obtain ⟨Ms₂, hMs₂_prim, hMs₂_odd, hMs₂_len, hQ₂⟩ := hMs_rat n
  let renForm : AffineForm (RatFunc (RatFunc F)) (Fin (g.vars n)) →
      AffineForm (RatFunc (RatFunc F)) (Fin (f.vars n)) :=
    AffineForm.rename (Fin.cast (hv n))
  let Ms₂' : List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc (RatFunc F)) (Fin (f.vars n)))) :=
    Ms₂.map (Matrix.map · renForm)
  have hMs₂'_prim : ∀ M ∈ Ms₂', IsPrimitiveQMat M := fun M hM ↦ by
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hM
    obtain ⟨L₀, hL₀, rfl⟩ := hMs₂_prim N hN
    have hconst_ren : ∀ c : RatFunc (RatFunc F),
        renForm (affineConst c) = affineConst c := fun c ↦ by
      refine affineForm_toMvPolynomial_injective ?_
      rw [AffineForm.toMvPolynomial_rename, toMvPolynomial_affineConst, MvPolynomial.rename_C,
        toMvPolynomial_affineConst]
    refine ⟨renForm L₀, ?_, Matrix.ext fun i j ↦ ?_⟩
    · rw [satisfiesLabel_wst_iff] at hL₀ ⊢
      rcases hL₀ with h0 | ⟨x, hc, hlin⟩
      · have hL₀_eq : L₀ = affineConst L₀.const := AffineForm.ext rfl (by simp [h0])
        have hren_eq : renForm L₀ = affineConst L₀.const := by rw [hL₀_eq, hconst_ren]; rfl
        rw [hren_eq]; exact Or.inl rfl
      · have hL₀_eq : L₀ = affineVar x := AffineForm.ext (by simp [hc]) (by simp [hlin])
        have hren_eq : renForm L₀ = affineVar (Fin.cast (hv n) x) := by
          refine affineForm_toMvPolynomial_injective ?_
          rw [hL₀_eq, AffineForm.toMvPolynomial_rename, toMvPolynomial_affineVar,
            MvPolynomial.rename_X, toMvPolynomial_affineVar]
        rw [hren_eq]; exact Or.inr ⟨Fin.cast (hv n) x, rfl, rfl⟩
    · fin_cases i <;> fin_cases j
      · rfl
      · exact hconst_ren 1
      · exact hconst_ren 1
      · exact hconst_ren 0
  have hMs₂'_prod : (Ms₂'.map LayeredABP.layerMatrix).prod =
      ((Ms₂.map LayeredABP.layerMatrix).prod).map (MvPolynomial.rename (Fin.cast (hv n))) := by
    clear hMs₂_prim hMs₂_odd hMs₂_len hQ₂ hMs₂'_prim
    dsimp only [Ms₂']
    induction Ms₂ with
    | nil => exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
    | cons M Ms ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [ih, matMap_mul]
      congr 1; exact Matrix.ext fun i j ↦ AffineForm.toMvPolynomial_rename _ _
  obtain ⟨cs00, hcs00_0, -, hcs00_eq⟩ := hQ₂ 0 0
  obtain ⟨cs11, hcs11_0, -, hcs11_eq⟩ := hQ₂ 1 1
  let ds00 : Fin (e₂ n + 1) → MvPolynomial (Fin (f.vars n)) (RatFunc F) :=
    fun j ↦ MvPolynomial.rename (Fin.cast (hv n)) (cs00 j)
  let ds11 : Fin (e₂ n + 1) → MvPolynomial (Fin (f.vars n)) (RatFunc F) :=
    fun j ↦ MvPolynomial.rename (Fin.cast (hv n)) (cs11 j)
  obtain ⟨Q, hQ_ne, hQ_00, hQ_11⟩ := exists_denom_clearing_poly_pair ds00 ds11
  let collectForm (L : AffineForm (RatFunc (RatFunc F)) (Fin (f.vars n))) :
      Finset (RatFunc (RatFunc F)) :=
    {L.const} ∪ Finset.image L.linear Finset.univ
  let S : Finset (RatFunc (RatFunc F)) := Ms₂'.foldr (fun M acc ↦
    (Finset.univ.biUnion fun i ↦ Finset.univ.biUnion fun j ↦ collectForm (M i j)) ∪ acc) ∅
  let bad : Finset (RatFunc F) := S.biUnion fun r ↦ r.denom.roots.toFinset
  have hinjK : Function.Injective (fun K : ℕ ↦
      eps F ^ K * algebraMap (Polynomial F) (RatFunc F) Q) := by
    intro a b hab
    have hQa : algebraMap (Polynomial F) (RatFunc F) Q ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))]
      exact hQ_ne
    have heq := mul_right_cancel₀ hQa hab
    by_contra hne
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hpow1 : eps F ^ (b - a) = 1 := by
        have hmul : eps F ^ a * 1 = eps F ^ a * eps F ^ (b - a) := by
          rw [mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]; exact heq
        exact (mul_left_cancel₀ (pow_ne_zero a (eps_ne_zero F)) hmul).symm
      have hX_pow : (Polynomial.X : Polynomial F) ^ (b - a) = 1 := by
        refine IsFractionRing.injective (Polynomial F) (RatFunc F) ?_
        rw [map_pow, map_one, ← eps_eq, hpow1]
      have hdeg := congrArg Polynomial.natDegree hX_pow
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
      omega
    · exact hne rfl
    · have hpow1 : eps F ^ (a - b) = 1 := by
        have hmul : eps F ^ b * 1 = eps F ^ b * eps F ^ (a - b) := by
          rw [mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]; exact heq.symm
        exact (mul_left_cancel₀ (pow_ne_zero b (eps_ne_zero F)) hmul).symm
      have hX_pow : (Polynomial.X : Polynomial F) ^ (a - b) = 1 := by
        refine IsFractionRing.injective (Polynomial F) (RatFunc F) ?_
        rw [map_pow, map_one, ← eps_eq, hpow1]
      have hdeg := congrArg Polynomial.natDegree hX_pow
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
      omega
  obtain ⟨m_off, hm_off⟩ := Infinite.exists_notMem_finset
    (bad.preimage (fun K : ℕ ↦ eps F ^ (e₁ n + 1 + K) *
      algebraMap (Polynomial F) (RatFunc F) Q) fun a _ b _ h ↦ by
      have := hinjK h; omega)
  let K : ℕ := e₁ n + 1 + m_off
  have hK_gt : e₁ n < K := by omega
  have hK_notMem : (eps F ^ K * algebraMap (Polynomial F) (RatFunc F) Q) ∉ bad :=
    fun h ↦ hm_off (Finset.mem_preimage.mpr h)
  let α : RatFunc F := eps F ^ K * algebraMap (Polynomial F) (RatFunc F) Q
  have hmem_S : ∀ r ∈ S, r ∈ evalRatSubring α := fun r hr h0 ↦
    hK_notMem (Finset.mem_biUnion.mpr
      ⟨r, hr, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots r.denom_ne_zero).mpr h0)⟩)
  have hmem_Ms₂' : ∀ M ∈ Ms₂', ∀ i j,
      (M i j).const ∈ evalRatSubring α ∧ ∀ x, (M i j).linear x ∈ evalRatSubring α := by
    have hsub_list : ∀ L : List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc (RatFunc F))
        (Fin (f.vars n)))),
        ∀ M ∈ L, ∀ i j, ∀ r ∈ collectForm (M i j),
          r ∈ L.foldr (fun M acc ↦ (Finset.univ.biUnion fun i ↦
            Finset.univ.biUnion fun j ↦ collectForm (M i j)) ∪ acc) ∅ := by
      intro L M hM i j r hr
      induction L with
      | nil => cases hM
      | cons A As ih =>
        rcases List.mem_cons.mp hM with rfl | hM'
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hr⟩⟩)
        · exact Finset.mem_union_right _ (ih hM')
    intro M hM i j
    exact ⟨hmem_S _ (hsub_list Ms₂' M hM i j _ (Finset.mem_union_left _
        (Finset.mem_singleton_self _))),
      fun x ↦ hmem_S _ (hsub_list Ms₂' M hM i j _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ x))))⟩
  let liftMat (M : Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc (RatFunc F)) (Fin (f.vars n)))) :
      Matrix (Fin 2) (Fin 2) (AffineForm (evalRatSubring α) (Fin (f.vars n))) :=
    if h : M ∈ Ms₂' then
      Matrix.of fun i j ↦ ⟨⟨(M i j).const, (hmem_Ms₂' M h i j).1⟩,
        Finsupp.equivFunOnFinite.symm fun x ↦ ⟨(M i j).linear x, (hmem_Ms₂' M h i j).2 x⟩⟩
    else 0
  let Ms_sub := Ms₂'.map liftMat
  let Ms := Ms_sub.map (Matrix.map · (mapAffineRingHom (evalRatHom α)))
  have hMs_back : Ms_sub.map (Matrix.map · (mapAffineRingHom (evalRatSubring α).subtype)) =
      Ms₂' := by
    have : ∀ M ∈ Ms₂', Matrix.map (liftMat M) (mapAffineRingHom (evalRatSubring α).subtype) = M :=
      fun M hM ↦ Matrix.ext fun i j ↦ by
        simp only [Matrix.map_apply, liftMat, hM, ↓reduceDIte, mapAffineRingHom]
        exact AffineForm.ext rfl (Finsupp.ext fun x ↦ by simp)
    rw [List.map_map]
    exact List.map_congr_left (fun M hM ↦ this M hM) |>.trans (List.map_id' _)
  have hMs_prim : ∀ M ∈ Ms, IsPrimitiveQMat M := fun M hM ↦ by
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hM
    obtain ⟨M₀, hM₀, rfl⟩ := List.mem_map.mp hN
    have hM₀' := hMs₂'_prim M₀ hM₀
    obtain ⟨L₀, hL₀, hM₀_eq⟩ := hM₀'
    have hsub_prim : IsPrimitiveQMat (liftMat M₀) := by
      have hinj := (evalRatSubring α).subtype_injective
      have hback : Matrix.map (liftMat M₀) (mapAffineRingHom (evalRatSubring α).subtype) = M₀ := by
        refine Matrix.ext fun i j ↦ AffineForm.ext ?_ (Finsupp.ext fun x ↦ ?_)
        · simp [liftMat, hM₀, mapAffineRingHom]
        · simp [liftMat, hM₀, mapAffineRingHom]
      refine ⟨(liftMat M₀) 0 0, ?_, ?_⟩
      · rw [satisfiesLabel_wst_iff] at hL₀ ⊢
        have h00_sub : mapAffineRingHom (evalRatSubring α).subtype ((liftMat M₀) 0 0) = L₀ := by
          have := congrFun (congrFun hback 0) 0
          simpa [hM₀_eq] using this
        rcases hL₀ with h0 | ⟨x, hc, hlin⟩
        · refine Or.inl ?_
          ext y
          have hy := congrFun (congrArg (fun q : AffineForm _ _ ↦
            DFunLike.coe q.linear) h00_sub) y
          have hy0 := congrFun (congrArg DFunLike.coe h0) y
          simp only [mapAffineRingHom, Subring.coe_subtype, Finsupp.mapRange_apply] at hy
          change ((liftMat M₀ 0 0).linear y).1 = (0 : RatFunc (RatFunc F))
          rw [hy, hy0]; rfl
        · refine Or.inr ⟨x, hinj (by
            have := congrArg AffineForm.const h00_sub
            simpa [mapAffineRingHom] using this.trans hc),
            ?_⟩
          ext y
          have hy := congrFun (congrArg (fun q : AffineForm _ _ ↦ DFunLike.coe q.linear) h00_sub) y
          have hy' := congrFun (congrArg DFunLike.coe hlin) y
          simp only [mapAffineRingHom, Subring.coe_subtype, Finsupp.mapRange_apply] at hy
          have hy'' : ((liftMat M₀ 0 0).linear y).1 =
              (Finsupp.single x (1 : RatFunc (RatFunc F))) y :=
            hy.trans hy'
          change ((liftMat M₀ 0 0).linear y).1 = ((Finsupp.single x (1 : evalRatSubring α)) y).1
          rw [hy'']; simp only [Finsupp.single_apply]; split_ifs <;> rfl
      · refine Matrix.ext fun i j ↦ AffineForm.ext ?_ (Finsupp.ext fun y ↦ ?_)
        · apply hinj
          have h1 : (evalRatSubring α).subtype (liftMat M₀ i j).const = (M₀ i j).const := by
            have := congrFun (congrFun hback i) j
            simpa [mapAffineRingHom] using congrArg AffineForm.const this
          have h00_sub : mapAffineRingHom (evalRatSubring α).subtype ((liftMat M₀) 0 0) = L₀ := by
            have := congrFun (congrFun hback 0) 0; simpa [hM₀_eq] using this
          rw [h1]
          have hM₀_ij : M₀ i j = !![L₀, affineConst 1; affineConst 1, affineConst 0] i j := by
            rw [hM₀_eq]
          rw [hM₀_ij]
          fin_cases i <;> fin_cases j <;> simp [← h00_sub, mapAffineRingHom]
        · apply hinj
          have h1 : (evalRatSubring α).subtype ((liftMat M₀ i j).linear y) = (M₀ i j).linear y := by
            have := congrFun (congrFun hback i) j
            simpa [mapAffineRingHom, Finsupp.mapRange_apply] using
              congrFun (congrArg (fun q : AffineForm _ _ ↦ DFunLike.coe q.linear) this) y
          have h00_sub : mapAffineRingHom (evalRatSubring α).subtype ((liftMat M₀) 0 0) = L₀ := by
            have := congrFun (congrFun hback 0) 0; simpa [hM₀_eq] using this
          rw [h1]
          have hM₀_ij : M₀ i j = !![L₀, affineConst 1; affineConst 1, affineConst 0] i j := by
            rw [hM₀_eq]
          rw [hM₀_ij]
          fin_cases i <;> fin_cases j <;> simp [← h00_sub, mapAffineRingHom]
    obtain ⟨Lsub, hLsub, hlift_eq⟩ := hsub_prim
    refine ⟨mapAffineRingHom (evalRatHom α) Lsub,
      satisfiesLabel_wst_mapAffineRingHom (evalRatHom α) hLsub, ?_⟩
    rw [hlift_eq]
    refine Matrix.ext fun i j ↦ AffineForm.ext ?_ (Finsupp.ext fun y ↦ ?_)
    · fin_cases i <;> fin_cases j <;> simp [mapAffineRingHom]
    · fin_cases i <;> fin_cases j <;> simp [mapAffineRingHom]
  let epsSub : evalRatSubring α := ⟨eps (RatFunc F), eps_mem_evalRatSubring α⟩
  have hprod_sub : ∀ (i j : Fin 2),
      MvPolynomial.map (evalRatSubring α).subtype
        ((Ms_sub.map LayeredABP.layerMatrix).prod i j) =
      (Ms₂'.map LayeredABP.layerMatrix).prod i j := fun i j ↦ by
    have hmat := prod_map_mapAffineRingHom (evalRatSubring α).subtype Ms_sub
    rw [hMs_back] at hmat
    exact Matrix.map_apply.symm.trans (congrFun (congrFun hmat.symm i) j)
  have hprod_ev : ∀ (i j : Fin 2),
      ((Ms.map LayeredABP.layerMatrix).prod i j) =
      MvPolynomial.map (evalRatHom α) ((Ms_sub.map LayeredABP.layerMatrix).prod i j) := fun i j ↦ by
    have hmat := prod_map_mapAffineRingHom (evalRatHom α) Ms_sub
    exact congrFun (congrFun hmat i) j
  have hsub_eq_sum : ∀ (i j : Fin 2) (cs : Fin (e₂ n + 1) → MvPolynomial (Fin (g.vars n))
      (RatFunc F)),
      ((Ms₂.map LayeredABP.layerMatrix).prod i j = ∑ r : Fin (e₂ n + 1),
        MvPolynomial.C (eps (RatFunc F) ^ r.val) *
          MvPolynomial.map (algebraMap (RatFunc F) (RatFunc (RatFunc F))) (cs r)) →
      (Ms.map LayeredABP.layerMatrix).prod i j = ∑ r : Fin (e₂ n + 1),
        MvPolynomial.C (α ^ r.val) * MvPolynomial.rename (Fin.cast (hv n)) (cs r) := by
    intro i j cs hcs
    have hinj := (evalRatSubring α).subtype_injective
    let Rsub : MvPolynomial (Fin (f.vars n)) (evalRatSubring α) :=
      ∑ r : Fin (e₂ n + 1), MvPolynomial.C (epsSub ^ r.val) *
        MvPolynomial.map (toEvalRatSubring α) (MvPolynomial.rename (Fin.cast (hv n)) (cs r))
    have hsub_ij : (Ms_sub.map LayeredABP.layerMatrix).prod i j = Rsub := by
      apply MvPolynomial.map_injective (evalRatSubring α).subtype hinj
      rw [hprod_sub i j, hMs₂'_prod, Matrix.map_apply, hcs, map_sum]
      simp only [Rsub, map_sum, map_mul, MvPolynomial.map_C, map_pow, MvPolynomial.map_map,
        MvPolynomial.rename_C]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hcomp : MvPolynomial.map ((evalRatSubring α).subtype.comp (toEvalRatSubring α))
          (MvPolynomial.rename (Fin.cast (hv n)) (cs r)) =
          MvPolynomial.rename (Fin.cast (hv n))
            (MvPolynomial.map (algebraMap (RatFunc F) (RatFunc (RatFunc F))) (cs r)) := by
        rw [MvPolynomial.map_rename]; rfl
      rw [hcomp]; rfl
    rw [hprod_ev i j, hsub_ij]
    simp only [Rsub, map_sum, map_mul, MvPolynomial.map_C, map_pow, MvPolynomial.map_map]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [evalRatHom_eps]
    congr 1
    have hid : (evalRatHom α).comp (toEvalRatSubring α) = RingHom.id (RatFunc F) := by
      ext c; exact evalRatHom_toSubring α c
    rw [hid, MvPolynomial.map_id]
  have h00_ev := hsub_eq_sum 0 0 cs00 hcs00_eq
  have h11_ev := hsub_eq_sum 1 1 cs11 hcs11_eq
  have hcs00_g : MvPolynomial.rename (Fin.cast (hv n)) (cs00 0) =
      MvPolynomial.rename (Fin.cast (hv n)) (g.poly n) := by
    rw [hcs00_0, QMat_zero_zero]
  have hcs11_0' : MvPolynomial.rename (Fin.cast (hv n)) (cs11 0) = 0 := by
    rw [hcs11_0, QMat_one_one, map_zero]
  have htail : ∀ (ds : Fin (e₂ n + 1) → MvPolynomial (Fin (f.vars n)) (RatFunc F)),
      (∀ j, ∃ P : MvPolynomial (Fin (f.vars n)) (Polynomial F),
        MvPolynomial.C (algebraMap (Polynomial F) (RatFunc F) Q) * ds j =
          MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F)) P) →
      ∀ j : Fin (e₂ n), ∃ E : ℕ, ∃ ts : Fin (E + 1) → MvPolynomial (Fin (f.vars n)) F,
        (∀ r : Fin (E + 1), r.val ≤ e₁ n → ts r = 0) ∧
        MvPolynomial.C (α ^ (j.val + 1)) * ds j.succ = ∑ r : Fin (E + 1),
          MvPolynomial.C (eps F ^ r.val) * MvPolynomial.map (algebraMap F (RatFunc F)) (ts r) := by
    intro ds hQ_ds j
    obtain ⟨Pj, hPj⟩ := hQ_ds j.succ
    let Pj' : MvPolynomial (Fin (f.vars n)) (Polynomial F) := MvPolynomial.C (Q ^ j.val) * Pj
    obtain ⟨M, ts, hts0, hts_eq⟩ := polyApprox_tail_expansion (K * (j.val + 1)) Pj'
    refine ⟨K * (j.val + 1) + M, ts, fun r hr ↦ hts0 r (by
      have h1 : 1 ≤ j.val + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have hK : e₁ n + 1 ≤ K * (j.val + 1) :=
        le_trans hK_gt (Nat.le_mul_of_pos_right K (by omega))
      omega), ?_⟩
    rw [← hts_eq]
    have hα_pow : α ^ (j.val + 1) = eps F ^ (K * (j.val + 1)) *
        (algebraMap (Polynomial F) (RatFunc F) (Q ^ j.val) *
          algebraMap (Polynomial F) (RatFunc F) Q) := by
      simp only [α, mul_pow, ← pow_mul, ← map_pow, ← map_mul]; ring
    rw [hα_pow, map_mul, map_mul, mul_assoc (MvPolynomial.C (eps F ^ (K * (j.val + 1)))),
      mul_assoc (MvPolynomial.C (algebraMap _ _ (Q ^ j.val))), hPj]
    simp only [Pj', map_mul, MvPolynomial.map_C]
  have hsplit00 : (Ms.map LayeredABP.layerMatrix).prod 0 0 =
      MvPolynomial.rename (Fin.cast (hv n)) (g.poly n) +
        ∑ j : Fin (e₂ n), MvPolynomial.C (α ^ (j.val + 1)) * ds00 j.succ := by
    rw [h00_ev, Fin.sum_univ_succ, Fin.val_zero, pow_zero, map_one, one_mul, hcs00_g]
    rfl
  have hsplit_tr : Matrix.trace (Ms.map LayeredABP.layerMatrix).prod =
      MvPolynomial.rename (Fin.cast (hv n)) (g.poly n) +
        ∑ j : Fin (e₂ n), MvPolynomial.C (α ^ (j.val + 1)) * (ds00 j.succ + ds11 j.succ) := by
    rw [Matrix.trace_fin_two, h00_ev, h11_ev, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.val_zero, pow_zero, map_one, one_mul, one_mul, hcs00_g, hcs11_0', zero_add]
    rw [add_assoc]; congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [ds00, ds11]; ring
  obtain ⟨E₀, hE₀⟩ := approxPoly_add_sum_tail (happ n)
    (fun j : Fin (e₂ n) ↦ MvPolynomial.C (α ^ (j.val + 1)) * ds00 j.succ) (htail ds00 hQ_00)
  have hQ_sum : ∀ j : Fin (e₂ n + 1), ∃ P : MvPolynomial (Fin (f.vars n)) (Polynomial F),
      MvPolynomial.C (algebraMap (Polynomial F) (RatFunc F) Q) * (ds00 j + ds11 j) =
        MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F)) P := fun j ↦ by
    obtain ⟨P₁, hP₁⟩ := hQ_00 j
    obtain ⟨P₂, hP₂⟩ := hQ_11 j
    exact ⟨P₁ + P₂, by rw [mul_add, hP₁, hP₂, map_add]⟩
  obtain ⟨E₁, hE₁⟩ := approxPoly_add_sum_tail (happ n)
    (fun j : Fin (e₂ n) ↦ MvPolynomial.C (α ^ (j.val + 1)) * (ds00 j.succ + ds11 j.succ))
    (htail (fun j ↦ ds00 j + ds11 j) hQ_sum)
  rw [← hsplit00] at hE₀
  rw [← hsplit_tr] at hE₁
  refine ⟨Ms, E₀, E₁, hMs_prim, ?_, ?_, hE₀, hE₁⟩
  · simpa [Ms, Ms_sub, Ms₂'] using hMs₂_odd
  · simpa [Ms, Ms_sub, Ms₂'] using hMs₂_len

/-- **Corollary 3.8 (general `approxClosure`, wst)**: when `ringChar F ≠ 2`,
`approxClosure (VPk 2 .wst) F = approxClosure VPe F`. -/
theorem corollary_3_8_approxClosure_wst (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    approxClosure (VPk 2 .wst) F = approxClosure VPe F := by
  refine Set.Subset.antisymm
    (approxClosure_mono (fun K _ ↦ proposition_7_1 (by decide) .wst K) F) ?_
  intro f hf
  obtain ⟨L, hL, hMs⟩ := approxClosure_VPe_primQMat_odd hchar hf
  choose Ms e₀ _ hMs_prim _ hMs_len hE₀ _ using hMs
  have hfv : PolynomiallyBounded f.vars := by
    obtain ⟨_, g, hg, hv, _⟩ := hf
    have hgv := hg.1
    rwa [show g.vars = f.vars from funext hv] at hgv
  exact ⟨e₀, ⟨f.vars, fun n ↦ (qMatListToABP (Ms n)).evalPoly⟩,
    ⟨hfv, L, hL, fun n ↦ ⟨qMatListToABP (Ms n),
      qMatListToABP_hasLabelType_wst (hMs_prim n), hMs_len n, rfl⟩⟩,
    fun _ ↦ rfl, fun n ↦ by simpa [qMatListToABP_evalPoly] using hE₀ n⟩

/-- **Corollary 3.8 (general `approxClosure`, g)**: when `ringChar F ≠ 2`,
`approxClosure (VPk 2 .g) F = approxClosure VPe F`. -/
theorem corollary_3_8_approxClosure (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    approxClosure (VPk 2 .g) F = approxClosure VPe F := by
  refine Set.Subset.antisymm (approxClosure_mono (fun K _ ↦ proposition_7_1 (by decide) .g K) F) ?_
  exact (corollary_3_8_approxClosure_wst F hchar).symm.subset.trans
    (approxClosure_mono (fun K _ ↦ VPk_mono_label (by decide) K) F)

/-- **Corollary 3.8 (`polyApproxClosure`, infinite fields)**: when `ringChar F ≠ 2` and `F` is
infinite, `polyApproxClosure (VPk 2 .g) F = polyApproxClosure VPe F`. -/
theorem corollary_3_8_poly (F : Type u) [Field F] [Infinite F] (hchar : ringChar F ≠ 2) :
    polyApproxClosure (VPk 2 .g) F = polyApproxClosure VPe F := by
  refine Set.Subset.antisymm
    (polyApproxClosure_mono (fun K _ ↦ proposition_7_1 (by decide) .g K) F) ?_
  rw [proposition_8_1 F]
  exact theorem_3_1 F hchar

/-- **Corollary 3.9**: when `ringChar F ≠ 2` and `F` is infinite,
`polyApproxClosure (VPk 2 .g) F = VPe F`. -/
theorem corollary_3_9 (F : Type u) [Field F] [Infinite F] (hchar : ringChar F ≠ 2) :
    polyApproxClosure (VPk 2 .g) F = VPe F := by
  rw [corollary_3_8_poly F hchar, proposition_8_1 F]

end Corollaries3_8_3_9

/-! ### 2. Generalized Fibonacci Polynomials `F_n`, Cyclic Variants `C_n`, and Symmetry -/

section FibonacciPolynomials

/-- The generalized Fibonacci polynomial `F_n(x_0, ..., x_{n-1})`: `F_0 = 1`, `F_1 = x_0`, and
`F_{n+2} = x_{n+1} * F_{n+1} + F_n`. -/
@[expose]
noncomputable def fibPoly (F : Type*) [CommSemiring F] : ∀ n : ℕ, MvPolynomial (Fin n) F
  | 0 => 1
  | 1 => MvPolynomial.X 0
  | n + 2 =>
    MvPolynomial.X (Fin.last (n + 1)) * MvPolynomial.rename Fin.castSucc (fibPoly F (n + 1)) +
      MvPolynomial.rename (Fin.castLE (by omega)) (fibPoly F n)

@[simp]
theorem fibPoly_zero (F : Type*) [CommSemiring F] : fibPoly F 0 = 1 := rfl

@[simp]
theorem fibPoly_one (F : Type*) [CommSemiring F] : fibPoly F 1 = MvPolynomial.X 0 := rfl

theorem fibPoly_succ_succ (F : Type*) [CommSemiring F] (n : ℕ) :
    fibPoly F (n + 2) =
      MvPolynomial.X (Fin.last (n + 1)) * MvPolynomial.rename Fin.castSucc (fibPoly F (n + 1)) +
        MvPolynomial.rename (Fin.castLE (by omega)) (fibPoly F n) := rfl

/-- Ordered list `[Q(x_{n-1}), Q(x_{n-2}), ..., Q(x_0)]` of Q-matrices over `Fin n`. -/
@[expose]
noncomputable def fibMatList (F : Type*) [CommSemiring F] (n : ℕ) :
    List (Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) F)) :=
  List.ofFn fun i : Fin n ↦ QMat (MvPolynomial.X i.rev)

theorem fibMatList_eq (F : Type*) [CommSemiring F] (n : ℕ) :
    fibMatList F n = List.ofFn fun i : Fin n ↦ QMat (MvPolynomial.X i.rev) := rfl

private lemma fibMatList_succ (F : Type*) [CommSemiring F] (n : ℕ) :
    fibMatList F (n + 1) =
      QMat (MvPolynomial.X (Fin.last n)) ::
        (fibMatList F n).map (Matrix.map · (MvPolynomial.rename Fin.castSucc)) := by
  simp only [fibMatList_eq, List.ofFn_succ, Fin.rev_zero, List.map_ofFn]
  congr 1; refine congrArg List.ofFn (funext fun i ↦ ?_)
  rw [Function.comp_apply, QMat_map _ (map_zero _) (map_one _), MvPolynomial.rename_X, Fin.rev_succ]

theorem fibMatList_prod_col0 (F : Type*) [CommSemiring F] (n : ℕ) :
    (fibMatList F n).prod 0 0 = fibPoly F n ∧
      (fibMatList F (n + 1)).prod 1 0 = MvPolynomial.rename Fin.castSucc (fibPoly F n) := by
  have hstep : ∀ k : ℕ,
      ((fibMatList F k).map (Matrix.map · (MvPolynomial.rename Fin.castSucc))).prod =
        (fibMatList F k).prod.map (MvPolynomial.rename Fin.castSucc) := fun k ↦ by
    induction fibMatList F k with
    | nil => exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
    | cons M Ms ihMs => simp only [List.map_cons, List.prod_cons]; rw [ihMs, matMap_mul]
  have hcol1 : ∀ k : ℕ, (fibMatList F (k + 1)).prod 1 0 =
      MvPolynomial.rename Fin.castSucc ((fibMatList F k).prod 0 0) := fun k ↦ by
    rw [fibMatList_succ, List.prod_cons, hstep k]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => refine ⟨by simp [fibMatList_eq], by rw [hcol1 0]; simp [fibMatList_eq]⟩
    | 1 => refine ⟨by simp [fibMatList_eq], by rw [hcol1 1]; simp [fibMatList_eq]⟩
    | m + 2 =>
      have h00 : (fibMatList F (m + 2)).prod 0 0 = fibPoly F (m + 2) := by
        rw [fibMatList_succ, List.prod_cons, hstep (m + 1)]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, QMat_zero_zero,
          QMat_zero_one, one_mul]
        rw [(ih (m + 1) (by omega)).1, (ih m (by omega)).2, fibPoly_succ_succ,
          MvPolynomial.rename_rename]
        rfl
      exact ⟨h00, by rw [hcol1 (m + 2), h00]⟩

theorem fibPoly_eq_matProd (F : Type*) [CommSemiring F] (n : ℕ) :
    fibPoly F n = (fibMatList F n).prod 0 0 := (fibMatList_prod_col0 F n).1.symm

/-- The cyclically symmetric Fibonacci polynomial `C_n := trace(Q(x_{n-1}) ⋯ Q(x_0))`. -/
@[expose]
noncomputable def cycFibPoly (F : Type*) [CommSemiring F] (n : ℕ) : MvPolynomial (Fin n) F :=
  Matrix.trace (fibMatList F n).prod

theorem cycFibPoly_eq_trace (F : Type*) [CommSemiring F] (n : ℕ) :
    cycFibPoly F n = Matrix.trace (fibMatList F n).prod := rfl

private lemma list_prod_transpose {R : Type*} [CommSemiring R] {k : ℕ} :
    ∀ L : List (Matrix (Fin k) (Fin k) R),
      (L.prod)ᵀ = (L.reverse.map Matrix.transpose).prod
  | [] => by simp [Matrix.transpose_one]
  | M :: Ms => by
    rw [List.prod_cons, Matrix.transpose_mul, List.reverse_cons, List.map_append,
      List.map_singleton, List.prod_append, List.prod_singleton, list_prod_transpose Ms]

private lemma fibMatList_rename_rev (F : Type*) [CommSemiring F] (n : ℕ) :
    ((fibMatList F n).map (Matrix.map · (MvPolynomial.rename Fin.rev))).prod =
      ((fibMatList F n).prod)ᵀ := by
  rw [list_prod_transpose]
  have hrev_eq : (fibMatList F n).reverse.map Matrix.transpose =
      (fibMatList F n).map (Matrix.map · (MvPolynomial.rename Fin.rev)) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_reverse, fibMatList_eq, List.getElem_ofFn,
        List.length_map, List.length_reverse, List.length_ofFn] at hk1 hk2 ⊢
      rw [QMat_transpose, QMat_map _ (map_zero _) (map_one _), MvPolynomial.rename_X]
      have hidx : (⟨n - 1 - k, by omega⟩ : Fin n).rev = (⟨k, by omega⟩ : Fin n) := by
        ext; simp [Fin.rev]; omega
      rw [hidx, Fin.rev_rev]
  rw [hrev_eq]

/-- **Remark (Symmetry, reversal)**: both `F_n` and `C_n` are invariant under reversing
`(x_0, ..., x_{n-1}) ↦ (x_{n-1}, ..., x_0)`. -/
theorem fibPoly_rev (F : Type*) [CommSemiring F] (n : ℕ) :
    MvPolynomial.rename Fin.rev (fibPoly F n) = fibPoly F n := by
  have hprod : ((fibMatList F n).prod).map (MvPolynomial.rename Fin.rev) =
      ((fibMatList F n).map (Matrix.map · (MvPolynomial.rename Fin.rev))).prod := by
    generalize fibMatList F n = L
    induction L with
    | nil => exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
    | cons M Ms ih => simp only [List.map_cons, List.prod_cons]; rw [matMap_mul, ih]
  have h00 := congrFun (congrFun hprod 0) 0
  simp only [Matrix.map_apply] at h00
  rw [fibPoly_eq_matProd, h00, fibMatList_rename_rev, Matrix.transpose_apply]

theorem cycFibPoly_rev (F : Type*) [CommSemiring F] (n : ℕ) :
    MvPolynomial.rename Fin.rev (cycFibPoly F n) = cycFibPoly F n := by
  have hprod : ((fibMatList F n).prod).map (MvPolynomial.rename Fin.rev) =
      ((fibMatList F n).map (Matrix.map · (MvPolynomial.rename Fin.rev))).prod := by
    generalize fibMatList F n = L
    induction L with
    | nil => exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
    | cons M Ms ih => simp only [List.map_cons, List.prod_cons]; rw [matMap_mul, ih]
  have h00 := congrFun (congrFun hprod 0) 0
  have h11 := congrFun (congrFun hprod 1) 1
  simp only [Matrix.map_apply] at h00 h11
  rw [cycFibPoly, Matrix.trace_fin_two, map_add, h00, h11, fibMatList_rename_rev,
    ← Matrix.trace_fin_two, Matrix.trace_transpose, ← Matrix.trace_fin_two]

/-- **Remark (Symmetry, cyclic shift)**: `C_n` is invariant under cyclic shifts of its
variables. -/
theorem cycFibPoly_cycShift (F : Type*) [CommSemiring F] (n : ℕ) :
    MvPolynomial.rename (fun i : Fin n ↦ ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩)
        (cycFibPoly F n) = cycFibPoly F n := by
  cases n with
  | zero => simp [cycFibPoly, fibMatList, map_ofNat]
  | succ m =>
    let shift : Fin (m + 1) → Fin (m + 1) :=
      fun i ↦ ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
    have hprod_map : ((fibMatList F (m + 1)).prod).map (MvPolynomial.rename shift) =
        ((fibMatList F (m + 1)).map (Matrix.map · (MvPolynomial.rename shift))).prod := by
      generalize fibMatList F (m + 1) = L
      induction L with
      | nil => exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
      | cons M Ms ih => simp only [List.map_cons, List.prod_cons]; rw [matMap_mul, ih]
    let L₁ : List (Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (m + 1)) F)) :=
      [QMat (MvPolynomial.X (0 : Fin (m + 1)))]
    let L₂ : List (Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (m + 1)) F)) :=
      List.ofFn fun i : Fin m ↦ QMat (MvPolynomial.X i.rev.succ)
    have hfib_eq : fibMatList F (m + 1) = L₂ ++ L₁ := by
      rw [fibMatList, List.ofFn_succ', List.concat_eq_append]
      congr 1
      · refine congrArg List.ofFn (funext fun i ↦ ?_)
        have hrev : (Fin.castSucc i).rev = i.rev.succ := by
          ext; simp [Fin.rev]; omega
        rw [hrev]
      · simp [L₁]
    have hshift_eq : (fibMatList F (m + 1)).map (Matrix.map · (MvPolynomial.rename shift)) =
        L₁ ++ L₂ := by
      rw [fibMatList_succ, List.map_cons, List.map_map, Function.comp_def, fibMatList,
        List.map_ofFn]
      have hhd : Matrix.map
          (QMat (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) F))
          (MvPolynomial.rename shift) =
          QMat (MvPolynomial.X (0 : Fin (m + 1))) := by
        have hs : shift (Fin.last m) = 0 := by ext; simp [shift, Fin.last]
        rw [QMat_map _ (map_zero _) (map_one _), MvPolynomial.rename_X, hs]
      have htl : (List.ofFn ((fun x ↦ Matrix.map (Matrix.map x (MvPolynomial.rename Fin.castSucc))
          (MvPolynomial.rename shift)) ∘
            fun i : Fin m ↦ QMat (MvPolynomial.X i.rev))) = L₂ := by
        refine congrArg List.ofFn (funext fun i ↦ ?_)
        have hs : shift i.rev.castSucc = i.rev.succ := by
          ext; dsimp [shift]; rw [Nat.mod_eq_of_lt (by omega)]
        dsimp only [Function.comp_def]
        rw [QMat_map _ (map_zero _) (map_one _), QMat_map _ (map_zero _) (map_one _),
          MvPolynomial.rename_X, MvPolynomial.rename_X, hs]
      rw [hhd, htl]; rfl
    have h00 := congrFun (congrFun hprod_map 0) 0
    have h11 := congrFun (congrFun hprod_map 1) 1
    simp only [Matrix.map_apply] at h00 h11
    rw [cycFibPoly, Matrix.trace_fin_two, map_add, h00, h11, hshift_eq, List.prod_append,
      ← Matrix.trace_fin_two, Matrix.trace_mul_comm, ← List.prod_append, ← hfib_eq,
      ← Matrix.trace_fin_two]

end FibonacciPolynomials

/-! ### 3. Definition 3.10, Theorem 3.11, and Completeness of `(F_n)`, `(F_{2n+1})`, `(C_n)` -/

section Theorem3_11

/-- **Definition 3.10**: `f` is a projection of `F_m` if `f = F_m(ℓ_0, ..., ℓ_{m-1})` for some
affine linear forms `ℓ_i`. -/
@[expose]
def IsFibProjection {F : Type*} [CommRing F] {v : ℕ}
    (f : MvPolynomial (Fin v) F) (m : ℕ) : Prop :=
  ∃ ℓ : Fin m → AffineForm F (Fin v),
    f = MvPolynomial.aeval (fun i ↦ (ℓ i).toMvPolynomial) (fibPoly F m)

/-- **Definition 3.10**: `f` admits a degeneration of `F_m` with error degree `e`. -/
@[expose]
def IsFibDegeneration {F : Type u} [Field F] {v : ℕ}
    (f : MvPolynomial (Fin v) F) (e m : ℕ) : Prop :=
  ∃ g : MvPolynomial (Fin v) (RatFunc F), IsFibProjection g m ∧ ApproxPoly f e g

/-- **Definition 3.10**: the border Fibonacci complexity `L̲_Fib(f)` in `ℕ∞`. -/
@[expose]
noncomputable def borderFibComplexity {F : Type u} [Field F] {v : ℕ}
    (f : MvPolynomial (Fin v) F) : ℕ∞ :=
  ⨅ (m : ℕ) (_ : ∃ e, IsFibDegeneration f e m), (m : ℕ∞)

/-- **Definition 3.10**: `f` is a projection of `C_m`. -/
@[expose]
def IsCycFibProjection {F : Type*} [CommRing F] {v : ℕ}
    (f : MvPolynomial (Fin v) F) (m : ℕ) : Prop :=
  ∃ ℓ : Fin m → AffineForm F (Fin v),
    f = MvPolynomial.aeval (fun i ↦ (ℓ i).toMvPolynomial) (cycFibPoly F m)

/-- **Definition 3.10**: `f` admits a degeneration of `C_m` with error degree `e`. -/
@[expose]
def IsCycFibDegeneration {F : Type u} [Field F] {v : ℕ}
    (f : MvPolynomial (Fin v) F) (e m : ℕ) : Prop :=
  ∃ g : MvPolynomial (Fin v) (RatFunc F), IsCycFibProjection g m ∧ ApproxPoly f e g

/-- **Definition 3.10**: a family `(h_n)` is `approxClosure VPe`-complete under
`p`-degenerations if `h ∈ approxClosure VPe F` and every `f ∈ approxClosure VPe F` has
`f_n + O(ε)` equal to an affine projection of `h_{t(n)}` over `RatFunc F` for a polynomially
bounded `t`. -/
@[expose]
def IsApproxVPeCompleteUnderPDegen {F : Type u} [Field F] (h : PolynomialFamily F) : Prop :=
  h ∈ approxClosure VPe F ∧
    ∀ f ∈ approxClosure VPe F, ∃ t : ℕ → ℕ, PolynomiallyBounded t ∧
      ∀ n, ∃ (e : ℕ) (ℓ : Fin (h.vars (t n)) → AffineForm (RatFunc F) (Fin (f.vars n))),
        ApproxPoly (f.poly n) e
          (MvPolynomial.aeval (fun i ↦ (ℓ i).toMvPolynomial)
            (MvPolynomial.map (algebraMap F (RatFunc F)) (h.poly (t n))))

private lemma aeval_fibMatList_prod {K : Type*} [CommSemiring K] {v m : ℕ}
    (ℓ : Fin m → AffineForm K (Fin v)) :
    (Matrix.map (fibMatList K m).prod
        (MvPolynomial.aeval (fun i ↦ (ℓ i).toMvPolynomial))) =
      ((List.ofFn fun i : Fin m ↦ QMat (ℓ i.rev).toMvPolynomial)).prod := by
  have hmap_prod : ∀ L : List (Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin m) K)),
      Matrix.map L.prod (MvPolynomial.aeval (fun i ↦ (ℓ i).toMvPolynomial)) =
        (L.map (Matrix.map · (MvPolynomial.aeval (fun i ↦ (ℓ i).toMvPolynomial)))).prod := by
    intro L; induction L with
    | nil => exact Matrix.ext fun a b ↦ by fin_cases a <;> fin_cases b <;> simp
    | cons M Ms ih => simp only [List.map_cons, List.prod_cons]; rw [matMap_mul, ih]
  rw [hmap_prod, fibMatList_eq, List.map_ofFn]
  congr 1; refine congrArg List.ofFn (funext fun i ↦ ?_)
  rw [Function.comp_apply, QMat_map _ (map_zero _) (map_one _), MvPolynomial.aeval_X]

private lemma aeval_fibPoly_eq_matProd {K : Type*} [CommSemiring K] {v m : ℕ}
    (ℓ : Fin m → AffineForm K (Fin v)) :
    MvPolynomial.aeval (fun i ↦ (ℓ i).toMvPolynomial) (fibPoly K m) =
      ((List.ofFn fun i : Fin m ↦ QMat (ℓ i.rev).toMvPolynomial)).prod 0 0 := by
  have h00 := congrFun (congrFun (aeval_fibMatList_prod ℓ) 0) 0
  simp only [Matrix.map_apply] at h00
  rw [fibPoly_eq_matProd, h00]

private lemma aeval_cycFibPoly_eq_trace {K : Type*} [CommSemiring K] {v m : ℕ}
    (ℓ : Fin m → AffineForm K (Fin v)) :
    MvPolynomial.aeval (fun i ↦ (ℓ i).toMvPolynomial) (cycFibPoly K m) =
      Matrix.trace ((List.ofFn fun i : Fin m ↦ QMat (ℓ i.rev).toMvPolynomial)).prod := by
  have h00 := congrFun (congrFun (aeval_fibMatList_prod ℓ) 0) 0
  have h11 := congrFun (congrFun (aeval_fibMatList_prod ℓ) 1) 1
  simp only [Matrix.map_apply] at h00 h11
  rw [cycFibPoly, Matrix.trace_fin_two, map_add, h00, h11, ← Matrix.trace_fin_two]

private lemma fibPoly_map_algebraMap {A B : Type*} [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (n : ℕ) :
    MvPolynomial.map φ (fibPoly A n) = fibPoly B n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      rw [fibPoly_succ_succ, fibPoly_succ_succ, map_add, map_mul, MvPolynomial.map_X,
        MvPolynomial.map_rename, MvPolynomial.map_rename,
        ih (k + 1) (by omega), ih k (by omega)]

private lemma cycFibPoly_map_algebraMap {A B : Type*} [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (n : ℕ) :
    MvPolynomial.map φ (cycFibPoly A n) = cycFibPoly B n := by
  have hprod : (fibMatList B n).prod = ((fibMatList A n).prod).map (MvPolynomial.map φ) := by
    have hlist : fibMatList B n = (fibMatList A n).map (Matrix.map · (MvPolynomial.map φ)) := by
      simp only [fibMatList_eq, List.map_ofFn]
      refine congrArg List.ofFn (funext fun i ↦ ?_)
      rw [Function.comp_apply, QMat_map _ (map_zero _) (map_one _), MvPolynomial.map_X]
    rw [hlist]; clear hlist
    generalize fibMatList A n = L
    induction L with
    | nil => exact Matrix.ext fun a b ↦ by fin_cases a <;> fin_cases b <;> simp
    | cons M Ms ih => simp only [List.map_cons, List.prod_cons]; rw [matMap_mul, ← ih]
  rw [cycFibPoly, cycFibPoly, hprod, Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]
  simp [Matrix.map_apply]

private def mapFormulaConsts {A B σ : Type*} (φ : A → B) :
    AlgebraicFormula A σ → AlgebraicFormula B σ
  | .const c => .const (φ c)
  | .var x => .var x
  | .add f g => .add (mapFormulaConsts φ f) (mapFormulaConsts φ g)
  | .mul f g => .mul (mapFormulaConsts φ f) (mapFormulaConsts φ g)

private lemma leafSize_mapFormulaConsts {A B σ : Type*} (φ : A → B) (f : AlgebraicFormula A σ) :
    (mapFormulaConsts φ f).leafSize = f.leafSize := by
  induction f <;> simp [mapFormulaConsts, *]

private lemma toMvPolynomial_mapFormulaConsts {A B σ : Type*} [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (f : AlgebraicFormula A σ) :
    (mapFormulaConsts φ f).toMvPolynomial = MvPolynomial.map φ f.toMvPolynomial := by
  induction f <;> simp [mapFormulaConsts, *]

/-- The generalized Fibonacci polynomial family `(F_n)_{n ≥ 0}`. -/
@[expose]
noncomputable def fibFamily (F : Type u) [Field F] : PolynomialFamily F :=
  ⟨id, fibPoly F⟩

/-- The odd-index generalized Fibonacci polynomial family `(F_{2n+1})_{n ≥ 0}`. -/
@[expose]
noncomputable def fibOddFamily (F : Type u) [Field F] : PolynomialFamily F :=
  ⟨fun n ↦ 2 * n + 1, fun n ↦ fibPoly F (2 * n + 1)⟩

/-- The cyclically symmetric generalized Fibonacci polynomial family `(C_n)_{n ≥ 0}`. -/
@[expose]
noncomputable def cycFibFamily (F : Type u) [Field F] : PolynomialFamily F :=
  ⟨id, cycFibPoly F⟩

/-- The odd-index cyclically symmetric Fibonacci polynomial family `(C_{2n+1})_{n ≥ 0}`. -/
@[expose]
noncomputable def cycFibOddFamily (F : Type u) [Field F] : PolynomialFamily F :=
  ⟨fun n ↦ 2 * n + 1, fun n ↦ cycFibPoly F (2 * n + 1)⟩

theorem fibFamily_mem_VPk_two_wst (F : Type u) [Field F] : fibFamily F ∈ VPk 2 .wst F := by
  refine (mem_VPk_iff).mpr ⟨PolynomiallyBounded.id, id, PolynomiallyBounded.id, fun n ↦ ?_⟩
  let Ms : List (Matrix (Fin 2) (Fin 2) (AffineForm F (Fin n))) :=
    List.ofFn fun i : Fin n ↦ !![affineVar i.rev, affineConst 1; affineConst 1, affineConst 0]
  have hMs : ∀ M ∈ Ms, IsPrimitiveQMat M := fun M hM ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM
    exact ⟨affineVar i.rev, satisfiesLabel_affineVar .wst i.rev, rfl⟩
  dsimp only [fibFamily]
  refine ⟨qMatListToABP Ms, qMatListToABP_hasLabelType_wst hMs,
    by rw [qMatListToABP_length]; simp [Ms], ?_⟩
  have hprod : (Ms.map LayeredABP.layerMatrix).prod = (fibMatList F n).prod := by
    congr 1; simp only [Ms, fibMatList_eq, List.map_ofFn]
    refine congrArg List.ofFn (funext fun i ↦ ?_)
    rw [Function.comp_apply, layerMatrix_QMat_affine, toMvPolynomial_affineVar]
  rw [qMatListToABP_evalPoly, fibPoly_eq_matProd, hprod]

theorem fibOddFamily_mem_VPk_two_wst (F : Type u) [Field F] :
    fibOddFamily F ∈ VPk 2 .wst F := by
  have hf := fibFamily_mem_VPk_two_wst F
  obtain ⟨_, L, hL, hB⟩ := (mem_VPk_iff).mp hf
  refine (mem_VPk_iff).mpr ⟨by dsimp [fibOddFamily]; fun_prop, fun n ↦ L (2 * n + 1),
    hL.comp (by fun_prop), fun n ↦ hB (2 * n + 1)⟩

theorem cycFibFamily_mem_VPe (F : Type u) [Field F] : cycFibFamily F ∈ VPe F := by
  let f00 : PolynomialFamily F := ⟨id, fun n ↦ (fibMatList F n).prod 0 0⟩
  let f11 : PolynomialFamily F := ⟨id, fun n ↦ (fibMatList F n).prod 1 1⟩
  have h00_vpe : f00 ∈ VPe F := by
    have heq : f00 = fibFamily F :=
      congrArg (PolynomialFamily.mk id) (funext fun n ↦ (fibPoly_eq_matProd F n).symm)
    rw [heq]; exact proposition_7_1 (by decide) .wst F (fibFamily_mem_VPk_two_wst F)
  have h11_vpe : f11 ∈ VPe F := by
    have h11_2 : f11 ∈ VPk 2 .wst F := by
      refine (mem_VPk_iff).mpr ⟨PolynomiallyBounded.id, id, PolynomiallyBounded.id, fun n ↦ ?_⟩
      let Ms : List (Matrix (Fin 2) (Fin 2) (AffineForm F (Fin n))) :=
        List.ofFn fun i : Fin n ↦ !![affineVar i.rev, affineConst 1; affineConst 1, affineConst 0]
      let B : LayeredABP F (Fin n) 2 :=
        { length := Ms.length, src := ![affineConst 0, affineConst 1], layers := fun l ↦ Ms.get l,
          snk := ![affineConst 0, affineConst 1] }
      refine ⟨B, ?_, by simp [B, Ms], ?_⟩
      · refine ⟨fun i ↦ by fin_cases i <;> simp [B], fun l i j ↦ ?_,
          fun j ↦ by fin_cases j <;> simp [B]⟩
        obtain ⟨k, hk⟩ := List.mem_ofFn.mp (List.get_mem Ms l)
        change SatisfiesLabel .wst (Ms.get l i j)
        rw [← hk]; fin_cases i <;> fin_cases j <;> simp
      · rw [B.evalPoly_eq]
        have hmat : LayeredABP.matProd (fun l : Fin Ms.length ↦
            LayeredABP.layerMatrix (Ms.get l)) = (fibMatList F n).prod := by
          have hget : ∀ L : List (Matrix (Fin 2) (Fin 2) (AffineForm F (Fin n))),
              LayeredABP.matProd (fun l : Fin L.length ↦
                LayeredABP.layerMatrix (L.get l)) = (L.map LayeredABP.layerMatrix).prod := by
            intro L; induction L with
            | nil => exact LayeredABP.matProd_zero _
            | cons A As ih =>
              rw [LayeredABP.matProd_succ, List.map_cons, List.prod_cons, ← ih]; rfl
          rw [hget]
          congr 1; simp only [Ms, fibMatList_eq, List.map_ofFn]
          refine congrArg List.ofFn (funext fun i ↦ ?_)
          rw [Function.comp_apply, layerMatrix_QMat_affine, toMvPolynomial_affineVar]
        dsimp only [B]; rw [hmat]
        simp [f11, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    exact proposition_7_1 (by decide) .wst F h11_2
  obtain ⟨_, s₀, hs₀, hφ₀⟩ := h00_vpe
  obtain ⟨_, s₁, hs₁, hφ₁⟩ := h11_vpe
  refine (mem_VPe_iff).mpr ⟨PolynomiallyBounded.id, fun n ↦ s₀ n + s₁ n, hs₀.add hs₁, fun n ↦ ?_⟩
  obtain ⟨φ₀, hsz₀, hev₀⟩ := hφ₀ n
  obtain ⟨φ₁, hsz₁, hev₁⟩ := hφ₁ n
  dsimp only [cycFibFamily]
  refine ⟨φ₀.add φ₁, ?_, ?_⟩
  · rw [AlgebraicFormula.leafSize_add]; omega
  · simp only [AlgebraicFormula.toMvPolynomial_add, hev₀, hev₁, cycFibPoly,
      Matrix.trace_fin_two, f00, f11]

theorem cycFibOddFamily_mem_VPe (F : Type u) [Field F] : cycFibOddFamily F ∈ VPe F := by
  obtain ⟨_, s, hs, hφ⟩ := cycFibFamily_mem_VPe F
  refine (mem_VPe_iff).mpr ⟨by dsimp [cycFibOddFamily]; fun_prop, fun n ↦ s (2 * n + 1),
    hs.comp (by fun_prop), fun n ↦ hφ (2 * n + 1)⟩

/-- **Theorem 3.11**: when `ringChar F ≠ 2`, `approxClosure VPe F` coincides with the class of
polynomial families of polynomially bounded border Fibonacci complexity. -/
theorem theorem_3_11 (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    approxClosure VPe F =
      { f | PolynomiallyBounded f.vars ∧
        ∃ t : ℕ → ℕ, PolynomiallyBounded t ∧ ∀ n, ∃ e, IsFibDegeneration (f.poly n) e (t n) } := by
  refine Set.Subset.antisymm ?_ ?_
  · intro f hf
    have hfv : PolynomiallyBounded f.vars := by
      obtain ⟨_, g', hg', hv', _⟩ := hf
      exact hg'.1.mono_of_le fun n ↦ by rw [hv' n]
    obtain ⟨L, hL, hMs⟩ := approxClosure_VPe_primQMat_odd hchar hf
    choose Ms e₀ _ hMs_prim _ hMs_len hE₀ _ using hMs
    refine ⟨hfv, fun n ↦ (Ms n).length, hL.mono_of_le hMs_len, fun n ↦ ⟨e₀ n, ?_⟩⟩
    choose L₀ _ hL₀_eq using fun i : Fin (Ms n).length ↦
      hMs_prim n ((Ms n).get i.rev) (List.get_mem _ _)
    have hprod_eq : (List.ofFn fun i : Fin (Ms n).length ↦ QMat (L₀ i.rev).toMvPolynomial).prod =
        ((Ms n).map LayeredABP.layerMatrix).prod := by
      congr 1
      have hget : (Ms n).map LayeredABP.layerMatrix =
          List.ofFn fun i : Fin (Ms n).length ↦ LayeredABP.layerMatrix ((Ms n).get i) := by simp
      rw [hget]
      refine congrArg List.ofFn (funext fun i ↦ ?_)
      have hM := hL₀_eq i.rev; simp only [Fin.rev_rev] at hM
      rw [hM, layerMatrix_QMat_affine]
    refine ⟨((Ms n).map LayeredABP.layerMatrix).prod 0 0, ⟨L₀, ?_⟩, hE₀ n⟩
    rw [aeval_fibPoly_eq_matProd, hprod_eq]
  · rintro f ⟨hfv, t, ht, hdeg⟩
    choose e g hproj happ using hdeg
    choose ℓ hℓ using hproj
    have hg_vpk : (⟨f.vars, g⟩ : PolynomialFamily (RatFunc F)) ∈ VPk 2 .g (RatFunc F) := by
      refine (mem_VPk_iff).mpr ⟨hfv, t, ht, fun n ↦ ?_⟩
      let Ms : List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin (f.vars n)))) :=
        List.ofFn fun i : Fin (t n) ↦ !![ℓ n i.rev, affineConst 1; affineConst 1, affineConst 0]
      refine ⟨qMatListToABP Ms, ⟨fun i ↦ satisfiesLabel_g _, fun _ _ _ ↦ satisfiesLabel_g _,
        fun _ ↦ satisfiesLabel_g _⟩, by rw [qMatListToABP_length]; simp [Ms], ?_⟩
      change (qMatListToABP Ms).evalPoly = g n
      have hprod : (Ms.map LayeredABP.layerMatrix).prod =
          (List.ofFn fun i : Fin (t n) ↦ QMat (ℓ n i.rev).toMvPolynomial).prod := by
        congr 1; simp only [Ms, List.map_ofFn]
        refine congrArg List.ofFn (funext fun i ↦ ?_)
        exact layerMatrix_QMat_affine (ℓ n i.rev)
      rw [qMatListToABP_evalPoly, hℓ n, aeval_fibPoly_eq_matProd, hprod]
    have hf_approx : f ∈ approxClosure (VPk 2 .g) F :=
      ⟨e, ⟨f.vars, g⟩, hg_vpk, fun _ ↦ rfl, fun n ↦ by simpa using happ n⟩
    exact (corollary_3_8_approxClosure F hchar).subset hf_approx

private lemma odd_primQMat_prod_eq {F : Type u} [Field F] {v : ℕ}
    (Ms : List (Matrix (Fin 2) (Fin 2) (AffineForm (RatFunc F) (Fin v))))
    (hMs_prim : ∀ M ∈ Ms, IsPrimitiveQMat M) (hMs_odd : Ms.length % 2 = 1) :
    ∃ ℓ : Fin (2 * (Ms.length / 2) + 1) → AffineForm (RatFunc F) (Fin v),
      (List.ofFn fun i : Fin (2 * (Ms.length / 2) + 1) ↦ QMat (ℓ i.rev).toMvPolynomial).prod =
        (Ms.map LayeredABP.layerMatrix).prod := by
  have hlen_odd : 2 * (Ms.length / 2) + 1 = Ms.length := by omega
  choose L₀ _ hL₀_eq using fun i : Fin Ms.length ↦ hMs_prim (Ms.get i.rev) (List.get_mem _ _)
  let ℓ : Fin (2 * (Ms.length / 2) + 1) → AffineForm (RatFunc F) (Fin v) :=
    fun i ↦ L₀ (Fin.cast hlen_odd i)
  refine ⟨ℓ, ?_⟩
  congr 1
  have hget : Ms.map LayeredABP.layerMatrix =
      List.ofFn fun i : Fin Ms.length ↦ LayeredABP.layerMatrix (Ms.get i) := by simp
  rw [hget]
  apply List.ext_getElem
  · simp [hlen_odd]
  · intro k hk1 hk2
    rw [List.length_ofFn] at hk1 hk2
    simp only [List.getElem_ofFn]
    have hidx : Fin.cast hlen_odd (⟨k, hk1⟩ : Fin (2 * (Ms.length / 2) + 1)).rev =
        (⟨k, hk2⟩ : Fin Ms.length).rev := by
      ext; simp [Fin.rev]; omega
    have hM := hL₀_eq (⟨k, hk2⟩ : Fin Ms.length).rev
    simp only [Fin.rev_rev] at hM
    dsimp only [ℓ]
    rw [hidx, hM, layerMatrix_QMat_affine]

/-- **Theorem 3.11 (completeness of `(F_n)` and `(F_{2n+1})`)**: when `ringChar F ≠ 2`, both
`(F_n)` and `(F_{2n+1})` are `approxClosure VPe`-complete under `p`-degenerations. -/
theorem fibFamily_complete (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    IsApproxVPeCompleteUnderPDegen (fibFamily F) := by
  refine ⟨proposition_7_1 (by decide) .wst F (fibFamily_mem_VPk_two_wst F) |>
      fun h ↦ ⟨fun _ ↦ 0, ⟨_, fun n ↦ MvPolynomial.map (algebraMap F (RatFunc F))
        ((fibFamily F).poly n)⟩, by
        refine (mem_VPe_iff).mpr ?_
        obtain ⟨_, s, hs, hφ⟩ := (mem_VPe_iff).mp h
        exact ⟨PolynomiallyBounded.id, s, hs, fun n ↦ by
          obtain ⟨φ, hsz, hev⟩ := hφ n
          exact ⟨mapFormulaConsts (algebraMap F (RatFunc F)) φ,
            by simpa [leafSize_mapFormulaConsts] using hsz,
            by rw [toMvPolynomial_mapFormulaConsts, hev]⟩⟩,
        fun _ ↦ rfl, fun n ↦ by simpa using approxPoly_self ((fibFamily F).poly n)⟩, ?_⟩
  intro f hf
  obtain ⟨_, t, ht, hdeg⟩ := ((theorem_3_11 F hchar).subset hf)
  refine ⟨t, ht, fun n ↦ ?_⟩
  dsimp only [fibFamily]
  obtain ⟨e, g, ⟨ℓ, hg⟩, happ⟩ := hdeg n
  refine ⟨e, ℓ, ?_⟩
  erw [fibPoly_map_algebraMap, ← hg]; exact happ

theorem fibOddFamily_complete (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    IsApproxVPeCompleteUnderPDegen (fibOddFamily F) := by
  refine ⟨⟨fun _ ↦ 0, ⟨_, fun n ↦ MvPolynomial.map (algebraMap F (RatFunc F))
        ((fibOddFamily F).poly n)⟩, by
        obtain ⟨_, s, hs, hφ⟩ := (mem_VPe_iff).mp
          (proposition_7_1 (by decide) .wst F (fibOddFamily_mem_VPk_two_wst F))
        exact ⟨by dsimp [fibOddFamily]; fun_prop, s, hs, fun n ↦ by
          obtain ⟨φ, hsz, hev⟩ := hφ n
          exact ⟨mapFormulaConsts (algebraMap F (RatFunc F)) φ,
            by simpa [leafSize_mapFormulaConsts] using hsz,
            by rw [toMvPolynomial_mapFormulaConsts, hev]⟩⟩,
        fun _ ↦ rfl, fun n ↦ by simpa using approxPoly_self ((fibOddFamily F).poly n)⟩, ?_⟩
  intro f hf
  obtain ⟨L, hL, hMs⟩ := approxClosure_VPe_primQMat_odd hchar hf
  choose Ms e₀ _ hMs_prim hMs_odd hMs_len hE₀ _ using hMs
  refine ⟨fun n ↦ (Ms n).length / 2,
    hL.mono_of_le fun n ↦ (Nat.div_le_self _ 2).trans (hMs_len n), fun n ↦ ?_⟩
  dsimp only [fibOddFamily]
  obtain ⟨ℓ, hprod_eq⟩ := odd_primQMat_prod_eq (Ms n) (hMs_prim n) (hMs_odd n)
  refine ⟨e₀ n, ℓ, ?_⟩
  erw [fibPoly_map_algebraMap, aeval_fibPoly_eq_matProd, hprod_eq]
  exact hE₀ n

/-- **Remark (Symmetry, completeness of `(C_n)` and `(C_{2n+1})`)**: when `ringChar F ≠ 2`, both
`(C_n)` and `(C_{2n+1})` are `approxClosure VPe`-complete under `p`-degenerations. -/
theorem cycFibFamily_complete (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    IsApproxVPeCompleteUnderPDegen (cycFibFamily F) := by
  refine ⟨⟨fun _ ↦ 0, ⟨_, fun n ↦ MvPolynomial.map (algebraMap F (RatFunc F))
        ((cycFibFamily F).poly n)⟩, by
        obtain ⟨_, s, hs, hφ⟩ := (mem_VPe_iff).mp (cycFibFamily_mem_VPe F)
        exact ⟨PolynomiallyBounded.id, s, hs, fun n ↦ by
          obtain ⟨φ, hsz, hev⟩ := hφ n
          exact ⟨mapFormulaConsts (algebraMap F (RatFunc F)) φ,
            by simpa [leafSize_mapFormulaConsts] using hsz,
            by rw [toMvPolynomial_mapFormulaConsts, hev]⟩⟩,
        fun _ ↦ rfl, fun n ↦ by simpa using approxPoly_self ((cycFibFamily F).poly n)⟩, ?_⟩
  intro f hf
  obtain ⟨L, hL, hMs⟩ := approxClosure_VPe_primQMat_odd hchar hf
  choose Ms _ e₁ hMs_prim _ hMs_len _ hE₁ using hMs
  refine ⟨fun n ↦ (Ms n).length, hL.mono_of_le hMs_len, fun n ↦ ?_⟩
  dsimp only [cycFibFamily]
  choose L₀ _ hL₀_eq using fun i : Fin (Ms n).length ↦
    hMs_prim n ((Ms n).get i.rev) (List.get_mem _ _)
  have hprod_eq : (List.ofFn fun i : Fin (Ms n).length ↦ QMat (L₀ i.rev).toMvPolynomial).prod =
      ((Ms n).map LayeredABP.layerMatrix).prod := by
    congr 1
    have hget : (Ms n).map LayeredABP.layerMatrix =
        List.ofFn fun i : Fin (Ms n).length ↦ LayeredABP.layerMatrix ((Ms n).get i) := by simp
    rw [hget]
    refine congrArg List.ofFn (funext fun i ↦ ?_)
    have hM := hL₀_eq i.rev; simp only [Fin.rev_rev] at hM
    rw [hM, layerMatrix_QMat_affine]
  refine ⟨e₁ n, L₀, ?_⟩
  erw [cycFibPoly_map_algebraMap, aeval_cycFibPoly_eq_trace, hprod_eq]
  exact hE₁ n

theorem cycFibOddFamily_complete (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    IsApproxVPeCompleteUnderPDegen (cycFibOddFamily F) := by
  refine ⟨⟨fun _ ↦ 0, ⟨_, fun n ↦ MvPolynomial.map (algebraMap F (RatFunc F))
        ((cycFibOddFamily F).poly n)⟩, by
        obtain ⟨_, s, hs, hφ⟩ := (mem_VPe_iff).mp (cycFibOddFamily_mem_VPe F)
        exact ⟨by dsimp [cycFibOddFamily]; fun_prop, s, hs, fun n ↦ by
          obtain ⟨φ, hsz, hev⟩ := hφ n
          exact ⟨mapFormulaConsts (algebraMap F (RatFunc F)) φ,
            by simpa [leafSize_mapFormulaConsts] using hsz,
            by rw [toMvPolynomial_mapFormulaConsts, hev]⟩⟩,
        fun _ ↦ rfl, fun n ↦ by simpa using approxPoly_self ((cycFibOddFamily F).poly n)⟩, ?_⟩
  intro f hf
  obtain ⟨L, hL, hMs⟩ := approxClosure_VPe_primQMat_odd hchar hf
  choose Ms _ e₁ hMs_prim hMs_odd hMs_len _ hE₁ using hMs
  refine ⟨fun n ↦ (Ms n).length / 2,
    hL.mono_of_le fun n ↦ (Nat.div_le_self _ 2).trans (hMs_len n), fun n ↦ ?_⟩
  dsimp only [cycFibOddFamily]
  obtain ⟨ℓ, hprod_eq⟩ := odd_primQMat_prod_eq (Ms n) (hMs_prim n) (hMs_odd n)
  refine ⟨e₁ n, ℓ, ?_⟩
  erw [cycFibPoly_map_algebraMap, aeval_cycFibPoly_eq_trace, hprod_eq]
  exact hE₁ n

end Theorem3_11

end Papers.lipics_ccc_2017_20

