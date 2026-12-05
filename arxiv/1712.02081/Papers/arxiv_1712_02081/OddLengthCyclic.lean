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

public import Papers.arxiv_1712_02081.ConstacyclicGray
public import TauCeti.InformationTheory.Coding.Equivalence

import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Odd-Length Cyclic Codes over $\mathbb{F}_{2^m} + u\mathbb{F}_{2^m}$ and Nechaev Permutation

Formalization of Section 5 (`Theorem 5.1`, `Definition 5.2`, `Theorem 5.3`, and `Corollary 5.4`)
of `arXiv:1712.02081v2` over $R = \mathbb{F}_{2^m} + u\mathbb{F}_{2^m}$ (`DualNumber F` in
characteristic `2`), reusing `grayMap_constacyclicShift` and `isQuasiCyclicCode_grayImage_*`
from `Papers.arxiv_1712_02081.ConstacyclicGray`:

1. The involutive ring isomorphism $\mu : R[X]/(X^n - 1) \simeq+* R[X]/(X^n - (1 + u))$ for odd
   $n$ given by $c(X) \mapsto c((1 + u)X)$ (`oddLengthMuRingEquiv`).
2. The coordinate-scaling linear involution $\bar{\mu} : R^n \simeqₗ[R] R^n$ sending
   $(c_0, \dots, c_{n-1}) \mapsto (c_0, (1+u)c_1, \dots, (1+u)^{n-1}c_{n-1})$ (`barMuEquiv`),
   its intertwining with the cyclic and $(1+u)$-constacyclic shifts
   (`constacyclicShift_barMuEquiv`), `Theorem 5.1`
   (`isCyclicCode_iff_isConstacyclicCode_barMuImage`) for linear codes, and an explicit
   counterexample showing that `Theorem 5.1` fails for nonlinear subsets
   (`exists_nonlinear_cyclicCode_not_constacyclic`).
3. The Nechaev permutation $\pi^{\otimes m}$ on $\mathbb{F}_2^{2mn}$ (`nechaevBlockPerm`,
   `nechaevPerm`, `Definition 5.2`) and `Theorem 5.3` (`grayMap_barMuEquiv`:
   $\Phi \circ \bar{\mu} = \pi^{\otimes m} \circ \Phi$).
4. `Corollary 5.4` (`isPermutationEquivalent_grayImage_cyclicCode`,
   `isQuasiCyclicCode_grayImage_barMuImage`): the binary Gray image of a cyclic linear code of
   odd length $n$ over $R$ is permutation equivalent to a binary quasi-cyclic code of index $m$
   and length $2mn$.

## Main declarations

* `Papers.arxiv_1712_02081.muPolyAlgHom`, `Papers.arxiv_1712_02081.muPolyRingEquiv`,
  `Papers.arxiv_1712_02081.oddLengthMuRingEquiv`.
* `Papers.arxiv_1712_02081.barMuEquiv`, `Papers.arxiv_1712_02081.constacyclicShift_barMuEquiv`,
  `Papers.arxiv_1712_02081.isCyclicCode_iff_isConstacyclicCode_barMuImage`,
  `Papers.arxiv_1712_02081.exists_nonlinear_cyclicCode_not_constacyclic`.
* `Papers.arxiv_1712_02081.nechaevBlockPerm`, `Papers.arxiv_1712_02081.twoMulEquiv`,
  `Papers.arxiv_1712_02081.nechaevPerm`, `Papers.arxiv_1712_02081.grayMap_barMuEquiv`.
* `Papers.arxiv_1712_02081.isQuasiCyclicCode_grayImage_of_isConstacyclicCode`,
  `Papers.arxiv_1712_02081.isPermutationEquivalent_grayImage_cyclicCode`,
  `Papers.arxiv_1712_02081.isQuasiCyclicCode_grayImage_barMuImage`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1712.02081v2`), Section 5:
* $\mu : R[x]/(x^n - 1) \to R[x]/(x^n - (1+u))$: `muPolyAlgHom`, `muPolyRingEquiv`,
  `oddLengthMuRingEquiv`.
* $\bar{\mu}$ and Theorem 5.1: `barMuEquiv`, `constacyclicShift_barMuEquiv`,
  `isCyclicCode_iff_isConstacyclicCode_barMuImage`,
  `exists_nonlinear_cyclicCode_not_constacyclic`.
* Definition 5.2 and Theorem 5.3 ($\Phi \bar{\mu} = \pi^{\otimes m} \Phi$):
  `nechaevBlockPerm`, `nechaevPerm`, `grayMap_barMuEquiv`.
* Corollary 5.4: `isPermutationEquivalent_grayImage_cyclicCode`,
  `isQuasiCyclicCode_grayImage_barMuImage`.

## Formalization Notes

* In `arXiv:1712.02081v2` Section 5, Theorem 5.1 is stated for arbitrary subsets $C \subseteq R^n$,
  which fails without $R$-linearity: for $m = 1$, $n = 3$, the cyclic 3-element set
  $S = \{(1,0,0), (0,1,0), (0,0,1)\}$ has $\bar{\mu}(S) = \{(1,0,0), (0,1+u,0), (0,0,1)\}$, which is
  not closed under the $(1+u)$-constacyclic shift (`exists_nonlinear_cyclicCode_not_constacyclic`).
-/

public section

namespace Papers.arxiv_1712_02081

open Finset Module Polynomial

private lemma onePlusU_mul_fst {F : Type*} [Ring F] (x : DualNumber F) :
    (onePlusU F * x).fst = x.fst := by
  simp [onePlusU_def]

private lemma onePlusU_mul_snd {F : Type*} [Ring F] (x : DualNumber F) :
    (onePlusU F * x).snd = x.fst + x.snd := by
  simp [onePlusU_def, add_comm]

private lemma mul_onePlusU_fst {F : Type*} [Ring F] (x : DualNumber F) :
    (x * onePlusU F).fst = x.fst := by
  simp [onePlusU_def]

private lemma mul_onePlusU_snd {F : Type*} [CommRing F] (x : DualNumber F) :
    (x * onePlusU F).snd = x.fst + x.snd := by
  simp [onePlusU_def, add_comm]

/-! ### 1. Ring Isomorphism $\mu : R[X]/(X^n - 1) \simeq+* R[X]/(X^n - (1 + u))$ -/

section MuRingEquiv

/-- The `DualNumber F`-algebra endomorphism on `(DualNumber F)[X]` substituting
`X ↦ C (onePlusU F) * X`. -/
@[expose] noncomputable def muPolyAlgHom (F : Type*) [CommRing F] :
    (DualNumber F)[X] →ₐ[DualNumber F] (DualNumber F)[X] :=
  Polynomial.aeval (Polynomial.C (onePlusU F) * Polynomial.X)

/-- Evaluation of `muPolyAlgHom` on a polynomial `p`. -/
@[simp, grind =]
theorem muPolyAlgHom_apply (F : Type*) [CommRing F] (p : (DualNumber F)[X]) :
    muPolyAlgHom F p = Polynomial.aeval (Polynomial.C (onePlusU F) * Polynomial.X) p := rfl

/-- Applying `muPolyAlgHom` twice recovers the original polynomial in characteristic `2`. -/
theorem muPolyAlgHom_involutive (F : Type*) [CommRing F] [CharP F 2] (p : (DualNumber F)[X]) :
    muPolyAlgHom F (muPolyAlgHom F p) = p := by
  have hcomp : (muPolyAlgHom F).comp (muPolyAlgHom F) = AlgHom.id (DualNumber F) _ := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.coe_comp, Function.comp_apply, muPolyAlgHom_apply, aeval_X, map_mul,
      aeval_C, Polynomial.algebraMap_eq, AlgHom.coe_id, id_eq]
    rw [← mul_assoc, ← C_mul, onePlusU_sq, C_1, one_mul]
  exact DFunLike.congr_fun hcomp p

/-- The involutive ring automorphism of `(DualNumber F)[X]` induced by `X ↦ C (onePlusU F) * X`. -/
@[expose] noncomputable def muPolyRingEquiv (F : Type*) [CommRing F] [CharP F 2] :
    (DualNumber F)[X] ≃+* (DualNumber F)[X] where
  toFun := muPolyAlgHom F
  invFun := muPolyAlgHom F
  left_inv := muPolyAlgHom_involutive F
  right_inv := muPolyAlgHom_involutive F
  map_mul' := map_mul (muPolyAlgHom F)
  map_add' := map_add (muPolyAlgHom F)

/-- Evaluation of `muPolyRingEquiv`. -/
@[simp, grind =]
theorem muPolyRingEquiv_apply (F : Type*) [CommRing F] [CharP F 2] (p : (DualNumber F)[X]) :
    muPolyRingEquiv F p = Polynomial.aeval (Polynomial.C (onePlusU F) * Polynomial.X) p := rfl

/-- `muPolyRingEquiv` is its own inverse. -/
@[simp, grind =]
theorem muPolyRingEquiv_symm_eq (F : Type*) [CommRing F] [CharP F 2] :
    (muPolyRingEquiv F).symm = muPolyRingEquiv F := rfl

/-- For odd `n`, `muPolyRingEquiv` maps `X ^ n - 1` to `C (onePlusU F) * (X ^ n - C (onePlusU F))`.
-/
theorem muPolyRingEquiv_X_pow_sub_one (F : Type*) [CommRing F] [CharP F 2] {n : ℕ} (hn : Odd n) :
    muPolyRingEquiv F (Polynomial.X ^ n - 1) =
      Polynomial.C (onePlusU F) * (Polynomial.X ^ n - Polynomial.C (onePlusU F)) := by
  simp only [muPolyRingEquiv_apply, map_sub, map_pow, aeval_X, map_one, mul_pow, ← C_pow,
    onePlusU_pow_odd F hn]
  have h1 : (1 : (DualNumber F)[X]) = Polynomial.C (onePlusU F) * Polynomial.C (onePlusU F) := by
    rw [← C_mul, onePlusU_sq, C_1]
  rw [mul_sub, ← h1]

/-- For odd `n`, `muPolyRingEquiv` maps `X ^ n - C (onePlusU F)` to
`C (onePlusU F) * (X ^ n - 1)`. -/
theorem muPolyRingEquiv_X_pow_sub_onePlusU (F : Type*) [CommRing F] [CharP F 2] {n : ℕ}
    (hn : Odd n) :
    muPolyRingEquiv F (Polynomial.X ^ n - Polynomial.C (onePlusU F)) =
      Polynomial.C (onePlusU F) * (Polynomial.X ^ n - 1) := by
  have h := congrArg (muPolyRingEquiv F) (muPolyRingEquiv_X_pow_sub_one F hn)
  change muPolyAlgHom F (muPolyAlgHom F (Polynomial.X ^ n - 1)) =
    muPolyRingEquiv F (Polynomial.C (onePlusU F) * (Polynomial.X ^ n - Polynomial.C (onePlusU F)))
    at h
  rw [muPolyAlgHom_involutive] at h
  simp only [map_mul, muPolyRingEquiv_apply, aeval_C, Polynomial.algebraMap_eq] at h
  have hmul := congrArg (fun q ↦ Polynomial.C (onePlusU F) * q) h
  rw [← mul_assoc, ← C_mul, onePlusU_sq, C_1, one_mul] at hmul
  exact hmul.symm

/-- Pushing forward `Ideal.span {X ^ n - 1}` along `muPolyRingEquiv` yields
`Ideal.span {X ^ n - C (onePlusU F)}` when `n` is odd. -/
theorem idealSpan_X_pow_sub_one_map_muPolyRingEquiv (F : Type*) [CommRing F] [CharP F 2] {n : ℕ}
    (hn : Odd n) :
    (Ideal.span {Polynomial.X ^ n - 1}).map (muPolyRingEquiv F : (DualNumber F)[X] →+* _) =
      Ideal.span {Polynomial.X ^ n - Polynomial.C (onePlusU F)} := by
  rw [Ideal.map_span, Set.image_singleton]
  change Ideal.span {muPolyRingEquiv F (Polynomial.X ^ n - 1)} = _
  rw [muPolyRingEquiv_X_pow_sub_one F hn]
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_singleton_le_iff_mem]
    have hmem : Polynomial.C (onePlusU F) *
        (Polynomial.C (onePlusU F) * (Polynomial.X ^ n - Polynomial.C (onePlusU F))) ∈
        Ideal.span {Polynomial.C (onePlusU F) * (Polynomial.X ^ n - Polynomial.C (onePlusU F))} :=
      Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    rw [← mul_assoc, ← C_mul, onePlusU_sq, C_1, one_mul] at hmem
    exact hmem

/-- The ring isomorphism `(DualNumber F)[X] / (X ^ n - 1) ≃+* (DualNumber F)[X] / (X ^ n - (1 + u))`
for odd `n`, given on representatives by `p(X) ↦ p((1 + u) X)`. -/
@[expose] noncomputable def oddLengthMuRingEquiv (F : Type*) [CommRing F] [CharP F 2] {n : ℕ}
    (hn : Odd n) :
    ((DualNumber F)[X] ⧸ Ideal.span {Polynomial.X ^ n - (1 : (DualNumber F)[X])}) ≃+*
      ((DualNumber F)[X] ⧸ Ideal.span {Polynomial.X ^ n - Polynomial.C (onePlusU F)}) :=
  Ideal.quotientEquiv _ _ (muPolyRingEquiv F)
    (idealSpan_X_pow_sub_one_map_muPolyRingEquiv F hn).symm

/-- Action of `oddLengthMuRingEquiv` on quotient representatives. -/
@[simp, grind =]
theorem oddLengthMuRingEquiv_mk (F : Type*) [CommRing F] [CharP F 2] {n : ℕ} (hn : Odd n)
    (p : (DualNumber F)[X]) :
    oddLengthMuRingEquiv F hn (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (Polynomial.aeval (Polynomial.C (onePlusU F) * Polynomial.X) p) := rfl

/-- Action of `(oddLengthMuRingEquiv F hn).symm` on quotient representatives. -/
@[simp, grind =]
theorem oddLengthMuRingEquiv_symm_mk (F : Type*) [CommRing F] [CharP F 2] {n : ℕ} (hn : Odd n)
    (p : (DualNumber F)[X]) :
    (oddLengthMuRingEquiv F hn).symm (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (Polynomial.aeval (Polynomial.C (onePlusU F) * Polynomial.X) p) := rfl

end MuRingEquiv

/-! ### 2. Coordinate Map $\bar{\mu}$, Shift Intertwining, and Theorem 5.1 -/

section BarMuEquiv

/-- The `DualNumber F`-linear involution on `Fin n → DualNumber F` scaling coordinate `i` by
`(1 + u) ^ i`. -/
@[expose] def barMuEquiv (F : Type*) [CommRing F] [CharP F 2] (n : ℕ) :
    (Fin n → DualNumber F) ≃ₗ[DualNumber F] (Fin n → DualNumber F) where
  toFun c i := onePlusU F ^ (i : ℕ) * c i
  invFun c i := onePlusU F ^ (i : ℕ) * c i
  left_inv c := funext fun i ↦ by
    dsimp only
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, sq, onePlusU_sq, one_pow, one_mul]
  right_inv c := funext fun i ↦ by
    dsimp only
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, sq, onePlusU_sq, one_pow, one_mul]
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Definitional unfolding of `barMuEquiv`. -/
theorem barMuEquiv_def (F : Type*) [CommRing F] [CharP F 2] (n : ℕ) :
    barMuEquiv F n =
      { toFun := fun c i ↦ onePlusU F ^ (i : ℕ) * c i
        invFun := fun c i ↦ onePlusU F ^ (i : ℕ) * c i
        left_inv := (barMuEquiv F n).left_inv
        right_inv := (barMuEquiv F n).right_inv
        map_add' := (barMuEquiv F n).map_add'
        map_smul' := (barMuEquiv F n).map_smul' } := rfl

/-- Coordinate evaluation of `barMuEquiv`. -/
@[simp, grind =]
theorem barMuEquiv_apply {F : Type*} [CommRing F] [CharP F 2] (n : ℕ)
    (c : Fin n → DualNumber F) (i : Fin n) :
    barMuEquiv F n c i = onePlusU F ^ (i : ℕ) * c i := rfl

/-- `barMuEquiv` is self-inverse. -/
@[simp, grind =]
theorem barMuEquiv_symm_eq (F : Type*) [CommRing F] [CharP F 2] (n : ℕ) :
    (barMuEquiv F n).symm = barMuEquiv F n := rfl

/-- `barMuEquiv F n` is an involution on `Fin n → DualNumber F`. -/
theorem barMuEquiv_involutive (F : Type*) [CommRing F] [CharP F 2] (n : ℕ)
    (c : Fin n → DualNumber F) :
    barMuEquiv F n (barMuEquiv F n c) = c :=
  (barMuEquiv F n).left_inv c

/-- For odd `n`, `barMuEquiv F n` intertwines the cyclic shift with the `(1 + u)`-constacyclic
shift up to scalar multiplication by `1 + u`. -/
theorem constacyclicShift_barMuEquiv {F : Type*} [CommRing F] [CharP F 2] {n : ℕ} (hn : Odd n)
    (c : Fin n → DualNumber F) :
    TauCeti.constacyclicShift (DualNumber F) n (onePlusUUnit F) (barMuEquiv F n c) =
      onePlusU F • barMuEquiv F n (TauCeti.cyclicShift (DualNumber F) n c) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have : NeZero n := ⟨hn0⟩
  have hpos : 0 < n := NeZero.pos n
  refine funext fun i ↦ ?_
  simp only [TauCeti.constacyclicShift_apply, barMuEquiv_apply, onePlusUUnit_val, Pi.smul_apply,
    TauCeti.cyclicShift_apply, smul_eq_mul]
  split_ifs with hi0
  · have hsymm : ((TauCeti.cyclicShiftPerm n).symm i : ℕ) = n - 1 := by
      rw [TauCeti.cyclicShiftPerm_symm_apply_val, hi0, zero_add,
        Nat.mod_eq_of_lt (Nat.sub_lt hpos Nat.one_pos)]
    rw [hi0, pow_zero, one_mul, hsymm, mul_comm _ (onePlusU F), ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hpos, onePlusU_pow_odd F hn]
  · have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
    have hsymm : ((TauCeti.cyclicShiftPerm n).symm i : ℕ) = (i : ℕ) - 1 := by
      rw [TauCeti.cyclicShiftPerm_symm_apply_val,
        show (i : ℕ) + (n - 1) = ((i : ℕ) - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hsymm, ← mul_assoc, ← pow_succ',
      show (i : ℕ) + 1 = ((i : ℕ) - 1) + 2 by omega, pow_add, sq, onePlusU_sq, mul_one]

/-- A linear code `C` of odd length `n` over `DualNumber F` is cyclic if and only if
`C.map (barMuEquiv F n).toLinearMap` is `(1 + u)`-constacyclic (`Theorem 5.1`). -/
theorem isCyclicCode_iff_isConstacyclicCode_barMuImage {F : Type*} [CommRing F] [CharP F 2]
    {n : ℕ} (hn : Odd n) (C : TauCeti.LinearCode (DualNumber F) (Fin n)) :
    TauCeti.IsCyclicCode C ↔
      TauCeti.IsConstacyclicCode (onePlusUUnit F) (C.map (barMuEquiv F n).toLinearMap) := by
  constructor
  · intro hC
    rw [TauCeti.isConstacyclicCode_iff]
    rintro _ ⟨c, hc, rfl⟩
    change TauCeti.constacyclicShift (DualNumber F) n (onePlusUUnit F) (barMuEquiv F n c) ∈
      C.map (barMuEquiv F n).toLinearMap
    rw [constacyclicShift_barMuEquiv hn]
    exact Submodule.smul_mem _ (onePlusU F) ⟨TauCeti.cyclicShift (DualNumber F) n c, hC c hc, rfl⟩
  · intro hC
    rw [TauCeti.isCyclicCode_iff]
    intro c hc
    have hmem : barMuEquiv F n c ∈ C.map (barMuEquiv F n).toLinearMap := ⟨c, hc, rfl⟩
    have hshift : TauCeti.constacyclicShift (DualNumber F) n (onePlusUUnit F) (barMuEquiv F n c) ∈
        C.map (barMuEquiv F n).toLinearMap := hC _ hmem
    rw [constacyclicShift_barMuEquiv hn] at hshift
    have hsmul :
        onePlusU F • (onePlusU F • barMuEquiv F n (TauCeti.cyclicShift (DualNumber F) n c)) ∈
          C.map (barMuEquiv F n).toLinearMap := Submodule.smul_mem _ (onePlusU F) hshift
    rw [smul_smul, onePlusU_sq, one_smul] at hsmul
    rcases hsmul with ⟨w, hw, hw_eq⟩
    exact (barMuEquiv F n).injective hw_eq ▸ hw

/-- Counterexample showing that closure under the cyclic shift does not imply closure under the
`(1 + u)`-constacyclic shift after applying `barMuEquiv` for nonlinear subsets of `R^n`: for
`F = ZMod 2` and `n = 3`, the 3-element standard basis set is cyclic, while its `barMuEquiv`
image is not `(1 + u)`-constacyclic. -/
theorem exists_nonlinear_cyclicCode_not_constacyclic :
    ∃ S : Set (Fin 3 → DualNumber (ZMod 2)),
      S.Nonempty ∧
      TauCeti.cyclicShift (DualNumber (ZMod 2)) 3 '' S = S ∧
      TauCeti.constacyclicShift (DualNumber (ZMod 2)) 3 (onePlusUUnit (ZMod 2)) ''
        (barMuEquiv (ZMod 2) 3 '' S) ≠ barMuEquiv (ZMod 2) 3 '' S := by
  let e0 : Fin 3 → DualNumber (ZMod 2) := ![1, 0, 0]
  let e1 : Fin 3 → DualNumber (ZMod 2) := ![0, 1, 0]
  let e2 : Fin 3 → DualNumber (ZMod 2) := ![0, 0, 1]
  refine ⟨{e0, e1, e2}, ⟨e0, by simp⟩, ?_, ?_⟩
  · have hs0 : TauCeti.cyclicShift (DualNumber (ZMod 2)) 3 e0 = e1 := by
      ext i <;> fin_cases i <;> rfl
    have hs1 : TauCeti.cyclicShift (DualNumber (ZMod 2)) 3 e1 = e2 := by
      ext i <;> fin_cases i <;> rfl
    have hs2 : TauCeti.cyclicShift (DualNumber (ZMod 2)) 3 e2 = e0 := by
      ext i <;> fin_cases i <;> rfl
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, rfl | rfl | rfl, rfl⟩
      · exact Or.inr (Or.inl hs0)
      · exact Or.inr (Or.inr hs1)
      · exact Or.inl hs2
    · rintro (rfl | rfl | rfl)
      · exact ⟨e2, Or.inr (Or.inr rfl), hs2⟩
      · exact ⟨e0, Or.inl rfl, hs0⟩
      · exact ⟨e1, Or.inr (Or.inl rfl), hs1⟩
  · intro heq
    have hshift_mem :
        TauCeti.constacyclicShift (DualNumber (ZMod 2)) 3 (onePlusUUnit (ZMod 2))
          (barMuEquiv (ZMod 2) 3 e2) ∈ barMuEquiv (ZMod 2) 3 '' {e0, e1, e2} := by
      rw [← heq]; exact ⟨barMuEquiv (ZMod 2) 3 e2, ⟨e2, by simp, rfl⟩, rfl⟩
    rcases hshift_mem with ⟨y, hy, hy_eq⟩
    have h0 := congrFun hy_eq 0
    have h0_lhs :
        TauCeti.constacyclicShift (DualNumber (ZMod 2)) 3 (onePlusUUnit (ZMod 2))
          (barMuEquiv (ZMod 2) 3 e2) 0 = onePlusU (ZMod 2) := by
      rw [TauCeti.constacyclicShift_apply]
      have hz : ((0 : Fin 3) : ℕ) = 0 := rfl
      have hsymm : (TauCeti.cyclicShiftPerm 3).symm 0 = 2 := by
        apply Fin.ext
        rw [TauCeti.cyclicShiftPerm_symm_apply_val]
        rfl
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz h), hsymm, barMuEquiv_apply, onePlusUUnit_val]
      have he2_2 : e2 2 = 1 := rfl
      rw [Fin.val_two, he2_2, mul_one, sq, onePlusU_sq, one_mul]
    rw [h0_lhs] at h0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · have h0_rhs : barMuEquiv (ZMod 2) 3 e0 0 = 1 := by ext <;> simp [e0]
      rw [h0_rhs] at h0
      exact absurd (congrArg TrivSqZeroExt.snd h0) (by simp [onePlusU_def])
    · have h0_rhs : barMuEquiv (ZMod 2) 3 e1 0 = 0 := by ext <;> simp [e1]
      rw [h0_rhs] at h0
      exact absurd (congrArg TrivSqZeroExt.fst h0) (by simp [onePlusU_def])
    · have h0_rhs : barMuEquiv (ZMod 2) 3 e2 0 = 0 := by ext <;> simp [e2]
      rw [h0_rhs] at h0
      exact absurd (congrArg TrivSqZeroExt.fst h0) (by simp [onePlusU_def])

end BarMuEquiv

/-! ### 3. Nechaev Permutation and Gray Map Intertwining (`Theorem 5.3`) -/

section NechaevPermutation

/-- The block-level Nechaev permutation on `Fin (2 * n)`, swapping `i` and `n + i` whenever
`i % n` is odd and fixing indices with `i % n` even. -/
@[expose] def nechaevBlockPerm (n : ℕ) : Equiv.Perm (Fin (2 * n)) where
  toFun k :=
    if Odd (k.1 % n) then
      if h : k.1 < n then ⟨k.1 + n, by omega⟩ else ⟨k.1 - n, by omega⟩
    else k
  invFun k :=
    if Odd (k.1 % n) then
      if h : k.1 < n then ⟨k.1 + n, by omega⟩ else ⟨k.1 - n, by omega⟩
    else k
  left_inv k := by
    dsimp only
    by_cases hodd : Odd (k.1 % n)
    · simp only [hodd, ↓reduceIte]
      by_cases hlt : k.1 < n
      · simp only [hlt, ↓reduceDIte, Nat.add_mod_right, hodd, ↓reduceIte,
          show ¬ (k.1 + n < n) by omega]
        ext; dsimp only; omega
      · have hk_eq : (k.1 - n) + n = k.1 := by omega
        have hmod : (k.1 - n) % n = k.1 % n := by conv_rhs => rw [← hk_eq, Nat.add_mod_right]
        simp only [hlt, ↓reduceDIte, hmod, hodd, ↓reduceIte, show k.1 - n < n by omega]
        ext; dsimp only; omega
    · simp only [hodd, ↓reduceIte]
  right_inv k := by
    dsimp only
    by_cases hodd : Odd (k.1 % n)
    · simp only [hodd, ↓reduceIte]
      by_cases hlt : k.1 < n
      · simp only [hlt, ↓reduceDIte, Nat.add_mod_right, hodd, ↓reduceIte,
          show ¬ (k.1 + n < n) by omega]
        ext; dsimp only; omega
      · have hk_eq : (k.1 - n) + n = k.1 := by omega
        have hmod : (k.1 - n) % n = k.1 % n := by conv_rhs => rw [← hk_eq, Nat.add_mod_right]
        simp only [hlt, ↓reduceDIte, hmod, hodd, ↓reduceIte, show k.1 - n < n by omega]
        ext; dsimp only; omega
    · simp only [hodd, ↓reduceIte]

/-- `nechaevBlockPerm n` is self-inverse. -/
@[simp, grind =]
theorem nechaevBlockPerm_symm (n : ℕ) : (nechaevBlockPerm n).symm = nechaevBlockPerm n := rfl

/-- `nechaevBlockPerm n` is an involution. -/
theorem nechaevBlockPerm_apply_apply (n : ℕ) (k : Fin (2 * n)) :
    nechaevBlockPerm n (nechaevBlockPerm n k) = k :=
  (nechaevBlockPerm n).left_inv k

/-- `nechaevBlockPerm n ^ 2 = 1`. -/
@[simp, grind =]
theorem nechaevBlockPerm_sq (n : ℕ) : nechaevBlockPerm n ^ 2 = 1 := by
  ext k; rw [sq, Equiv.Perm.mul_apply, nechaevBlockPerm_apply_apply, Equiv.Perm.one_apply]

/-- Canonical equivalence `Fin 2 × Fin n ≃ Fin (2 * n)` sending `(b, i) ↦ b * n + i`. -/
@[expose] def twoMulEquiv (n : ℕ) : Fin 2 × Fin n ≃ Fin (2 * n) where
  toFun x := ⟨x.1.1 * n + x.2.1, by
    have hi : x.2.1 < n := x.2.2
    rcases x.1 with ⟨_ | _ | _, _⟩ <;> simp <;> omega⟩
  invFun k :=
    have h2n0 : 2 * n ≠ 0 := fun h0 ↦ Fin.elim0 (h0 ▸ k)
    have hn_pos : 0 < n := by omega
    (⟨k.1 / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr (by have := k.2; omega)⟩,
     ⟨k.1 % n, Nat.mod_lt _ hn_pos⟩)
  left_inv x := by
    rcases x with ⟨b, i⟩
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ Fin.elim0 (hn0 ▸ i)
    ext <;> dsimp
    · rw [mul_comm b.1 n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt i.2, add_zero]
    · rw [mul_comm b.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
  right_inv k := by ext; dsimp only; rw [mul_comm, Nat.div_add_mod]

/-- The Nechaev coordinate permutation `π^{⊗ m}` on `Fin (2 * m * n)`, applying
`nechaevBlockPerm n` to `(b, i) ∈ Fin 2 × Fin n` and fixing the basis coordinate `j : Fin m`
(`Definition 5.2`). -/
@[expose] def nechaevPerm (m n : ℕ) : Equiv.Perm (Fin (2 * m * n)) :=
  (blockIndexEquiv m n).permCongr
    (((twoMulEquiv n).permCongr.symm (nechaevBlockPerm n)).prodCongr (Equiv.refl (Fin m)))

/-- Action of `nechaevPerm m n` on block coordinates `((b, i), j)`: swaps `b = 0` and `b = 1` when
`Odd i.1`, and fixes `b` when `Even i.1`. -/
theorem nechaevPerm_apply_blockIndexEquiv (m n : ℕ) (b : Fin 2) (i : Fin n) (j : Fin m) :
    nechaevPerm m n (blockIndexEquiv m n ((b, i), j)) =
      blockIndexEquiv m n ((if Odd (i : ℕ) then 1 - b else b, i), j) := by
  simp only [nechaevPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map_apply, id_eq]
  congr 2
  have hblk : nechaevBlockPerm n (twoMulEquiv n (b, i)) =
      twoMulEquiv n (if Odd (i : ℕ) then 1 - b else b, i) := by
    apply Fin.ext
    dsimp only [nechaevBlockPerm, Equiv.coe_fn_mk, twoMulEquiv]
    rcases b with ⟨_ | _ | _, hb⟩
    · have h0 : (⟨0, hb⟩ : Fin 2) = 0 := rfl
      rw [h0]
      simp only [Fin.val_zero, zero_mul, zero_add, Nat.mod_eq_of_lt i.2]
      split_ifs with hodd hlt
      · have h10 : ((1 - (0 : Fin 2) : Fin 2) : ℕ) = 1 := rfl
        dsimp only; rw [h10, one_mul, add_comm]
      · exact absurd i.2 hlt
      · simp
    · have hb1 : (⟨1, hb⟩ : Fin 2) = 1 := Fin.ext rfl
      rw [hb1]
      simp only [Fin.val_one, one_mul, Nat.add_mod_left, Nat.mod_eq_of_lt i.2]
      split_ifs with hodd hnlt
      · omega
      · have h11 : ((1 - (1 : Fin 2) : Fin 2) : ℕ) = 0 := rfl
        dsimp only; rw [h11, zero_mul, zero_add, Nat.add_sub_cancel_left]
      · simp
    · omega
  exact (Equiv.symm_apply_eq (twoMulEquiv n)).mpr hblk

/-- `nechaevPerm m n` is self-inverse. -/
@[simp, grind =]
theorem nechaevPerm_symm (m n : ℕ) : (nechaevPerm m n).symm = nechaevPerm m n := by
  refine Equiv.ext fun idx ↦ ?_
  obtain ⟨⟨⟨b, i⟩, j⟩, rfl⟩ := (blockIndexEquiv m n).surjective idx
  rw [Equiv.symm_apply_eq, nechaevPerm_apply_blockIndexEquiv, nechaevPerm_apply_blockIndexEquiv]
  split_ifs with hodd
  · have hsub : 1 - (1 - b) = b := by fin_cases b <;> rfl
    rw [hsub]
  · rfl

/-- `nechaevPerm m n ^ 2 = 1`. -/
@[simp, grind =]
theorem nechaevPerm_sq (m n : ℕ) : nechaevPerm m n ^ 2 = 1 := by
  ext idx; rw [sq, Equiv.Perm.mul_apply]; nth_rw 1 [← nechaevPerm_symm]
  rw [Equiv.symm_apply_apply, Equiv.Perm.one_apply]

/-- For odd `n`, the Gray map intertwines `barMuEquiv` with the Nechaev permutation
`nechaevPerm m n` (`Theorem 5.3`): `Φ (barMuEquiv F n c) = Φ c ∘ (nechaevPerm m n).symm`. -/
theorem grayMap_barMuEquiv {F : Type*} [Field F] [CharP F 2] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (_hn : Odd n) (c : Fin n → DualNumber F) :
    grayMap B n (barMuEquiv F n c) = fun idx ↦ grayMap B n c ((nechaevPerm m n).symm idx) := by
  funext idx
  obtain ⟨⟨⟨b, i⟩, j⟩, rfl⟩ := (blockIndexEquiv m n).surjective idx
  rw [nechaevPerm_symm, nechaevPerm_apply_blockIndexEquiv]
  rcases Nat.even_or_odd (i : ℕ) with heven | hodd
  · have hnot_odd : ¬ Odd (i : ℕ) := Nat.not_odd_iff_even.mpr heven
    simp only [hnot_odd, ↓reduceIte]
    have hci : barMuEquiv F n c i = c i := by
      rw [barMuEquiv_apply, onePlusU_pow_even F heven, one_mul]
    rcases b with ⟨_ | _ | _, hb⟩
    · simp only [Fin.zero_eta, grayMap_apply_fst_block]; rw [hci]
    · have hb1 : (⟨1, hb⟩ : Fin 2) = 1 := Fin.ext rfl
      rw [hb1]; simp only [grayMap_apply_snd_block]; rw [hci]
    · omega
  · simp only [hodd, ↓reduceIte]
    have hci : barMuEquiv F n c i = onePlusU F * c i := by
      rw [barMuEquiv_apply, onePlusU_pow_odd F hodd]
    have hsum : (onePlusU F * c i).fst + (onePlusU F * c i).snd = (c i).snd := by
      rw [onePlusU_mul_fst, onePlusU_mul_snd, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rcases b with ⟨_ | _ | _, hb⟩
    · have hsub : (1 : Fin 2) - 0 = 1 := rfl
      simp only [Fin.zero_eta, grayMap_apply_fst_block, hsub, grayMap_apply_snd_block]
      rw [hci, onePlusU_mul_snd]
    · have hb1 : (⟨1, hb⟩ : Fin 2) = 1 := Fin.ext rfl
      rw [hb1]
      have hsub : (1 : Fin 2) - 1 = 0 := rfl
      simp only [grayMap_apply_snd_block, hsub, grayMap_apply_fst_block]; rw [hci, hsum]
    · omega

end NechaevPermutation

/-! ### 4. Gray Images of Constacyclic and Odd-Length Cyclic Codes (`Corollary 5.4`) -/

section GrayImageQuasiCyclic

/-- The binary Gray image of a `(1 + u)`-constacyclic linear code of length `n` over
`DualNumber F` is a binary quasi-cyclic code of index `m` and length `2 * m * n`. -/
theorem isQuasiCyclicCode_grayImage_of_isConstacyclicCode {F : Type*} [Field F] [CharP F 2]
    [Algebra (ZMod 2) F] {m n : ℕ} (B : Module.Basis (Fin m) (ZMod 2) F)
    {D : TauCeti.LinearCode (DualNumber F) (Fin n)}
    (hD : TauCeti.IsConstacyclicCode (onePlusUUnit F) D) :
    TauCeti.IsQuasiCyclicCode m (grayImage B D) :=
  (isConstacyclicCode_iff_isQuasiCyclicCode_grayImage B D).mp hD

/-- For odd `n` and any linear code `C` over `DualNumber F`, `grayImage B C` is permutation
equivalent via `nechaevPerm m n` to `grayImage B (C.map (barMuEquiv F n).toLinearMap)`. -/
theorem isPermutationEquivalent_grayImage_cyclicCode {F : Type*} [Field F] [CharP F 2]
    [Algebra (ZMod 2) F] {m n : ℕ} (B : Module.Basis (Fin m) (ZMod 2) F) (hn : Odd n)
    (C : TauCeti.LinearCode (DualNumber F) (Fin n)) :
    TauCeti.IsPermutationEquivalent (grayImage B C)
      (grayImage B (C.map (barMuEquiv F n).toLinearMap)) := by
  rw [TauCeti.isPermutationEquivalent_iff]
  refine ⟨nechaevPerm m n, ?_⟩
  ext v
  simp only [Submodule.mem_map, grayImage_def, Submodule.restrictScalars_mem, LinearEquiv.coe_coe,
    LinearEquiv.funCongrLeft_apply]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨barMuEquiv F n c, ⟨c, hc, rfl⟩, ?_⟩
    ext idx
    exact congrFun (grayMap_barMuEquiv B hn c) idx
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨grayMap B n c, ⟨c, hc, rfl⟩, ?_⟩
    ext idx
    exact (congrFun (grayMap_barMuEquiv B hn c) idx).symm

/-- When `C` is a cyclic linear code of odd length `n`, `grayImage B (C.map (barMuEquiv F n))` is
a binary quasi-cyclic code of index `m` and length `2 * m * n` (`Corollary 5.4`). -/
theorem isQuasiCyclicCode_grayImage_barMuImage {F : Type*} [Field F] [CharP F 2]
    [Algebra (ZMod 2) F] {m n : ℕ} (B : Module.Basis (Fin m) (ZMod 2) F) (hn : Odd n)
    {C : TauCeti.LinearCode (DualNumber F) (Fin n)} (hC : TauCeti.IsCyclicCode C) :
    TauCeti.IsQuasiCyclicCode m (grayImage B (C.map (barMuEquiv F n).toLinearMap)) :=
  isQuasiCyclicCode_grayImage_of_isConstacyclicCode B
    ((isCyclicCode_iff_isConstacyclicCode_barMuImage hn C).mp hC)

end GrayImageQuasiCyclic

end Papers.arxiv_1712_02081
