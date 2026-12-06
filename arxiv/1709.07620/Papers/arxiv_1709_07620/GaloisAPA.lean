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

public import Papers.arxiv_1709_07620.GaloisField256
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AES and Affine-Power-Affine (APA) S-Boxes for `arXiv:1709.07620v1`

Algebraic complexity theorems and printed-table audit for Section 3.3 of Musheer Ahmad and Akshay
Chopra, *Chaotic Dynamic S Boxes Based Substitution Approach for Digital Images*
(`arXiv:1709.07620v1`):

- **AES S-box (`A ∘ P` over `GF256AES`, `0x11b`)**: bijectivity, exact agreement on all `256`
  elements with the 9-term algebraic expression (`paper.md`, line 94), and uniqueness.
- **Cui & Cao APA S-box (`A ∘ P ∘ A` over `GF256CuiCao`, `0x11d`)**: bijectivity, exact agreement
  on all `256` elements with the 256-entry algebraic expression table (`paper.md`, lines 129–148)
  having **exactly `253` nonzero coefficients** (zero at degrees `0x2C`, `0x6A`, `0xFF`), and
  uniqueness among polynomials of degree `< 256`.
- **Section 3.3 formalization-note witnesses**: (i) over `0x11b` (stated on line 55),
  `(A ∘ P ∘ A)(0) = 0xFB ≠ 0x8C`; (ii) the printed APA S-box table (`paper.md`, lines 102–125)
  matches `apaSBoxCuiCaoByte` on `254/256` entries and fails injectivity at `0x11` (`80` vs `A0`)
  and `0x27` (`AF` vs `A5`).

## Main definitions

- `Papers.arxiv_1709_07620.aesSBox`, `aesSBoxByte`, `aesAlgebraicPoly`: AES S-box & 9-term poly.
- `Papers.arxiv_1709_07620.apaSBoxCuiCao`, `apaSBoxCuiCaoByte`, `cuiCaoAPAPoly`: APA S-box &
  253-term polynomial.
- `Papers.arxiv_1709_07620.apaSBoxAES`, `apaSBoxAESByte`, `printedAPATableByte`: AES-modulus
  APA S-box and printed lookup table.

## Main results

- `Papers.arxiv_1709_07620.aesSBox_eq_algebraicPoly`, `aesAlgebraicPoly_support_card`:
  exact 9-term AES algebraic expression (`paper.md`, line 94).
- `Papers.arxiv_1709_07620.apaSBoxCuiCao_eq_poly`, `cuiCaoAPAPoly_support_card`,
  `cuiCaoAPAPoly_unique`: exact 253-term Cui–Cao APA algebraic expression (`paper.md`, §3.3).
- `Papers.arxiv_1709_07620.printedAPATableByte_not_injective`,
  `printedAPATableByte_eq_cuiCao_of_ne`, `apaSBoxAESByte_zero_ne_printed`: Section 3.3 notes.
-/

public section

namespace Papers.arxiv_1709_07620

open Polynomial

/-! ### Linearized Polynomial Representation of `A` and `A⁻¹` -/

local instance instCommutativeBitVec8Xor :
    Std.Commutative (fun a b : BitVec 8 ↦ a ^^^ b) :=
  ⟨BitVec.xor_comm⟩

local instance instAssociativeBitVec8Xor :
    Std.Associative (fun a b : BitVec 8 ↦ a ^^^ b) :=
  ⟨BitVec.xor_assoc⟩

private theorem bitVec_eq_xor_basis (x : BitVec 8) :
    x = Finset.fold (fun a b : BitVec 8 ↦ a ^^^ b) 0#8
      (fun i : Fin 8 ↦ if x.getLsbD i.val then 1#8 <<< i.val else 0#8)
      Finset.univ := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hfold : ∀ (s : Finset (Fin 8)) (k : ℕ),
      (Finset.fold (fun a b : BitVec 8 ↦ a ^^^ b) 0#8
        (fun i : Fin 8 ↦ if x.getLsbD i.val then 1#8 <<< i.val else 0#8)
        s).getLsbD k =
        if h : k < 8 then (decide (⟨k, h⟩ ∈ s) && x.getLsbD k) else false := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro k; split_ifs <;> simp
    | insert a s ha ih =>
      intro k
      rw [Finset.fold_insert ha, BitVec.getLsbD_xor, ih]
      by_cases hk8 : k < 8
      · simp only [hk8, ↓reduceDIte, Finset.mem_insert]
        by_cases hka : k = a.val
        · have ha_eq : (⟨k, hk8⟩ : Fin 8) = a := Fin.ext hka
          subst ha_eq
          have hnot : (⟨k, hk8⟩ : Fin 8) ∉ s := ha
          simp only [true_or, decide_true, Bool.true_and, decide_eq_false hnot, Bool.false_and,
            Bool.xor_false]
          cases hx : x.getLsbD k with
          | false => simp
          | true =>
            simp only [↓reduceIte, BitVec.getLsbD_shiftLeft, hk8, decide_true, Bool.true_and]
            simp
        · have hne : (⟨k, hk8⟩ : Fin 8) ≠ a := fun h ↦ hka (congrArg Fin.val h)
          simp only [hne, false_or]
          have hbit0 : (if x.getLsbD a.val then 1#8 <<< a.val else 0#8).getLsbD k = false := by
            split_ifs with hxa
            · rw [BitVec.getLsbD_shiftLeft]
              by_cases hle : a.val ≤ k
              · have hpos : k - a.val ≠ 0 := by omega
                simp [hk8, hpos]
              · simp [hle]
            · simp
          rw [hbit0, Bool.false_xor]
      · simp only [hk8, ↓reduceDIte]
        have hbit0 : (if x.getLsbD a.val then 1#8 <<< a.val else 0#8).getLsbD k = false := by
          split_ifs <;> simp [BitVec.getLsbD_shiftLeft, hk8]
        rw [hbit0]; rfl
  rw [hfold Finset.univ k]
  simp [hk]

private theorem byteEquiv_linear_of_basis {K : Type*} [Field K] [CharP K 2]
    (e : BitVec 8 ≃ K) (he0 : e 0#8 = 0)
    (hexor : ∀ a b, e (a ^^^ b) = e a + e b)
    (f : BitVec 8 → BitVec 8) (hf_xor : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (lam : Fin 8 → BitVec 8)
    (hbasis : ∀ i : Fin 8, e (f (1#8 <<< i.val)) =
      ∑ j : Fin 8, e (lam j) * (e (1#8 <<< i.val)) ^ (2 ^ j.val)) (x : BitVec 8) :
    e (f x) = ∑ j : Fin 8, e (lam j) * (e x) ^ (2 ^ j.val) := by
  have hf0 : f 0#8 = 0#8 := by
    have h := hf_xor 0#8 0#8
    simp only [BitVec.xor_zero] at h
    have := congrArg (· ^^^ f 0#8) h
    simpa [BitVec.xor_self, BitVec.xor_assoc] using this.symm
  have hlin_poly : ∀ a b : K,
      (∑ j : Fin 8, e (lam j) * (a + b) ^ (2 ^ j.val)) =
        (∑ j : Fin 8, e (lam j) * a ^ (2 ^ j.val)) +
          (∑ j : Fin 8, e (lam j) * b ^ (2 ^ j.val)) := by
    intro a b
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_pow_char_pow a b 2 j.val, mul_add]
  have hmain : ∀ s : Finset (Fin 8),
      let v := Finset.fold (fun a b : BitVec 8 ↦ a ^^^ b) 0#8
        (fun i : Fin 8 ↦ if x.getLsbD i.val then 1#8 <<< i.val else 0#8) s
      e (f v) = ∑ j : Fin 8, e (lam j) * (e v) ^ (2 ^ j.val) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.fold_empty, hf0, he0]
      symm
      apply Finset.sum_eq_zero
      intro j _
      rw [zero_pow (by positivity), mul_zero]
    | insert a s ha ih =>
      dsimp only at ih ⊢
      rw [Finset.fold_insert ha, hf_xor, hexor, hexor, ih, hlin_poly]
      congr 1
      split_ifs with hxa
      · exact hbasis a
      · rw [hf0, he0]
        symm
        apply Finset.sum_eq_zero
        intro j _
        rw [zero_pow (by positivity), mul_zero]
  have htop := hmain Finset.univ
  dsimp only at htop
  rwa [← bitVec_eq_xor_basis x] at htop

/-- Linearized polynomial coefficients `λ_j` of `A_lin` over `GF256AES` (`0x11b`), matching the
8 non-constant terms of `paper.md`, line 94. -/
private def aesLinCoeffs : Fin 8 → BitVec 8
  | 0 => 0x05#8 | 1 => 0x09#8 | 2 => 0xF9#8 | 3 => 0x25#8
  | 4 => 0xF4#8 | 5 => 0x01#8 | 6 => 0xB5#8 | 7 => 0x8F#8

/-- Linearized polynomial coefficients `λ_j` of `A_lin` over `GF256CuiCao` (`0x11d`). -/
private def cuiCaoALinCoeffs : Fin 8 → BitVec 8
  | 0 => 0x04#8 | 1 => 0x0D#8 | 2 => 0x76#8 | 3 => 0xCC#8
  | 4 => 0x56#8 | 5 => 0xAF#8 | 6 => 0xC7#8 | 7 => 0x92#8

/-- Linearized polynomial coefficients `μ_j` of `A⁻¹_lin` over `GF256CuiCao` (`0x11d`). -/
private def cuiCaoAInvLinCoeffs : Fin 8 → BitVec 8
  | 0 => 0x56#8 | 1 => 0x1E#8 | 2 => 0x8B#8 | 3 => 0x71#8
  | 4 => 0xFC#8 | 5 => 0x6F#8 | 6 => 0x29#8 | 7 => 0x42#8

private theorem fold_xor_byteEquiv {K : Type*} [Field K] (e : BitVec 8 ≃ K)
    (he0 : e 0#8 = 0) (hexor : ∀ a b, e (a ^^^ b) = e a + e b) (g : Fin 8 → BitVec 8) :
    e (Finset.fold (· ^^^ ·) 0#8 g Finset.univ) = ∑ j : Fin 8, e (g j) := by
  classical
  have h : ∀ s : Finset (Fin 8), e (Finset.fold (· ^^^ ·) 0#8 g s) = ∑ j ∈ s, e (g j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [he0]
    | insert a s ha ih => rw [Finset.fold_insert ha, Finset.sum_insert ha, hexor, ih]
  exact h Finset.univ

private theorem affineAES_eq_linearized (x : GF256AES) :
    affineAES x = byteEquivAES 0x63#8 +
      ∑ j : Fin 8, byteEquivAES (aesLinCoeffs j) * x ^ (2 ^ j.val) := by
  obtain ⟨b, rfl⟩ := byteEquivAES.surjective x
  rw [affineAES_byteEquiv, affineByte_eq_xor, byteEquivAES_xor, add_comm]
  congr 1
  refine byteEquiv_linear_of_basis byteEquivAES byteEquivAES_zero byteEquivAES_xor
    affineLinByte affineLinByte_xor aesLinCoeffs ?_ b
  intro i
  have hcomp : ∀ j : Fin 8,
      byteEquivAES (aesLinCoeffs j) * (byteEquivAES (1#8 <<< i.val)) ^ (2 ^ j.val) =
        byteEquivAES (gfMul 0x1b#8 (aesLinCoeffs j) (gfPow 0x1b#8 (1#8 <<< i.val) (2 ^ j.val))) :=
    fun j ↦ by rw [byteEquivAES_mul, byteEquivAES_pow]
  simp_rw [hcomp]
  rw [← fold_xor_byteEquiv byteEquivAES byteEquivAES_zero byteEquivAES_xor]
  congr 1
  clear hcomp
  revert i
  decide

private theorem affineCuiCao_eq_linearized (x : GF256CuiCao) :
    affineCuiCao x = byteEquivCuiCao 0x63#8 +
      ∑ j : Fin 8, byteEquivCuiCao (cuiCaoALinCoeffs j) * x ^ (2 ^ j.val) := by
  obtain ⟨b, rfl⟩ := byteEquivCuiCao.surjective x
  rw [affineCuiCao_byteEquiv, affineByte_eq_xor, byteEquivCuiCao_xor, add_comm]
  congr 1
  refine byteEquiv_linear_of_basis byteEquivCuiCao byteEquivCuiCao_zero byteEquivCuiCao_xor
    affineLinByte affineLinByte_xor cuiCaoALinCoeffs ?_ b
  intro i
  have hcomp : ∀ j : Fin 8,
      byteEquivCuiCao (cuiCaoALinCoeffs j) * (byteEquivCuiCao (1#8 <<< i.val)) ^ (2 ^ j.val) =
        byteEquivCuiCao
          (gfMul 0x1d#8 (cuiCaoALinCoeffs j) (gfPow 0x1d#8 (1#8 <<< i.val) (2 ^ j.val))) :=
    fun j ↦ by rw [byteEquivCuiCao_mul, byteEquivCuiCao_pow]
  simp_rw [hcomp]
  rw [← fold_xor_byteEquiv byteEquivCuiCao byteEquivCuiCao_zero byteEquivCuiCao_xor]
  congr 1
  clear hcomp
  revert i
  decide

private theorem affineCuiCaoInv_eq_linearized (x : GF256CuiCao) :
    affineCuiCaoInv x = byteEquivCuiCao 0x05#8 +
      ∑ j : Fin 8, byteEquivCuiCao (cuiCaoAInvLinCoeffs j) * x ^ (2 ^ j.val) := by
  obtain ⟨b, rfl⟩ := byteEquivCuiCao.surjective x
  have hc : affineLinByteInv 0x63#8 = 0x05#8 := by decide
  rw [affineCuiCaoInv_byteEquiv, affineByteInv_eq_xor, affineLinByteInv_xor, hc,
    byteEquivCuiCao_xor, add_comm]
  congr 1
  refine byteEquiv_linear_of_basis byteEquivCuiCao byteEquivCuiCao_zero byteEquivCuiCao_xor
    affineLinByteInv affineLinByteInv_xor cuiCaoAInvLinCoeffs ?_ b
  intro i
  have hcomp : ∀ j : Fin 8,
      byteEquivCuiCao (cuiCaoAInvLinCoeffs j) * (byteEquivCuiCao (1#8 <<< i.val)) ^ (2 ^ j.val) =
        byteEquivCuiCao (gfMul 0x1d#8 (cuiCaoAInvLinCoeffs j)
          (gfPow 0x1d#8 (1#8 <<< i.val) (2 ^ j.val))) :=
    fun j ↦ by rw [byteEquivCuiCao_mul, byteEquivCuiCao_pow]
  simp_rw [hcomp]
  rw [← fold_xor_byteEquiv byteEquivCuiCao byteEquivCuiCao_zero byteEquivCuiCao_xor]
  congr 1
  clear hcomp
  revert i
  decide

/-! ### AES S-Box (`A ∘ P`) and Exact 9-Term Algebraic Expression (Line 94) -/

/-- The Rijndael AES S-box `S_AES(x) = A(P(x))` on `GF256AES` (`paper.md`, Section 3.3). -/
noncomputable def aesSBox (x : GF256AES) : GF256AES :=
  affineAES (powerMap x)

/-- Computable byte-level Rijndael AES S-box over `0x11b`. -/
def aesSBoxByte (x : BitVec 8) : BitVec 8 :=
  affineByte (gfInv 0x1b#8 x)

/-- The AES S-box is a bijection on `GF256AES`. -/
theorem aesSBox_bijective : Function.Bijective aesSBox :=
  (Function.bijective_iff_has_inverse.mpr
    ⟨affineAESInv, affineAESInv_affineAES, affineAES_affineAESInv⟩).comp powerMap_bijective

/-- Exact 9-term algebraic polynomial representing the AES S-box (`paper.md`, Section 3.3,
line 94):
`05 x^FE + 09 x^FD + F9 x^FB + 25 x^F7 + F4 x^EF + 01 x^DF + B5 x^BF + 8F x^7F + 63`. -/
noncomputable def aesAlgebraicPoly : Polynomial GF256AES :=
  C (byteEquivAES 0x05#8) * X ^ 0xFE +
  C (byteEquivAES 0x09#8) * X ^ 0xFD +
  C (byteEquivAES 0xF9#8) * X ^ 0xFB +
  C (byteEquivAES 0x25#8) * X ^ 0xF7 +
  C (byteEquivAES 0xF4#8) * X ^ 0xEF +
  C (byteEquivAES 0x01#8) * X ^ 0xDF +
  C (byteEquivAES 0xB5#8) * X ^ 0xBF +
  C (byteEquivAES 0x8F#8) * X ^ 0x7F +
  C (byteEquivAES 0x63#8)

/-- Uniqueness of interpolation polynomials of degree `< 256` over a field of order `256`. -/
theorem poly_eq_of_eval_eq {K : Type*} [Field K] [Fintype K] (hcard : Fintype.card K = 256)
    {p q : Polynomial K} (hp : p.natDegree < 256) (hq : q.natDegree < 256)
    (heval : ∀ x : K, p.eval x = q.eval x) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (p - q).natDegree < 256 := lt_of_le_of_lt (Polynomial.natDegree_sub_le p q)
    (max_lt hp hq)
  have hroots : ∀ x : K, x ∈ (p - q).roots := fun x ↦ by
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot.def, Polynomial.eval_sub, heval x, sub_self]
  have hcard_le : (Finset.univ : Finset K).card ≤ (p - q).roots.card := by
    have hsub_ms : (Finset.univ : Finset K).val ≤ (p - q).roots :=
      (Multiset.le_iff_subset Finset.univ.nodup).mpr fun x _ ↦ hroots x
    exact Multiset.card_le_card hsub_ms
  have hbound := Polynomial.card_roots' (p - q)
  rw [Finset.card_univ, hcard] at hcard_le
  omega

/-- The Rijndael AES S-box agrees on all 256 elements of `GF256AES` with the 9-term algebraic
expression of `paper.md`, Section 3.3, line 94. -/
theorem aesSBox_eq_algebraicPoly (x : GF256AES) : aesSBox x = aesAlgebraicPoly.eval x := by
  unfold aesSBox
  rw [affineAES_eq_linearized, powerMap_eq_pow_254 card_GF256AES]
  have hpow : ∀ j : Fin 8, (x ^ 254) ^ (2 ^ j.val) = x ^ (255 - 2 ^ j.val) := by
    intro j
    by_cases hx : x = 0
    · subst hx
      have hpos1 : 0 < 254 := by decide
      have hpos2 : 0 < 2 ^ j.val := by positivity
      have hpos3 : 0 < 255 - 2 ^ j.val := by fin_cases j <;> decide
      rw [zero_pow hpos1.ne', zero_pow hpos2.ne', zero_pow hpos3.ne']
    · rw [← pow_mul]
      have hmod : 254 * 2 ^ j.val = (2 ^ j.val - 1) * 255 + (255 - 2 ^ j.val) := by
        fin_cases j <;> decide
      rw [hmod, pow_add, pow_mul', pow_255_eq_one_of_ne_zero card_GF256AES hx, one_pow, one_mul]
  simp_rw [hpow]
  rw [Fin.sum_univ_eight]
  simp only [aesAlgebraicPoly, aesLinCoeffs, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  change byteEquivAES 0x63#8 + (byteEquivAES 0x05#8 * x ^ 0xFE + byteEquivAES 0x09#8 * x ^ 0xFD +
      byteEquivAES 0xF9#8 * x ^ 0xFB + byteEquivAES 0x25#8 * x ^ 0xF7 +
      byteEquivAES 0xF4#8 * x ^ 0xEF + byteEquivAES 0x01#8 * x ^ 0xDF +
      byteEquivAES 0xB5#8 * x ^ 0xBF + byteEquivAES 0x8F#8 * x ^ 0x7F) = _
  ring

/-- The AES S-box algebraic expression (`paper.md`, line 94) has exactly `9` nonzero terms. -/
theorem aesAlgebraicPoly_support_card : aesAlgebraicPoly.support.card = 9 := by
  have hmem : aesAlgebraicPoly.support = {0xFE, 0xFD, 0xFB, 0xF7, 0xEF, 0xDF, 0xBF, 0x7F, 0} := by
    ext k
    simp only [Polynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    have hnz : ∀ b : BitVec 8, b ≠ 0#8 → byteEquivAES b ≠ 0 := fun b hb h ↦
      hb (byteEquivAES.injective (h.trans byteEquivAES_zero.symm))
    simp only [aesAlgebraicPoly, coeff_add, coeff_C_mul_X_pow, coeff_C]
    by_cases hk : k = 0xFE ∨ k = 0xFD ∨ k = 0xFB ∨ k = 0xF7 ∨
        k = 0xEF ∨ k = 0xDF ∨ k = 0xBF ∨ k = 0x7F ∨ k = 0
    · simp only [hk, iff_true]
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using hnz 0x05#8 (by decide)
      · simpa using hnz 0x09#8 (by decide)
      · simpa using hnz 0xF9#8 (by decide)
      · simpa using hnz 0x25#8 (by decide)
      · simpa using hnz 0xF4#8 (by decide)
      · simp
      · simpa using hnz 0xB5#8 (by decide)
      · simpa using hnz 0x8F#8 (by decide)
      · simpa using hnz 0x63#8 (by decide)
    · push Not at hk
      rcases hk with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  rw [hmem]
  decide

/-! ### APA S-Box (`A ∘ P ∘ A`), 253-Term Algebraic Complexity (`0x11d`), and Section 3.3 Audit -/

/-- The Cui–Cao Affine-Power-Affine S-box `S(x) = (A ∘ P ∘ A)(x)` on `GF256CuiCao` (`0x11d`,
`paper.md`, Section 3.3, line 98). -/
noncomputable def apaSBoxCuiCao (x : GF256CuiCao) : GF256CuiCao :=
  affineCuiCao (powerMap (affineCuiCao x))

/-- Computable byte-level Cui–Cao APA S-box over `0x11d`. -/
def apaSBoxCuiCaoByte (x : BitVec 8) : BitVec 8 :=
  affineByte (gfInv 0x1d#8 (affineByte x))

/-- Explicit inverse `A⁻¹ ∘ P ∘ A⁻¹` of the byte-level Cui–Cao APA S-box. -/
def apaSBoxCuiCaoByteInv (y : BitVec 8) : BitVec 8 :=
  affineByteInv (gfInv 0x1d#8 (affineByteInv y))

/-- The APA S-box `A ∘ P ∘ A` formed over the AES modulus `GF256AES` (`0x11b`). -/
noncomputable def apaSBoxAES (x : GF256AES) : GF256AES :=
  affineAES (powerMap (affineAES x))

/-- Computable byte-level APA S-box over the AES modulus `0x11b`. -/
def apaSBoxAESByte (x : BitVec 8) : BitVec 8 :=
  affineByte (gfInv 0x1b#8 (affineByte x))

/-- `byteEquivCuiCao` intertwines `apaSBoxCuiCaoByte` and `apaSBoxCuiCao`. -/
theorem byteEquivCuiCao_apaSBox (x : BitVec 8) :
    byteEquivCuiCao (apaSBoxCuiCaoByte x) = apaSBoxCuiCao (byteEquivCuiCao x) := by
  unfold apaSBoxCuiCaoByte apaSBoxCuiCao
  rw [affineCuiCao_byteEquiv, ← byteEquivCuiCao_inv, affineCuiCao_byteEquiv]

/-- `byteEquivAES` intertwines `apaSBoxAESByte` and `apaSBoxAES`. -/
theorem byteEquivAES_apaSBox (x : BitVec 8) :
    byteEquivAES (apaSBoxAESByte x) = apaSBoxAES (byteEquivAES x) := by
  unfold apaSBoxAESByte apaSBoxAES
  rw [affineAES_byteEquiv, ← byteEquivAES_inv, affineAES_byteEquiv]

/-- The Cui–Cao APA S-box is a bijection on `GF256CuiCao`. -/
theorem apaSBoxCuiCao_bijective : Function.Bijective apaSBoxCuiCao := by
  have hA : Function.Bijective affineCuiCao :=
    Function.bijective_iff_has_inverse.mpr
      ⟨affineCuiCaoInv, affineCuiCaoInv_affineCuiCao, affineCuiCao_affineCuiCaoInv⟩
  exact hA.comp (powerMap_bijective.comp hA)

/-- The byte-level Cui–Cao APA S-box is a bijection on `BitVec 8`. -/
theorem apaSBoxCuiCaoByte_bijective : Function.Bijective apaSBoxCuiCaoByte := by
  have h : apaSBoxCuiCaoByte = byteEquivCuiCao.symm ∘ apaSBoxCuiCao ∘ byteEquivCuiCao := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, ← byteEquivCuiCao_apaSBox,
      Equiv.symm_apply_apply]
  rw [h]
  exact byteEquivCuiCao.symm.bijective.comp
    (apaSBoxCuiCao_bijective.comp byteEquivCuiCao.bijective)

/-- The AES-modulus APA S-box is a bijection on `GF256AES`. -/
theorem apaSBoxAES_bijective : Function.Bijective apaSBoxAES := by
  have hA : Function.Bijective affineAES :=
    Function.bijective_iff_has_inverse.mpr
      ⟨affineAESInv, affineAESInv_affineAES, affineAES_affineAESInv⟩
  exact hA.comp (powerMap_bijective.comp hA)

/-- The byte-level AES-modulus APA S-box is a bijection on `BitVec 8`. -/
theorem apaSBoxAESByte_bijective : Function.Bijective apaSBoxAESByte := by
  have h : apaSBoxAESByte = byteEquivAES.symm ∘ apaSBoxAES ∘ byteEquivAES := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, ← byteEquivAES_apaSBox, Equiv.symm_apply_apply]
  rw [h]
  exact byteEquivAES.symm.bijective.comp (apaSBoxAES_bijective.comp byteEquivAES.bijective)

/-- The 256 algebraic-expression coefficients of Cui & Cao's APA S-box verbatim from `paper.md`,
Section 3.3, lines 129–148 (row `k / 16`, column `k % 16`). -/
def cuiCaoAPACoeffByte (k : Fin 256) : BitVec 8 :=
  match k.val / 16 with
  | 0 => match k.val % 16 with
    | 0 => 0x8C#8 | 1 => 0x3B#8 | 2 => 0xAA#8 | 3 => 0x1A#8
    | 4 => 0xF7#8 | 5 => 0xF9#8 | 6 => 0x12#8 | 7 => 0x92#8
    | 8 => 0x8A#8 | 9 => 0xA9#8 | 10 => 0x49#8 | 11 => 0x0E#8
    | 12 => 0xDD#8 | 13 => 0x25#8 | 14 => 0xF9#8 | _ => 0xFB#8
  | 1 => match k.val % 16 with
    | 0 => 0xFA#8 | 1 => 0x2B#8 | 2 => 0x85#8 | 3 => 0x27#8
    | 4 => 0x75#8 | 5 => 0xE5#8 | 6 => 0x64#8 | 7 => 0xF7#8
    | 8 => 0x36#8 | 9 => 0xBB#8 | 10 => 0x33#8 | 11 => 0xD2#8
    | 12 => 0x9C#8 | 13 => 0x7D#8 | 14 => 0xC9#8 | _ => 0xB0#8
  | 2 => match k.val % 16 with
    | 0 => 0x32#8 | 1 => 0x01#8 | 2 => 0xE0#8 | 3 => 0x2E#8
    | 4 => 0x69#8 | 5 => 0x01#8 | 6 => 0xAA#8 | 7 => 0x3C#8
    | 8 => 0xDB#8 | 9 => 0x19#8 | 10 => 0x92#8 | 11 => 0x33#8
    | 12 => 0x00#8 | 13 => 0x6C#8 | 14 => 0x32#8 | _ => 0x8D#8
  | 3 => match k.val % 16 with
    | 0 => 0x5B#8 | 1 => 0xA6#8 | 2 => 0xB7#8 | 3 => 0xD0#8
    | 4 => 0x76#8 | 5 => 0x65#8 | 6 => 0xC4#8 | 7 => 0xEA#8
    | 8 => 0xB5#8 | 9 => 0x81#8 | 10 => 0x74#8 | 11 => 0xEC#8
    | 12 => 0x08#8 | 13 => 0xA6#8 | 14 => 0x9F#8 | _ => 0x62#8
  | 4 => match k.val % 16 with
    | 0 => 0x03#8 | 1 => 0x0F#8 | 2 => 0xDB#8 | 3 => 0x98#8
    | 4 => 0x64#8 | 5 => 0x75#8 | 6 => 0xDC#8 | 7 => 0x40#8
    | 8 => 0x08#8 | 9 => 0xDD#8 | 10 => 0xFD#8 | 11 => 0xEA#8
    | 12 => 0x0E#8 | 13 => 0xB4#8 | 14 => 0xF3#8 | _ => 0xE2#8
  | 5 => match k.val % 16 with
    | 0 => 0xA5#8 | 1 => 0x48#8 | 2 => 0x23#8 | 3 => 0x75#8
    | 4 => 0x5B#8 | 5 => 0x7D#8 | 6 => 0x17#8 | 7 => 0x4C#8
    | 8 => 0x4C#8 | 9 => 0xAE#8 | 10 => 0x72#8 | 11 => 0x63#8
    | 12 => 0xDA#8 | 13 => 0x49#8 | 14 => 0xE8#8 | _ => 0x9E#8
  | 6 => match k.val % 16 with
    | 0 => 0xB0#8 | 1 => 0x5E#8 | 2 => 0xA9#8 | 3 => 0x7F#8
    | 4 => 0xE3#8 | 5 => 0x2B#8 | 6 => 0x14#8 | 7 => 0x57#8
    | 8 => 0x51#8 | 9 => 0x05#8 | 10 => 0x00#8 | 11 => 0xB3#8
    | 12 => 0x51#8 | 13 => 0xA2#8 | 14 => 0x99#8 | _ => 0x31#8
  | 7 => match k.val % 16 with
    | 0 => 0x3C#8 | 1 => 0x36#8 | 2 => 0x44#8 | 3 => 0xF1#8
    | 4 => 0x8A#8 | 5 => 0x05#8 | 6 => 0x62#8 | 7 => 0x50#8
    | 8 => 0x68#8 | 9 => 0x83#8 | 10 => 0x41#8 | 11 => 0x65#8
    | 12 => 0xC9#8 | 13 => 0x3D#8 | 14 => 0xF0#8 | _ => 0x4D#8
  | 8 => match k.val % 16 with
    | 0 => 0xA0#8 | 1 => 0xE1#8 | 2 => 0xBE#8 | 3 => 0x8E#8
    | 4 => 0x73#8 | 5 => 0xD5#8 | 6 => 0xA7#8 | 7 => 0xC2#8
    | 8 => 0xBF#8 | 9 => 0x3E#8 | 10 => 0x91#8 | 11 => 0xD4#8
    | 12 => 0x79#8 | 13 => 0xD6#8 | 14 => 0xCA#8 | _ => 0xD8#8
  | 9 => match k.val % 16 with
    | 0 => 0x90#8 | 1 => 0xD0#8 | 2 => 0xA0#8 | 3 => 0x93#8
    | 4 => 0xD5#8 | 5 => 0x03#8 | 6 => 0xE5#8 | 7 => 0x7F#8
    | 8 => 0x3F#8 | 9 => 0x9F#8 | 10 => 0x27#8 | 11 => 0x1D#8
    | 12 => 0x32#8 | 13 => 0x90#8 | 14 => 0xCD#8 | _ => 0xF3#8
  | 10 => match k.val % 16 with
    | 0 => 0xB7#8 | 1 => 0x2F#8 | 2 => 0x1E#8 | 3 => 0x0A#8
    | 4 => 0x5A#8 | 5 => 0x5C#8 | 6 => 0x20#8 | 7 => 0xCF#8
    | 8 => 0x13#8 | 9 => 0xAD#8 | 10 => 0xB1#8 | 11 => 0x84#8
    | 12 => 0xA4#8 | 13 => 0x98#8 | 14 => 0xC8#8 | _ => 0xC3#8
  | 11 => match k.val % 16 with
    | 0 => 0x13#8 | 1 => 0x3D#8 | 2 => 0x96#8 | 3 => 0xA6#8
    | 4 => 0x77#8 | 5 => 0x92#8 | 6 => 0x6D#8 | 7 => 0x64#8
    | 8 => 0xD0#8 | 9 => 0xBE#8 | 10 => 0x4A#8 | 11 => 0x3A#8
    | 12 => 0x39#8 | 13 => 0xFD#8 | 14 => 0x78#8 | _ => 0xDF#8
  | 12 => match k.val % 16 with
    | 0 => 0xCE#8 | 1 => 0x49#8 | 2 => 0x88#8 | 3 => 0x75#8
    | 4 => 0x81#8 | 5 => 0x4B#8 | 6 => 0xFE#8 | 7 => 0x0D#8
    | 8 => 0xA3#8 | 9 => 0x08#8 | 10 => 0x69#8 | 11 => 0x1B#8
    | 12 => 0xB2#8 | 13 => 0x2A#8 | 14 => 0x5E#8 | _ => 0x11#8
  | 13 => match k.val % 16 with
    | 0 => 0x3D#8 | 1 => 0x92#8 | 2 => 0xCB#8 | 3 => 0x68#8
    | 4 => 0x0C#8 | 5 => 0x6E#8 | 6 => 0x1E#8 | 7 => 0xB3#8
    | 8 => 0xE5#8 | 9 => 0xC2#8 | 10 => 0x05#8 | 11 => 0x1E#8
    | 12 => 0x2F#8 | 13 => 0x7F#8 | 14 => 0xB1#8 | _ => 0x05#8
  | 14 => match k.val % 16 with
    | 0 => 0x14#8 | 1 => 0x77#8 | 2 => 0xE7#8 | 3 => 0x78#8
    | 4 => 0xF5#8 | 5 => 0xE2#8 | 6 => 0x3A#8 | 7 => 0x94#8
    | 8 => 0xA6#8 | 9 => 0x66#8 | 10 => 0xB1#8 | 11 => 0x5C#8
    | 12 => 0xDD#8 | 13 => 0x6F#8 | 14 => 0x6B#8 | _ => 0xD7#8
  | _ => match k.val % 16 with
    | 0 => 0xB0#8 | 1 => 0xE0#8 | 2 => 0x91#8 | 3 => 0xEF#8
    | 4 => 0x3B#8 | 5 => 0xE9#8 | 6 => 0x80#8 | 7 => 0x57#8
    | 8 => 0xAA#8 | 9 => 0x59#8 | 10 => 0x91#8 | 11 => 0x97#8
    | 12 => 0x21#8 | 13 => 0x5C#8 | 14 => 0x2F#8 | _ => 0x00#8

/-- The algebraic interpolation polynomial of Cui & Cao's APA S-box over `GF256CuiCao`
(`paper.md`, Section 3.3, lines 129–148). -/
noncomputable def cuiCaoAPAPoly : Polynomial GF256CuiCao :=
  ∑ k : Fin 256, C (byteEquivCuiCao (cuiCaoAPACoeffByte k)) * X ^ k.val

private theorem fin256_split_all (P : Fin 256 → Prop)
    (h0 : ∀ i : Fin 64, P ⟨i.val, by omega⟩)
    (h1 : ∀ i : Fin 64, P ⟨i.val + 64, by omega⟩)
    (h2 : ∀ i : Fin 64, P ⟨i.val + 128, by omega⟩)
    (h3 : ∀ i : Fin 64, P ⟨i.val + 192, by omega⟩) : ∀ k : Fin 256, P k := by
  intro k
  by_cases hA : k.val < 64
  · exact h0 ⟨k.val, hA⟩
  · by_cases hB : k.val < 128
    · convert h1 ⟨k.val - 64, by omega⟩ using 1; ext; dsimp only; omega
    · by_cases hC : k.val < 192
      · convert h2 ⟨k.val - 128, by omega⟩ using 1; ext; dsimp only; omega
      · convert h3 ⟨k.val - 192, by omega⟩ using 1; ext; dsimp only; omega

private theorem cuiCaoAPACoeffByte_eq_zero_iff (k : Fin 256) :
    cuiCaoAPACoeffByte k = 0#8 ↔ k.val = 0x2C ∨ k.val = 0x6A ∨ k.val = 0xFF :=
  fin256_split_all
    (fun k ↦ cuiCaoAPACoeffByte k = 0#8 ↔ k.val = 0x2C ∨ k.val = 0x6A ∨ k.val = 0xFF)
    (by decide) (by decide) (by decide) (by decide) k

/-- The algebraic expression of Cui & Cao's APA S-box has **exactly 253 nonzero coefficients**
(`paper.md`, Section 3.3, lines 55 & 150). -/
theorem cuiCaoAPAPoly_support_card : cuiCaoAPAPoly.support.card = 253 := by
  have hcoeff : ∀ n : ℕ, cuiCaoAPAPoly.coeff n =
      if h : n < 256 then byteEquivCuiCao (cuiCaoAPACoeffByte ⟨n, h⟩) else 0 := by
    intro n
    unfold cuiCaoAPAPoly
    have hsum : (∑ k : Fin 256, C (byteEquivCuiCao (cuiCaoAPACoeffByte k)) * X ^ k.val).coeff n =
        ∑ k : Fin 256, (C (byteEquivCuiCao (cuiCaoAPACoeffByte k)) * X ^ k.val).coeff n := by
      have hms := map_sum (Polynomial.lcoeff GF256CuiCao n)
        (fun k : Fin 256 ↦ C (byteEquivCuiCao (cuiCaoAPACoeffByte k)) * X ^ k.val) Finset.univ
      simp only [Polynomial.lcoeff_apply] at hms
      exact hms
    rw [hsum]
    by_cases hn : n < 256
    · simp only [hn, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin 256)]
      · simp
      · intro k _ hkn
        have hne : n ≠ k.val := fun h ↦ hkn (Fin.ext h.symm)
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [hn, ↓reduceDIte]
      apply Finset.sum_eq_zero
      intro k _
      have hne : n ≠ k.val := by omega
      simp [hne]
  have hsupp : cuiCaoAPAPoly.support = (Finset.range 256) \ {0x2C, 0x6A, 0xFF} := by
    ext n
    simp only [Polynomial.mem_support_iff, hcoeff, Finset.mem_sdiff, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases hn : n < 256
    · simp only [hn, ↓reduceDIte, true_and]
      constructor
      · intro hnz
        have hb : cuiCaoAPACoeffByte ⟨n, hn⟩ ≠ 0#8 := fun h0 ↦
          hnz (by rw [h0, byteEquivCuiCao_zero])
        exact (cuiCaoAPACoeffByte_eq_zero_iff ⟨n, hn⟩).not.mp hb
      · intro hnot h0
        have hb : cuiCaoAPACoeffByte ⟨n, hn⟩ = 0#8 :=
          byteEquivCuiCao.injective (h0.trans byteEquivCuiCao_zero.symm)
        exact hnot ((cuiCaoAPACoeffByte_eq_zero_iff ⟨n, hn⟩).mp hb)
    · simp [hn]
  rw [hsupp]
  have hsub : ({0x2C, 0x6A, 0xFF} : Finset ℕ) ⊆ Finset.range 256 := by decide
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_range]
  decide

private def frobIdx (j : Fin 8) (k : Fin 256) : Fin 256 :=
  if k.val = 0 then ⟨0, by decide⟩
  else ⟨((k.val * 2 ^ j.val - 1) % 255) + 1, by omega⟩

private def invFrobIdx (j : Fin 8) (m : Fin 256) : Fin 256 :=
  if m.val = 0 then ⟨0, by decide⟩
  else ⟨((m.val * 2 ^ (8 - j.val) - 1) % 255) + 1, by omega⟩

private def frobEquiv (j : Fin 8) : Fin 256 ≃ Fin 256 where
  toFun := frobIdx j
  invFun := invFrobIdx j
  left_inv k := by
    refine fin256_split_all (fun k ↦ invFrobIdx j (frobIdx j k) = k) ?_ ?_ ?_ ?_ k
    · revert j; decide
    · revert j; decide
    · revert j; decide
    · revert j; decide
  right_inv m := by
    refine fin256_split_all (fun m ↦ frobIdx j (invFrobIdx j m) = m) ?_ ?_ ?_ ?_ m
    · revert j; decide
    · revert j; decide
    · revert j; decide
    · revert j; decide

private theorem pow_frobIdx_eq (x : GF256CuiCao) (j : Fin 8) (k : Fin 256) :
    x ^ (frobIdx j k).val = x ^ (k.val * 2 ^ j.val) := by
  by_cases hx : x = 0
  · subst hx
    by_cases hk : k.val = 0
    · simp [frobIdx, hk]
    · have h1 : (frobIdx j k).val ≠ 0 := by simp [frobIdx, hk]
      have h2 : k.val * 2 ^ j.val ≠ 0 := by positivity
      rw [zero_pow h1, zero_pow h2]
  · by_cases hk : k.val = 0
    · simp [frobIdx, hk]
    · have hmod : (frobIdx j k).val % 255 = (k.val * 2 ^ j.val) % 255 := by
        refine fin256_split_all
          (fun k ↦ k.val ≠ 0 → (frobIdx j k).val % 255 = (k.val * 2 ^ j.val) % 255)
          ?_ ?_ ?_ ?_ k hk
        · revert j; decide
        · revert j; decide
        · revert j; decide
        · revert j; decide
      have heq : ∀ a b : ℕ, a % 255 = b % 255 → x ^ a = x ^ b := fun a b hab ↦ by
        rw [← Nat.div_add_mod a 255, ← Nat.div_add_mod b 255, pow_add, pow_add,
          pow_mul, pow_mul, pow_255_eq_one_of_ne_zero card_GF256CuiCao hx,
          one_pow, one_pow, one_mul, one_mul, hab]
      exact heq _ _ hmod

/-- Closed-form `m`-th coefficient of `R(X) = A⁻¹(Q(X)) mod (X²⁵⁶ - X)` over `GF256CuiCao`. -/
private def rCoeffByte (m : Fin 256) : BitVec 8 :=
  let base := if m.val = 0 then 0x05#8 else 0#8
  Finset.fold (· ^^^ ·) base
    (fun j : Fin 8 ↦
      gfMul 0x1d#8 (cuiCaoAInvLinCoeffs j)
        (gfPow 0x1d#8 (cuiCaoAPACoeffByte (invFrobIdx j m)) (2 ^ j.val)))
    Finset.univ

/-- Closed-form `m`-th coefficient of `R(X) · A(X) mod (X²⁵⁶ - X)` over `GF256CuiCao`. -/
private def pCoeffByte (m : Fin 256) : BitVec 8 :=
  let base := gfMul 0x1d#8 0x63#8 (rCoeffByte m)
  if m.val = 0 then base
  else
    Finset.fold (· ^^^ ·) base
      (fun i : Fin 8 ↦
        let e := 2 ^ i.val
        let r : BitVec 8 :=
          if m.val = e then rCoeffByte ⟨0, by decide⟩ ^^^ rCoeffByte ⟨255, by decide⟩
          else rCoeffByte ⟨((m.val + 255 - e - 1) % 255) + 1, by omega⟩
        gfMul 0x1d#8 (cuiCaoALinCoeffs i) r)
      Finset.univ

private theorem fold_xor_byteEquiv_init (init : BitVec 8) (g : Fin 8 → BitVec 8) :
    byteEquivCuiCao (Finset.fold (· ^^^ ·) init g Finset.univ) =
      byteEquivCuiCao init + ∑ j : Fin 8, byteEquivCuiCao (g j) := by
  classical
  have h : ∀ s : Finset (Fin 8),
      byteEquivCuiCao (Finset.fold (· ^^^ ·) init g s) =
        byteEquivCuiCao init + ∑ j ∈ s, byteEquivCuiCao (g j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.fold_insert ha, Finset.sum_insert ha, byteEquivCuiCao_xor, ih]
      ring
  exact h Finset.univ

private theorem eval_rCoeffByte (x : GF256CuiCao) :
    (∑ m : Fin 256, byteEquivCuiCao (rCoeffByte m) * x ^ m.val) =
      affineCuiCaoInv (cuiCaoAPAPoly.eval x) := by
  rw [affineCuiCaoInv_eq_linearized]
  have hterm : ∀ m : Fin 256,
      byteEquivCuiCao (rCoeffByte m) =
        (if m.val = 0 then byteEquivCuiCao 0x05#8 else 0) +
          ∑ j : Fin 8, byteEquivCuiCao (cuiCaoAInvLinCoeffs j) *
            (byteEquivCuiCao (cuiCaoAPACoeffByte (invFrobIdx j m))) ^ (2 ^ j.val) := by
    intro m
    unfold rCoeffByte
    rw [fold_xor_byteEquiv_init]
    congr 1
    · split_ifs <;> simp
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [byteEquivCuiCao_mul, byteEquivCuiCao_pow]
  simp_rw [hterm, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin 256)]
    · simp
    · intro m _ hm
      have hnz : m.val ≠ 0 := fun h ↦ hm (Fin.ext h)
      simp [hnz]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    have hreidx :
        (∑ m : Fin 256,
          (byteEquivCuiCao (cuiCaoAPACoeffByte (invFrobIdx j m))) ^ (2 ^ j.val) * x ^ m.val) =
        ∑ k : Fin 256,
          (byteEquivCuiCao (cuiCaoAPACoeffByte k)) ^ (2 ^ j.val) * x ^ (frobIdx j k).val := by
      refine Fintype.sum_equiv (frobEquiv j).symm _ _ fun m ↦ ?_
      change _ = (byteEquivCuiCao (cuiCaoAPACoeffByte (invFrobIdx j m))) ^ (2 ^ j.val) *
        x ^ (frobIdx j (invFrobIdx j m)).val
      have hri : frobIdx j (invFrobIdx j m) = m := (frobEquiv j).right_inv m
      rw [hri]
    rw [hreidx]
    have heval : cuiCaoAPAPoly.eval x =
        ∑ k : Fin 256, byteEquivCuiCao (cuiCaoAPACoeffByte k) * x ^ k.val := by
      unfold cuiCaoAPAPoly
      have hms := map_sum (Polynomial.evalRingHom x)
        (fun k : Fin 256 ↦ C (byteEquivCuiCao (cuiCaoAPACoeffByte k)) * X ^ k.val) Finset.univ
      simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X] at hms
      exact hms
    rw [heval, sum_pow_char_pow (R := GF256CuiCao) 2 j.val]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← pow_mul, pow_frobIdx_eq]

private theorem eval_pCoeffByte (x : GF256CuiCao) :
    (∑ m : Fin 256, byteEquivCuiCao (pCoeffByte m) * x ^ m.val) =
      (∑ r : Fin 256, byteEquivCuiCao (rCoeffByte r) * x ^ r.val) * affineCuiCao x := by
  rw [affineCuiCao_eq_linearized, mul_add, Finset.mul_sum]
  have hterm : ∀ m : Fin 256,
      byteEquivCuiCao (pCoeffByte m) * x ^ m.val =
        byteEquivCuiCao (rCoeffByte m) * x ^ m.val * byteEquivCuiCao 0x63#8 +
          ∑ i : Fin 8,
            if m.val = 0 then 0
            else
              let e := 2 ^ i.val
              let rVal : GF256CuiCao :=
                if m.val = e then
                  byteEquivCuiCao (rCoeffByte ⟨0, by decide⟩) +
                    byteEquivCuiCao (rCoeffByte ⟨255, by decide⟩)
                else byteEquivCuiCao
                  (rCoeffByte ⟨((m.val + 255 - e - 1) % 255) + 1, by omega⟩)
              byteEquivCuiCao (cuiCaoALinCoeffs i) * rVal * x ^ m.val := by
    intro m
    unfold pCoeffByte
    by_cases hm0 : m.val = 0
    · simp only [hm0, ↓reduceIte, byteEquivCuiCao_mul, Finset.sum_const_zero, add_zero]
      ring
    · simp only [hm0, ↓reduceIte, fold_xor_byteEquiv_init, byteEquivCuiCao_mul, add_mul,
        Finset.sum_mul]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hme
        · rw [byteEquivCuiCao_xor]
        · rfl
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set e := 2 ^ i.val
    have he_lt : e < 256 := by fin_cases i <;> decide
    have he_pos : 0 < e := by positivity
    have hRHS : (∑ r : Fin 256, byteEquivCuiCao (rCoeffByte r) * x ^ r.val) *
          (byteEquivCuiCao (cuiCaoALinCoeffs i) * x ^ e) =
        byteEquivCuiCao (cuiCaoALinCoeffs i) *
          ∑ r : Fin 256, byteEquivCuiCao (rCoeffByte r) * x ^ (r.val + e) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pow_add]; ring
    rw [hRHS]
    have hLHS_factor :
        (∑ m : Fin 256,
          if m.val = 0 then (0 : GF256CuiCao)
          else
            let rVal : GF256CuiCao :=
              if m.val = e then
                byteEquivCuiCao (rCoeffByte ⟨0, by decide⟩) +
                  byteEquivCuiCao (rCoeffByte ⟨255, by decide⟩)
              else byteEquivCuiCao
                (rCoeffByte ⟨((m.val + 255 - e - 1) % 255) + 1, by omega⟩)
            byteEquivCuiCao (cuiCaoALinCoeffs i) * rVal * x ^ m.val) =
        byteEquivCuiCao (cuiCaoALinCoeffs i) *
          ∑ m : Fin 256,
            if m.val = 0 then (0 : GF256CuiCao)
            else
              (if m.val = e then
                byteEquivCuiCao (rCoeffByte ⟨0, by decide⟩) +
                  byteEquivCuiCao (rCoeffByte ⟨255, by decide⟩)
              else byteEquivCuiCao
                (rCoeffByte ⟨((m.val + 255 - e - 1) % 255) + 1, by omega⟩)) * x ^ m.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> ring
    rw [hLHS_factor]
    refine congrArg (byteEquivCuiCao (cuiCaoALinCoeffs i) * ·) ?_
    let s0 : Fin 256 := ⟨0, by decide⟩
    let s255 : Fin 256 := ⟨255, by decide⟩
    let se : Fin 256 := ⟨e, he_lt⟩
    have hpow_red : ∀ a : ℕ, 0 < a → x ^ a = x ^ (((a - 1) % 255) + 1) := by
      intro a ha
      by_cases hx : x = 0
      · subst hx
        rw [zero_pow (by omega), zero_pow (by omega)]
      · have hmod : a % 255 = (((a - 1) % 255) + 1) % 255 := by omega
        have hpow_mod : ∀ u : ℕ, x ^ u = x ^ (u % 255) := fun u ↦ by
          conv_lhs => rw [← Nat.div_add_mod u 255]
          rw [pow_add, pow_mul, pow_255_eq_one_of_ne_zero card_GF256CuiCao hx, one_pow, one_mul]
        rw [hpow_mod a, hpow_mod (((a - 1) % 255) + 1), hmod]
    have hs255_pow : x ^ (255 + e) = x ^ e := by
      rw [hpow_red (255 + e) (by omega)]
      have : (255 + e - 1) % 255 + 1 = e := by omega
      rw [this]
    have hLHS_split :
        (∑ m : Fin 256,
          if m.val = 0 then (0 : GF256CuiCao)
          else
            (if m.val = e then
              byteEquivCuiCao (rCoeffByte s0) + byteEquivCuiCao (rCoeffByte s255)
            else byteEquivCuiCao
              (rCoeffByte ⟨((m.val + 255 - e - 1) % 255) + 1, by omega⟩)) * x ^ m.val) =
        (byteEquivCuiCao (rCoeffByte s0) + byteEquivCuiCao (rCoeffByte s255)) * x ^ e +
          ∑ m ∈ (Finset.univ : Finset (Fin 256)) \ {s0, se},
            byteEquivCuiCao (rCoeffByte ⟨((m.val + 255 - e - 1) % 255) + 1, by omega⟩) *
              x ^ m.val := by
      have hmem : ({s0, se} : Finset (Fin 256)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_sdiff hmem]
      have hne0e : s0 ≠ se := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp only [s0, se] at hv; omega
      rw [Finset.sum_pair hne0e]
      simp only [s0, se, ↓reduceIte, zero_add, he_pos.ne']
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hm
      have hm0 : m.val ≠ 0 := fun h ↦ hm.1 (Fin.ext h)
      have hme : m.val ≠ e := fun h ↦ hm.2 (Fin.ext h)
      simp [hm0, hme]
    have hRHS_split :
        (∑ r : Fin 256, byteEquivCuiCao (rCoeffByte r) * x ^ (r.val + e)) =
        (byteEquivCuiCao (rCoeffByte s0) + byteEquivCuiCao (rCoeffByte s255)) * x ^ e +
          ∑ r ∈ (Finset.univ : Finset (Fin 256)) \ {s0, s255},
            byteEquivCuiCao (rCoeffByte r) * x ^ (r.val + e) := by
      have hmem : ({s0, s255} : Finset (Fin 256)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_sdiff hmem]
      have hne0255 : s0 ≠ s255 := by decide
      rw [Finset.sum_pair hne0255]
      simp only [s0, s255, zero_add, hs255_pow]
      ring
    refine hLHS_split.trans (Eq.trans ?_ hRHS_split.symm)
    refine congrArg
      ((byteEquivCuiCao (rCoeffByte s0) + byteEquivCuiCao (rCoeffByte s255)) * x ^ e + ·) ?_
    refine Finset.sum_bij
      (fun m _ ↦ (⟨((m.val + 255 - e - 1) % 255) + 1, by omega⟩ : Fin 256)) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hm ⊢
      have hm0 : m.val ≠ 0 := fun h ↦ hm.1 (Fin.ext h)
      have hme : m.val ≠ e := fun h ↦ hm.2 (Fin.ext h)
      constructor <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp only [s0, s255] at hv <;>
        omega
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hm₁ hm₂
      have hv := congrArg Fin.val heq
      dsimp only at hv
      have h1_0 : m₁.val ≠ 0 := fun h ↦ hm₁.1 (Fin.ext h)
      have h2_0 : m₂.val ≠ 0 := fun h ↦ hm₂.1 (Fin.ext h)
      ext; omega
    · intro r hr
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hr
      have hr0 : r.val ≠ 0 := fun h ↦ hr.1 (Fin.ext h)
      have hr255 : r.val ≠ 255 := fun h ↦ hr.2 (Fin.ext h)
      refine ⟨⟨((r.val + e - 1) % 255) + 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or]
        constructor <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp only [s0, se] at hv <;>
          omega
      · ext; dsimp only; omega
    · intro m hm
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hm
      have hm0 : m.val ≠ 0 := fun h ↦ hm.1 (Fin.ext h)
      have hme : m.val ≠ e := fun h ↦ hm.2 (Fin.ext h)
      congr 1
      conv_rhs => rw [hpow_red _ (by omega)]
      congr 1
      dsimp only
      have hm_lt : m.val < 256 := m.isLt
      by_cases hgt : e < m.val
      · have h1 : (m.val + 255 - e - 1) % 255 = m.val - e - 1 := by omega
        rw [h1]; omega
      · have h1 : (m.val + 255 - e - 1) % 255 = m.val + 255 - e - 1 := by omega
        have h2 : (m.val + 255 - e - 1) + 1 + e - 1 = (m.val - 1) + 255 := by omega
        rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega

private theorem pCoeffByte_chunk0 :
    ∀ i : Fin 32, pCoeffByte ⟨i.val, by omega⟩ = gfPow 0x1d#8 0x05#8 (255 - i.val) := by
  decide

private theorem pCoeffByte_chunk1 :
    ∀ i : Fin 32, pCoeffByte ⟨i.val + 32, by omega⟩ =
      gfPow 0x1d#8 0x05#8 (255 - (i.val + 32)) := by
  decide

private theorem pCoeffByte_chunk2 :
    ∀ i : Fin 32, pCoeffByte ⟨i.val + 64, by omega⟩ =
      gfPow 0x1d#8 0x05#8 (255 - (i.val + 64)) := by
  decide

private theorem pCoeffByte_chunk3 :
    ∀ i : Fin 32, pCoeffByte ⟨i.val + 96, by omega⟩ =
      gfPow 0x1d#8 0x05#8 (255 - (i.val + 96)) := by
  decide

private theorem pCoeffByte_chunk4 :
    ∀ i : Fin 32, pCoeffByte ⟨i.val + 128, by omega⟩ =
      gfPow 0x1d#8 0x05#8 (255 - (i.val + 128)) := by
  decide

private theorem pCoeffByte_chunk5 :
    ∀ i : Fin 32, pCoeffByte ⟨i.val + 160, by omega⟩ =
      gfPow 0x1d#8 0x05#8 (255 - (i.val + 160)) := by
  decide

private theorem pCoeffByte_chunk6 :
    ∀ i : Fin 32, pCoeffByte ⟨i.val + 192, by omega⟩ =
      gfPow 0x1d#8 0x05#8 (255 - (i.val + 192)) := by
  decide

private theorem pCoeffByte_chunk7 :
    ∀ i : Fin 32, pCoeffByte ⟨i.val + 224, by omega⟩ =
      gfPow 0x1d#8 0x05#8 (255 - (i.val + 224)) := by
  decide

private theorem pCoeffByte_of_chunk (off : ℕ) (hoff : off + 32 ≤ 256)
    (hchunk : ∀ i : Fin 32, pCoeffByte ⟨i.val + off, by omega⟩ =
      gfPow 0x1d#8 0x05#8 (255 - (i.val + off)))
    (m : Fin 256) (hlo : off ≤ m.val) (hhi : m.val < off + 32) :
    pCoeffByte m = gfPow 0x1d#8 0x05#8 (255 - m.val) := by
  have h := hchunk ⟨m.val - off, by omega⟩
  have hm : (⟨(⟨m.val - off, by omega⟩ : Fin 32).val + off, by omega⟩ : Fin 256) = m :=
    Fin.ext (by dsimp only; omega)
  have he : 255 - ((⟨m.val - off, by omega⟩ : Fin 32).val + off) = 255 - m.val := by
    dsimp only; omega
  rwa [hm, he] at h

private theorem pCoeffByte_eq_pow_five (m : Fin 256) :
    pCoeffByte m = gfPow 0x1d#8 0x05#8 (255 - m.val) := by
  by_cases h0 : m.val < 32
  · exact pCoeffByte_chunk0 ⟨m.val, h0⟩
  · by_cases h1 : m.val < 64
    · exact pCoeffByte_of_chunk 32 (by decide) pCoeffByte_chunk1 m (by omega) h1
    · by_cases h2 : m.val < 96
      · exact pCoeffByte_of_chunk 64 (by decide) pCoeffByte_chunk2 m (by omega) h2
      · by_cases h3 : m.val < 128
        · exact pCoeffByte_of_chunk 96 (by decide) pCoeffByte_chunk3 m (by omega) h3
        · by_cases h4 : m.val < 160
          · exact pCoeffByte_of_chunk 128 (by decide) pCoeffByte_chunk4 m (by omega) h4
          · by_cases h5 : m.val < 192
            · exact pCoeffByte_of_chunk 160 (by decide) pCoeffByte_chunk5 m (by omega) h5
            · by_cases h6 : m.val < 224
              · exact pCoeffByte_of_chunk 192 (by decide) pCoeffByte_chunk6 m (by omega) h6
              · exact pCoeffByte_of_chunk 224 (by decide) pCoeffByte_chunk7 m (by omega) m.isLt

private theorem cuiCaoAPAPoly_eval_five :
    cuiCaoAPAPoly.eval (byteEquivCuiCao 0x05#8) = byteEquivCuiCao 0x63#8 := by
  have heval : cuiCaoAPAPoly.eval (byteEquivCuiCao 0x05#8) =
      ∑ k : Fin 256,
        byteEquivCuiCao (gfMul 0x1d#8 (cuiCaoAPACoeffByte k) (gfPow 0x1d#8 0x05#8 k.val)) := by
    unfold cuiCaoAPAPoly
    have hms := map_sum (Polynomial.evalRingHom (byteEquivCuiCao 0x05#8))
      (fun k : Fin 256 ↦ C (byteEquivCuiCao (cuiCaoAPACoeffByte k)) * X ^ k.val) Finset.univ
    simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X] at hms
    rw [hms]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [byteEquivCuiCao_mul, byteEquivCuiCao_pow]
  rw [heval]
  have hfold : ∀ s : Finset (Fin 256),
      (∑ k ∈ s, byteEquivCuiCao
        (gfMul 0x1d#8 (cuiCaoAPACoeffByte k) (gfPow 0x1d#8 0x05#8 k.val))) =
      byteEquivCuiCao (Finset.fold (· ^^^ ·) 0#8
        (fun k : Fin 256 ↦ gfMul 0x1d#8 (cuiCaoAPACoeffByte k) (gfPow 0x1d#8 0x05#8 k.val))
        s) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.fold_insert ha, byteEquivCuiCao_xor, ih]
  rw [hfold Finset.univ]
  refine congrArg byteEquivCuiCao ?_
  let term (k : Fin 256) : BitVec 8 :=
    gfMul 0x1d#8 (cuiCaoAPACoeffByte k) (gfPow 0x1d#8 0x05#8 k.val)
  let emb (c : Fin 4) : Fin 64 ↪ Fin 256 :=
    ⟨fun i ↦ ⟨i.val + c.val * 64, by omega⟩,
      fun a b h ↦ by ext; have := congrArg Fin.val h; dsimp only at this; omega⟩
  have hemb : ∀ (c : Fin 4) (i : Fin 64), (emb c i).val = i.val + c.val * 64 :=
    fun _ _ ↦ rfl
  let chunk (c : Fin 4) : BitVec 8 :=
    Finset.fold (fun a b : BitVec 8 ↦ a ^^^ b) 0#8
      (fun i : Fin 64 ↦ term (emb c i)) Finset.univ
  have hsplit : Finset.fold (fun a b : BitVec 8 ↦ a ^^^ b) 0#8 term Finset.univ =
      chunk 0 ^^^ chunk 1 ^^^ chunk 2 ^^^ chunk 3 := by
    apply byteEquivCuiCao.injective
    have hc : ∀ c : Fin 4,
        byteEquivCuiCao (chunk c) = ∑ i : Fin 64, byteEquivCuiCao (term (emb c i)) := by
      classical
      intro c
      have h : ∀ s : Finset (Fin 64),
          byteEquivCuiCao (Finset.fold (fun a b : BitVec 8 ↦ a ^^^ b) 0#8
            (fun i : Fin 64 ↦ term (emb c i)) s) =
            ∑ i ∈ s, byteEquivCuiCao (term (emb c i)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.fold_insert ha, Finset.sum_insert ha, byteEquivCuiCao_xor, ih]
      exact h Finset.univ
    rw [← hfold Finset.univ, byteEquivCuiCao_xor, byteEquivCuiCao_xor, byteEquivCuiCao_xor,
      hc 0, hc 1, hc 2, hc 3]
    have h4 : (Finset.univ : Finset (Fin 256)) =
        (Finset.univ.map (emb 0)) ∪ (Finset.univ.map (emb 1)) ∪
        (Finset.univ.map (emb 2)) ∪ (Finset.univ.map (emb 3)) := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
      by_cases h1 : k.val < 64
      · refine Or.inl (Or.inl (Or.inl ⟨⟨k.val, h1⟩, ?_⟩))
        ext; rw [hemb]; dsimp only; omega
      · by_cases h2 : k.val < 128
        · refine Or.inl (Or.inl (Or.inr ⟨⟨k.val - 64, by omega⟩, ?_⟩))
          ext; rw [hemb]; dsimp only; omega
        · by_cases h3 : k.val < 192
          · refine Or.inl (Or.inr ⟨⟨k.val - 128, by omega⟩, ?_⟩)
            ext; rw [hemb]; dsimp only; omega
          · refine Or.inr ⟨⟨k.val - 192, by omega⟩, ?_⟩
            ext; rw [hemb]; dsimp only; omega
    rw [h4, Finset.sum_union, Finset.sum_union, Finset.sum_union]
    · simp only [Finset.sum_map]
      rfl
    · simp only [Finset.disjoint_left, Finset.mem_map, not_exists, not_and]
      rintro k ⟨i, _, rfl⟩ j _ hj
      have hv := congrArg Fin.val hj; rw [hemb, hemb] at hv; omega
    · simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_map, not_exists, not_and]
      rintro k (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) j _ hj <;>
        (have hv := congrArg Fin.val hj; rw [hemb, hemb] at hv; omega)
    · simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_map, not_exists, not_and]
      rintro k ((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) j _ hj <;>
        (have hv := congrArg Fin.val hj; rw [hemb, hemb] at hv; omega)
  rw [hsplit]
  have hc0 : chunk 0 = 0x1C#8 := by decide
  have hc1 : chunk 1 = 0xEA#8 := by decide
  have hc2 : chunk 2 = 0x47#8 := by decide
  have hc3 : chunk 3 = 0xD2#8 := by decide
  rw [hc0, hc1, hc2, hc3]
  decide

/-- The Cui–Cao APA S-box `A ∘ P ∘ A` over `GF256CuiCao` (`0x11d`) agrees on all 256 elements with
the 253-term algebraic expression polynomial from `paper.md`, Section 3.3, lines 129–148. -/
theorem apaSBoxCuiCao_eq_poly (x : GF256CuiCao) : apaSBoxCuiCao x = cuiCaoAPAPoly.eval x := by
  have hzero : affineCuiCao (byteEquivCuiCao 0x05#8) = 0 := by
    have h0 : affineByte 0x05#8 = 0#8 := by decide
    rw [affineCuiCao_byteEquiv, h0, byteEquivCuiCao_zero]
  by_cases hx : x = byteEquivCuiCao 0x05#8
  · subst hx
    rw [cuiCaoAPAPoly_eval_five]
    unfold apaSBoxCuiCao
    rw [hzero, powerMap_zero, ← byteEquivCuiCao_zero, affineCuiCao_byteEquiv]
    have ha0 : affineByte 0#8 = 0x63#8 := by decide
    rw [ha0]
  · have hne_sum : x + byteEquivCuiCao 0x05#8 ≠ 0 := by
      intro h
      apply hx
      have := congrArg (· + byteEquivCuiCao 0x05#8) h
      simpa [add_assoc, CharTwo.add_self_eq_zero] using this
    have hprod : affineCuiCaoInv (cuiCaoAPAPoly.eval x) * affineCuiCao x =
        (x + byteEquivCuiCao 0x05#8) ^ 255 := by
      rw [← eval_rCoeffByte x, ← eval_pCoeffByte x]
      simp_rw [pCoeffByte_eq_pow_five, byteEquivCuiCao_pow]
      set c := byteEquivCuiCao 0x05#8
      apply mul_left_cancel₀ hne_sum
      have hgeom : (x + c) * (∑ k : Fin 256, c ^ (255 - k.val) * x ^ k.val) =
          x ^ 256 + c ^ 256 := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ c ^ (255 - k) * x ^ k), add_mul,
          Finset.mul_sum, Finset.mul_sum]
        have h1 : (∑ k ∈ Finset.range 256, x * (c ^ (255 - k) * x ^ k)) =
            x ^ 256 + ∑ k ∈ Finset.range 255, c ^ (255 - k) * x ^ (k + 1) := by
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, ← pow_succ', add_comm]
          refine congrArg (x ^ 256 + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
          rw [pow_succ']; ring
        have h2 : (∑ k ∈ Finset.range 256, c * (c ^ (255 - k) * x ^ k)) =
            (∑ k ∈ Finset.range 255, c ^ (255 - k) * x ^ (k + 1)) + c ^ 256 := by
          rw [Finset.sum_range_succ', Nat.sub_zero, pow_zero, mul_one, ← pow_succ']
          refine congrArg (· + c ^ 256) (Finset.sum_congr rfl fun k hk ↦ ?_)
          rw [Finset.mem_range] at hk
          have hsub : 255 - (k + 1) + 1 = 255 - k := by omega
          rw [← mul_assoc, ← pow_succ', hsub]
        rw [h1, h2]
        have hcancel : ∀ a b s : GF256CuiCao, (a + s) + (s + b) = a + b := fun a b s ↦ by
          rw [add_assoc, ← add_assoc s s b, CharTwo.add_self_eq_zero, zero_add]
        exact hcancel _ _ _
      rw [hgeom, ← pow_succ']
      exact (add_pow_char_pow x c 2 8).symm
    rw [pow_255_eq_one_of_ne_zero card_GF256CuiCao hne_sum] at hprod
    have hinv : affineCuiCaoInv (cuiCaoAPAPoly.eval x) = (affineCuiCao x)⁻¹ :=
      (inv_eq_of_mul_eq_one_left hprod).symm
    have happ := congrArg affineCuiCao hinv
    rw [affineCuiCao_affineCuiCaoInv] at happ
    unfold apaSBoxCuiCao
    rw [powerMap_eq_inv]
    exact happ.symm

/-- `cuiCaoAPAPoly` is the unique polynomial of degree `< 256` representing `apaSBoxCuiCao`. -/
theorem cuiCaoAPAPoly_unique {q : Polynomial GF256CuiCao} (hq : q.natDegree < 256)
    (heval : ∀ x : GF256CuiCao, q.eval x = apaSBoxCuiCao x) : q = cuiCaoAPAPoly := by
  have hdeg : cuiCaoAPAPoly.natDegree < 256 := by
    unfold cuiCaoAPAPoly
    apply lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _)
    rw [Finset.fold_max_lt]
    refine ⟨by decide, fun k _ ↦ ?_⟩
    exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) k.isLt
  exact poly_eq_of_eval_eq card_GF256CuiCao hq hdeg fun x ↦ by
    rw [heval x, apaSBoxCuiCao_eq_poly x]

/-- The APA S-box lookup table printed in `paper.md`, Section 3.3, lines 102–125. -/
def printedAPATableByte (x : BitVec 8) : BitVec 8 :=
  match x.toNat / 16 with
  | 0 => match x.toNat % 16 with
    | 0 => 0x8C#8 | 1 => 0x90#8 | 2 => 0xD9#8 | 3 => 0xC1#8
    | 4 => 0x46#8 | 5 => 0x63#8 | 6 => 0x53#8 | 7 => 0xF1#8
    | 8 => 0x61#8 | 9 => 0x32#8 | 10 => 0x15#8 | 11 => 0x3E#8
    | 12 => 0x26#8 | 13 => 0x9A#8 | 14 => 0x97#8 | _ => 0x2E#8
  | 1 => match x.toNat % 16 with
    | 0 => 0xD8#8 | 1 => 0x80#8 | 2 => 0x99#8 | 3 => 0x9E#8
    | 4 => 0xC0#8 | 5 => 0x95#8 | 6 => 0x67#8 | 7 => 0xB7#8
    | 8 => 0x6D#8 | 9 => 0xE0#8 | 10 => 0xF3#8 | 11 => 0x28#8
    | 12 => 0x20#8 | 13 => 0x86#8 | 14 => 0xB6#8 | _ => 0xEF#8
  | 2 => match x.toNat % 16 with
    | 0 => 0x4B#8 | 1 => 0x31#8 | 2 => 0xB5#8 | 3 => 0xD2#8
    | 4 => 0x13#8 | 5 => 0x39#8 | 6 => 0x6C#8 | 7 => 0xAF#8
    | 8 => 0x03#8 | 9 => 0x3F#8 | 10 => 0x4D#8 | 11 => 0x34#8
    | 12 => 0xF9#8 | 13 => 0xEC#8 | 14 => 0x8E#8 | _ => 0x17#8
  | 3 => match x.toNat % 16 with
    | 0 => 0xC5#8 | 1 => 0x25#8 | 2 => 0x3C#8 | 3 => 0x89#8
    | 4 => 0xC9#8 | 5 => 0x2B#8 | 6 => 0x3A#8 | 7 => 0xC2#8
    | 8 => 0x6E#8 | 9 => 0xC6#8 | 10 => 0xAA#8 | 11 => 0x91#8
    | 12 => 0x49#8 | 13 => 0x18#8 | 14 => 0x93#8 | _ => 0xDE#8
  | 4 => match x.toNat % 16 with
    | 0 => 0x0D#8 | 1 => 0x6F#8 | 2 => 0x65#8 | 3 => 0xAF#8
    | 4 => 0x92#8 | 5 => 0xA7#8 | 6 => 0xF6#8 | 7 => 0xA6#8
    | 8 => 0x40#8 | 9 => 0xB9#8 | 10 => 0xED#8 | 11 => 0xB0#8
    | 12 => 0xC3#8 | 13 => 0xD7#8 | 14 => 0x7D#8 | _ => 0x7C#8
  | 5 => match x.toNat % 16 with
    | 0 => 0x54#8 | 1 => 0x59#8 | 2 => 0xDF#8 | 3 => 0x2F#8
    | 4 => 0xDA#8 | 5 => 0xA4#8 | 6 => 0x05#8 | 7 => 0x94#8
    | 8 => 0x9B#8 | 9 => 0x72#8 | 10 => 0x01#8 | 11 => 0x74#8
    | 12 => 0xA9#8 | 13 => 0xF7#8 | 14 => 0x81#8 | _ => 0xE9#8
  | 6 => match x.toNat % 16 with
    | 0 => 0x1F#8 | 1 => 0xB3#8 | 2 => 0xEB#8 | 3 => 0xCF#8
    | 4 => 0xE8#8 | 5 => 0x47#8 | 6 => 0x52#8 | 7 => 0x36#8
    | 8 => 0xBC#8 | 9 => 0x16#8 | 10 => 0x29#8 | 11 => 0x76#8
    | 12 => 0x12#8 | 13 => 0xFA#8 | 14 => 0x9C#8 | _ => 0x8A#8
  | 7 => match x.toNat % 16 with
    | 0 => 0x5B#8 | 1 => 0xA8#8 | 2 => 0x43#8 | 3 => 0xD1#8
    | 4 => 0x79#8 | 5 => 0x85#8 | 6 => 0x42#8 | 7 => 0x82#8
    | 8 => 0xC7#8 | 9 => 0xA1#8 | 10 => 0x78#8 | 11 => 0x4F#8
    | 12 => 0xE2#8 | 13 => 0x35#8 | 14 => 0xEA#8 | _ => 0xAD#8
  | 8 => match x.toNat % 16 with
    | 0 => 0xDC#8 | 1 => 0x0E#8 | 2 => 0xD3#8 | 3 => 0x2D#8
    | 4 => 0x6A#8 | 5 => 0x5A#8 | 6 => 0x44#8 | 7 => 0xAB#8
    | 8 => 0xC8#8 | 9 => 0xE5#8 | 10 => 0x37#8 | 11 => 0x0A#8
    | 12 => 0x6B#8 | 13 => 0x51#8 | 14 => 0xE3#8 | _ => 0x14#8
  | 9 => match x.toNat % 16 with
    | 0 => 0xCD#8 | 1 => 0x56#8 | 2 => 0x4A#8 | 3 => 0xD6#8
    | 4 => 0x08#8 | 5 => 0x83#8 | 6 => 0xBB#8 | 7 => 0x33#8
    | 8 => 0xE1#8 | 9 => 0x30#8 | 10 => 0x4E#8 | 11 => 0x24#8
    | 12 => 0x5E#8 | 13 => 0xB4#8 | 14 => 0x00#8 | _ => 0x48#8
  | 10 => match x.toNat % 16 with
    | 0 => 0x5F#8 | 1 => 0x22#8 | 2 => 0x0B#8 | 3 => 0x50#8
    | 4 => 0x3D#8 | 5 => 0x80#8 | 6 => 0x1A#8 | 7 => 0xBF#8
    | 8 => 0xCC#8 | 9 => 0xFF#8 | 10 => 0x64#8 | 11 => 0x87#8
    | 12 => 0x1B#8 | 13 => 0xC4#8 | 14 => 0x07#8 | _ => 0xF8#8
  | 11 => match x.toNat % 16 with
    | 0 => 0x0C#8 | 1 => 0xD4#8 | 2 => 0xAC#8 | 3 => 0x02#8
    | 4 => 0x10#8 | 5 => 0x84#8 | 6 => 0x7E#8 | 7 => 0x69#8
    | 8 => 0x70#8 | 9 => 0x60#8 | 10 => 0x55#8 | 11 => 0x2A#8
    | 12 => 0x21#8 | 13 => 0x57#8 | 14 => 0x23#8 | _ => 0x66#8
  | 12 => match x.toNat % 16 with
    | 0 => 0x62#8 | 1 => 0x73#8 | 2 => 0xCB#8 | 3 => 0x41#8
    | 4 => 0x58#8 | 5 => 0x71#8 | 6 => 0x77#8 | 7 => 0x1C#8
    | 8 => 0x7B#8 | 9 => 0x8F#8 | 10 => 0x9F#8 | 11 => 0x9D#8
    | 12 => 0xA3#8 | 13 => 0xB1#8 | 14 => 0x7F#8 | _ => 0x5D#8
  | 13 => match x.toNat % 16 with
    | 0 => 0xF4#8 | 1 => 0x06#8 | 2 => 0xAE#8 | 3 => 0xD5#8
    | 4 => 0xE6#8 | 5 => 0x3B#8 | 6 => 0xBA#8 | 7 => 0xFE#8
    | 8 => 0x96#8 | 9 => 0xE7#8 | 10 => 0x0F#8 | 11 => 0x45#8
    | 12 => 0x2C#8 | 13 => 0xF0#8 | 14 => 0xFC#8 | _ => 0xBD#8
  | 14 => match x.toNat % 16 with
    | 0 => 0xE4#8 | 1 => 0x98#8 | 2 => 0xFB#8 | 3 => 0xCA#8
    | 4 => 0x11#8 | 5 => 0xF5#8 | 6 => 0xDD#8 | 7 => 0x7A#8
    | 8 => 0x5C#8 | 9 => 0xFD#8 | 10 => 0xCE#8 | 11 => 0x88#8
    | 12 => 0xD0#8 | 13 => 0x68#8 | 14 => 0x8D#8 | _ => 0x4C#8
  | _ => match x.toNat % 16 with
    | 0 => 0xBE#8 | 1 => 0x04#8 | 2 => 0x38#8 | 3 => 0x1D#8
    | 4 => 0x1E#8 | 5 => 0xF2#8 | 6 => 0x27#8 | 7 => 0x19#8
    | 8 => 0xB2#8 | 9 => 0x75#8 | 10 => 0xA2#8 | 11 => 0xEE#8
    | 12 => 0xDB#8 | 13 => 0xB8#8 | 14 => 0x09#8 | _ => 0x8B#8

/-- Formalization note witness for `paper.md`, Section 3.3, lines 102–125: the printed APA S-box
table fails injectivity at two duplicate pairs (`0x11` and `0xA5` both map to `0x80`; `0x27` and
`0x43` both map to `0xAF`). -/
theorem printedAPATableByte_not_injective : ¬ Function.Injective printedAPATableByte := by
  intro hinj
  have h : printedAPATableByte 0x11#8 = printedAPATableByte 0xA5#8 := by decide
  exact (by decide : (0x11#8 : BitVec 8) ≠ 0xA5#8) (hinj h)

/-- Formalization note witness for `paper.md`, Section 3.3, lines 102–125: the printed APA S-box
table agrees with the exact Cui–Cao transformation `apaSBoxCuiCaoByte` (`0x11d`) on all 254 bytes
other than `0x11` (true value `0xA0`, printed `0x80`) and `0x27` (true value `0xA5`, printed
`0xAF`). -/
theorem printedAPATableByte_eq_cuiCao_of_ne :
    (∀ x : BitVec 8, x ≠ 0x11#8 → x ≠ 0x27#8 →
      printedAPATableByte x = apaSBoxCuiCaoByte x) ∧
    apaSBoxCuiCaoByte 0x11#8 = 0xA0#8 ∧ apaSBoxCuiCaoByte 0x27#8 = 0xA5#8 := by
  refine ⟨?_, by decide, by decide⟩
  intro x hx1 hx2
  have hfin : ∀ k : Fin 256,
      let b : BitVec 8 := BitVec.ofNat 8 k.val
      b ≠ 0x11#8 → b ≠ 0x27#8 → printedAPATableByte b = apaSBoxCuiCaoByte b :=
    fin256_split_all
      (fun k ↦ let b : BitVec 8 := BitVec.ofNat 8 k.val
        b ≠ 0x11#8 → b ≠ 0x27#8 → printedAPATableByte b = apaSBoxCuiCaoByte b)
      (by decide) (by decide) (by decide) (by decide)
  have hx_eq : BitVec.ofNat 8 x.toNat = x := by simp
  simpa only [hx_eq] using hfin ⟨x.toNat, x.isLt⟩ (by simpa [hx_eq] using hx1)
    (by simpa [hx_eq] using hx2)

/-- Formalization note witness for `paper.md`, Section 3.3, line 55 vs lines 102–150: under the
AES irreducible polynomial `X⁸ + X⁴ + X³ + X + 1` (`0x11b`) stated on line 55, `(A ∘ P ∘ A)(0)`
equals `0xFB`, distinct from the entry `0x8C` in the Cui–Cao APA tables (`0x11d`). -/
theorem apaSBoxAESByte_zero_ne_printed :
    apaSBoxAESByte 0x00#8 = 0xFB#8 ∧ apaSBoxAESByte 0x00#8 ≠ 0x8C#8 := by
  decide

end Papers.arxiv_1709_07620
