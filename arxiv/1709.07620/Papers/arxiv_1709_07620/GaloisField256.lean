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

public import CslibFrontier.Foundations.Data.BitString.BitVec
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Galois Fields `GF(2⁸)`, Power Map, and AES Affine Transformation for `arXiv:1709.07620v1`

Core finite-field and linear-algebraic foundations for Section 3.3 of Musheer Ahmad and Akshay
Chopra, *Chaotic Dynamic S Boxes Based Substitution Approach for Digital Images*
(`arXiv:1709.07620v1`):

- Genuine quotient-field constructions `GF256AES := AdjoinRoot (X⁸ + X⁴ + X³ + X + 1)` (`0x11b`,
  `paper.md`, line 55) and `GF256CuiCao := AdjoinRoot (X⁸ + X⁴ + X³ + X² + 1)` (`0x11d`, Cui & Cao
  [3]), with proofs of irreducibility over `ZMod 2`, `Field` and `CharP _ 2` instances,
  cardinality `256`, `Algebra` isomorphisms to `GaloisField 2 8`, and verified computable
  `BitVec 8` arithmetic (`gfMul`, `gfPow`, `gfInv`).
- Power map `P(x) = x⁻¹` (`P(0) = 0`), proved involutive, bijective, and equal to `x²⁵⁴`.
- AES `8 × 8` circulant matrix `aesAffineMatrix` over `ZMod 2` (`paper.md`, lines 62–71), its
  explicit inverse `aesAffineMatrixInv`, `det = 1`, and the bijective affine transformation
  `A(x) = M · x ⊕ 0x63` on `BitVec 8`, `GF256AES`, and `GF256CuiCao`.

## Main definitions

- `Papers.arxiv_1709_07620.aesModPoly`, `cuiCaoModPoly`: irreducible degree-8 moduli over `𝔽₂`.
- `Papers.arxiv_1709_07620.GF256AES`, `GF256CuiCao`: quotient fields `𝔽₂[X] / (p)`.
- `Papers.arxiv_1709_07620.byteEquivAES`, `byteEquivCuiCao`: verified `BitVec 8` bridges.
- `Papers.arxiv_1709_07620.powerMap`, `aesAffineMatrix`, `affineByte`, `affineAES`,
  `affineCuiCao`: power and affine maps of Section 3.3.

## Main results

- `Papers.arxiv_1709_07620.irreducible_aesModPoly`, `irreducible_cuiCaoModPoly`: irreducibility.
- `Papers.arxiv_1709_07620.card_GF256AES`, `card_GF256CuiCao`: `Fintype.card = 256`.
- `Papers.arxiv_1709_07620.powerMap_eq_pow_254`, `aesAffineMatrix_det`,
  `affineByte_bijective`: structural properties of `P` and `A`.
-/

public section

namespace Papers.arxiv_1709_07620

open Polynomial

/-! ### Bitmask-to-Polynomial Bridge over `ZMod 2` -/

private theorem zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

private theorem testBit_lt_two_pow_false {n k : ℕ} (h : n < 2 ^ k) : n.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]
  decide

private theorem testBit_log2_true {n : ℕ} (hn : n ≠ 0) : n.testBit (Nat.log 2 n) = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have h2 : 2 ^ (Nat.log 2 n + 1) = 2 * 2 ^ Nat.log 2 n := by ring
  have hpos : 0 < 2 ^ Nat.log 2 n := by positivity
  have hdiv : n / 2 ^ Nat.log 2 n = 1 := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr (by omega))
    · exact (Nat.le_div_iff_mul_le hpos).mpr (by omega)
  rw [hdiv]
  decide

private theorem testBit_add_two_pow {a b i : ℕ} (ha : a < 2 ^ b) :
    (a + 2 ^ b).testBit i = (decide (i = b) || a.testBit i) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hib : i = b
  · subst hib
    have hpos : 0 < 2 ^ i := by positivity
    rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt ha]
    simp
  · simp only [decide_eq_false hib, Bool.false_or]
    rcases lt_or_gt_of_ne hib with hlt | hgt
    · obtain ⟨k, hk⟩ : ∃ k, b = i + (k + 1) := ⟨b - i - 1, by omega⟩
      have hpow : 2 ^ b = 2 ^ i * (2 * 2 ^ k) := by rw [hk, pow_add, pow_succ']
      have hpos : 0 < 2 ^ i := by positivity
      rw [hpow, Nat.add_mul_div_left _ _ hpos, Nat.add_mul_mod_self_left]
    · have hlt_sum : a + 2 ^ b < 2 ^ i := by
        have h1 : 2 ^ b + 2 ^ b = 2 ^ (b + 1) := by ring
        have h2 : 2 ^ (b + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hlt_a : a < 2 ^ i := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.div_eq_of_lt hlt_sum, Nat.div_eq_of_lt hlt_a]

/-- Convert a natural number bitmask `n` to the polynomial `∑ bit_i(n) · X^i` over `ZMod 2`. -/
noncomputable def polyOfNat (n : ℕ) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range (Nat.log 2 n + 1), if n.testBit i then X ^ i else 0

private theorem coeff_polyOfNat (n i : ℕ) :
    (polyOfNat n).coeff i = if n.testBit i then 1 else 0 := by
  unfold polyOfNat
  have hsum : (∑ j ∈ Finset.range (Nat.log 2 n + 1),
      if n.testBit j = true then (X ^ j : Polynomial (ZMod 2)) else 0).coeff i =
      ∑ j ∈ Finset.range (Nat.log 2 n + 1),
        (if n.testBit j = true then (X ^ j : Polynomial (ZMod 2)) else 0).coeff i := by
    exact map_sum (Polynomial.lcoeff (ZMod 2) i) _ _
  rw [hsum]
  by_cases hi : i < Nat.log 2 n + 1
  · rw [Finset.sum_eq_single i]
    · split_ifs <;> simp
    · intro j _ hji
      split_ifs
      · simp [Polynomial.coeff_X_pow, hji.symm]
      · simp
    · intro hnot
      exact absurd (Finset.mem_range.mpr hi) hnot
  · have hfalse : n.testBit i = false := by
      by_cases hn : n = 0
      · subst hn; simp
      · apply testBit_lt_two_pow_false
        have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
        exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := by have := Finset.mem_range.mp hj; omega
    split_ifs
    · simp [Polynomial.coeff_X_pow, hji.symm]
    · simp

private theorem polyOfNat_zero : polyOfNat 0 = 0 := by
  ext i
  rw [coeff_polyOfNat]
  simp

private theorem polyOfNat_one : polyOfNat 1 = 1 := by
  ext i
  rw [coeff_polyOfNat]
  cases i with
  | zero => simp
  | succ k =>
    have hlt : (1 : ℕ) < 2 ^ (k + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_pos k)
      omega
    rw [testBit_lt_two_pow_false hlt]
    simp [Polynomial.coeff_one]

private theorem polyOfNat_eq_zero_iff (n : ℕ) : polyOfNat n = 0 ↔ n = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have hi : (polyOfNat n).coeff i = 0 := by rw [h]; simp
    rw [coeff_polyOfNat] at hi
    cases hbit : n.testBit i with
    | false => simp
    | true => rw [hbit] at hi; simp at hi
  · rintro rfl; exact polyOfNat_zero

private theorem polyOfNat_xor (a b : ℕ) : polyOfNat (a ^^^ b) = polyOfNat a + polyOfNat b := by
  ext i
  rw [Polynomial.coeff_add, coeff_polyOfNat, coeff_polyOfNat, coeff_polyOfNat, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

private theorem polyOfNat_shiftLeft (a k : ℕ) : polyOfNat (a <<< k) = X ^ k * polyOfNat a := by
  ext i
  rw [coeff_polyOfNat, Polynomial.coeff_X_pow_mul', Nat.testBit_shiftLeft]
  by_cases hik : k ≤ i
  · simp only [hik, ↓reduceIte, decide_true, Bool.true_and, coeff_polyOfNat]
  · simp only [hik, ↓reduceIte, decide_false, Bool.false_and, Bool.false_eq_true]

private theorem polyOfNat_natDegree_lt {n d : ℕ} (h : n < 2 ^ d) (hd : 0 < d) :
    (polyOfNat n).natDegree < d := by
  by_cases hn : n = 0
  · subst hn; rw [polyOfNat_zero]; simpa
  · rw [Polynomial.natDegree_lt_iff_degree_lt ((polyOfNat_eq_zero_iff n).not.mpr hn),
      Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_polyOfNat]
    have hlt : n < 2 ^ m := lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hm)
    rw [testBit_lt_two_pow_false hlt]
    simp

private theorem polyOfNat_natDegree_eq {n : ℕ} (hn : n ≠ 0) :
    (polyOfNat n).natDegree = Nat.log 2 n := by
  apply le_antisymm
  · exact Nat.le_of_lt_succ
      (polyOfNat_natDegree_lt (Nat.lt_pow_succ_log_self (by decide) n) (Nat.succ_pos _))
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_polyOfNat, testBit_log2_true hn]
    decide

private theorem polyOfNat_monic {n : ℕ} (hn : n ≠ 0) : (polyOfNat n).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, polyOfNat_natDegree_eq hn, coeff_polyOfNat,
    testBit_log2_true hn]
  simp

private def natOfPoly (f : Polynomial (ZMod 2)) (bound : ℕ) : ℕ :=
  ∑ i ∈ Finset.range bound, if f.coeff i = 1 then 2 ^ i else 0

private theorem natOfPoly_lt {f : Polynomial (ZMod 2)} {bound : ℕ} :
    natOfPoly f bound < 2 ^ bound := by
  induction bound with
  | zero => simp [natOfPoly]
  | succ b ih =>
    unfold natOfPoly at ih ⊢
    rw [Finset.sum_range_succ]
    have hterm : (if f.coeff b = 1 then 2 ^ b else 0) ≤ 2 ^ b := by split_ifs <;> omega
    have : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by ring
    omega

private theorem testBit_natOfPoly (f : Polynomial (ZMod 2)) (bound i : ℕ) :
    (natOfPoly f bound).testBit i = (decide (i < bound) && decide (f.coeff i = 1)) := by
  induction bound with
  | zero => simp [natOfPoly]
  | succ b ih =>
    have hlt : natOfPoly f b < 2 ^ b := natOfPoly_lt
    have hstep : natOfPoly f (b + 1) =
        natOfPoly f b + if f.coeff b = 1 then 2 ^ b else 0 :=
      Finset.sum_range_succ _ b
    rw [hstep]
    by_cases hfb : f.coeff b = 1
    · simp only [hfb, ↓reduceIte]
      rw [testBit_add_two_pow hlt, ih]
      by_cases hib : i = b
      · subst hib; simp [hfb]
      · have hlt_iff : i < b + 1 ↔ i < b := by omega
        simp [hib, hlt_iff]
    · simp only [hfb, ↓reduceIte, Nat.add_zero, ih]
      by_cases hib : i = b
      · subst hib; simp [hfb]
      · have hlt_iff : i < b + 1 ↔ i < b := by omega
        simp [hlt_iff]

private theorem polyOfNat_natOfPoly {f : Polynomial (ZMod 2)} {bound : ℕ}
    (hdeg : ∀ i, bound ≤ i → f.coeff i = 0) : polyOfNat (natOfPoly f bound) = f := by
  ext i
  rw [coeff_polyOfNat, testBit_natOfPoly]
  by_cases hi : i < bound
  · simp only [decide_eq_true hi, Bool.true_and, decide_eq_true_eq]
    rcases zmod2_eq_zero_or_one (f.coeff i) with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  · simp only [decide_eq_false hi, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact (hdeg i (Nat.not_lt.mp hi)).symm

/-- Fuel-bounded polynomial remainder over `𝔽₂` encoded in natural-number bitmasks. -/
private def polyRem : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, r, _, _ => r
  | fuel + 1, r, b, db =>
    if r = 0 then 0
    else if Nat.log 2 r < db then r
    else polyRem fuel (r ^^^ (b <<< (Nat.log 2 r - db))) b db

private theorem polyOfNat_dvd_polyRem_iff :
    ∀ (fuel r b db : ℕ),
      polyOfNat b ∣ polyOfNat r ↔ polyOfNat b ∣ polyOfNat (polyRem fuel r b db)
  | 0, _, _, _ => Iff.rfl
  | fuel + 1, r, b, db => by
    unfold polyRem
    split_ifs with h0
    · subst h0; rfl
    · rfl
    · rw [← polyOfNat_dvd_polyRem_iff fuel _ b db, polyOfNat_xor, polyOfNat_shiftLeft]
      exact (dvd_add_left (dvd_mul_left (polyOfNat b) _)).symm

private theorem irreducible_polyOfNat_deg8 {p : ℕ} (hp_ge : 256 ≤ p) (hp_lt : p < 512)
    (hrem : ∀ m : Fin 30,
      let b := m.val + 2
      let rem := polyRem 9 p b (Nat.log 2 b)
      rem ≠ 0 ∧ rem < 2 ^ (Nat.log 2 b)) :
    Irreducible (polyOfNat p) := by
  have hp_ne : p ≠ 0 := by omega
  have hlog_p : Nat.log 2 p = 8 := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hp_ne (by omega : p < 2 ^ 9))
    · exact Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 8 ≤ p)
  have hdeg_p : (polyOfNat p).natDegree = 8 := by rw [polyOfNat_natDegree_eq hp_ne, hlog_p]
  have hp_nz : polyOfNat p ≠ 0 := (polyOfNat_eq_zero_iff p).not.mpr hp_ne
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    by_contra hneither
    push Not at hneither
    have ha_ne : a ≠ 0 := fun h ↦ hp_nz (by rw [hab, h, zero_mul])
    have hb_ne : b ≠ 0 := fun h ↦ hp_nz (by rw [hab, h, mul_zero])
    have hdeg_pos : ∀ f : Polynomial (ZMod 2), f ≠ 0 → ¬ IsUnit f → 0 < f.natDegree := by
      intro f hf hnu
      by_contra h0
      have hz : f.natDegree = 0 := by omega
      have hlc : f.leadingCoeff = 1 := by
        rcases zmod2_eq_zero_or_one f.leadingCoeff with hc0 | hc1
        · exact absurd hc0 (Polynomial.leadingCoeff_ne_zero.mpr hf)
        · exact hc1
      have hf1 : f = 1 := by
        have hc0 : f.coeff 0 = 1 := by
          rw [← hz]
          exact hlc
        rw [Polynomial.eq_C_of_natDegree_eq_zero hz, hc0, map_one]
      exact hnu (hf1 ▸ isUnit_one)
    have ha_pos : 0 < a.natDegree := hdeg_pos a ha_ne hneither.1
    have hb_pos : 0 < b.natDegree := hdeg_pos b hb_ne hneither.2
    have hsum : a.natDegree + b.natDegree = 8 := by
      rw [← hdeg_p, hab, Polynomial.natDegree_mul ha_ne hb_ne]
    have hex : ∃ q : Polynomial (ZMod 2), q ≠ 0 ∧ 1 ≤ q.natDegree ∧ q.natDegree ≤ 4 ∧
        q ∣ polyOfNat p := by
      by_cases hle : a.natDegree ≤ 4
      · exact ⟨a, ha_ne, ha_pos, hle, ⟨b, hab⟩⟩
      · exact ⟨b, hb_ne, hb_pos, by omega, ⟨a, by rw [hab, mul_comm]⟩⟩
    obtain ⟨q, _, hq1, hq4, hqdvd⟩ := hex
    set n := natOfPoly q 5
    have hq_eq : polyOfNat n = q := polyOfNat_natOfPoly fun i hi ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hn_lt : n < 32 := natOfPoly_lt (bound := 5)
    have hn_ge : 2 ≤ n := by
      by_contra hlt2
      have hndeg : (polyOfNat n).natDegree = 0 := by
        have hcases : n = 0 ∨ n = 1 := by omega
        rcases hcases with h0 | h1
        · rw [h0, polyOfNat_zero]; simp
        · rw [h1, polyOfNat_natDegree_eq (by decide)]; decide
      rw [hq_eq] at hndeg
      omega
    let m : Fin 30 := ⟨n - 2, by omega⟩
    have hm_val : m.val + 2 = n := by dsimp [m]; omega
    have hrm := hrem m
    dsimp only at hrm
    rw [hm_val] at hrm
    set rem := polyRem 9 p n (Nat.log 2 n)
    have hndvd_rem : polyOfNat n ∣ polyOfNat rem :=
      (polyOfNat_dvd_polyRem_iff 9 p n (Nat.log 2 n)).mp (hq_eq ▸ hqdvd)
    have hrem_nz : polyOfNat rem ≠ 0 := (polyOfNat_eq_zero_iff rem).not.mpr hrm.1
    have hdeg_le : (polyOfNat n).natDegree ≤ (polyOfNat rem).natDegree :=
      Polynomial.natDegree_le_of_dvd hndvd_rem hrem_nz
    have hlog_n_pos : 0 < Nat.log 2 n := by
      rw [← polyOfNat_natDegree_eq (by omega : n ≠ 0), hq_eq]; omega
    have hrem_deg_lt : (polyOfNat rem).natDegree < Nat.log 2 n :=
      polyOfNat_natDegree_lt hrm.2 hlog_n_pos
    rw [polyOfNat_natDegree_eq (by omega : n ≠ 0)] at hdeg_le
    omega

/-! ### Irreducible Degree-8 Moduli and `GF(2⁸)` Fields -/

/-- The AES irreducible polynomial `X⁸ + X⁴ + X³ + X + 1` over `𝔽₂` (`0x11b`, `paper.md`,
Section 3.3, line 55). -/
noncomputable def aesModPoly : Polynomial (ZMod 2) :=
  X ^ 8 + X ^ 4 + X ^ 3 + X + 1

/-- The Cui–Cao primitive polynomial `X⁸ + X⁴ + X³ + X² + 1` over `𝔽₂` (`0x11d`, Cui & Cao [3],
used to generate the APA S-box and 253-term algebraic expression tables in `paper.md`, §3.3). -/
noncomputable def cuiCaoModPoly : Polynomial (ZMod 2) :=
  X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + 1

private theorem polyOfNat_aesMod : polyOfNat 0x11b = aesModPoly := by
  ext i
  rw [coeff_polyOfNat, aesModPoly]
  simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one]
  by_cases hi : i < 9
  · have hi_fin : (⟨i, hi⟩ : Fin 9).val = i := rfl
    rw [← hi_fin]
    generalize (⟨i, hi⟩ : Fin 9) = k
    fin_cases k <;> decide
  · have hlt : (0x11b : ℕ) < 2 ^ i := lt_of_lt_of_le (by decide : (0x11b : ℕ) < 2 ^ 9)
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [testBit_lt_two_pow_false hlt]
    have h8 : i ≠ 8 := by omega
    have h4 : i ≠ 4 := by omega
    have h3 : i ≠ 3 := by omega
    have h1 : 1 ≠ i := by omega
    have h0 : i ≠ 0 := by omega
    simp [h8, h4, h3, h1, h0]

private theorem polyOfNat_cuiCaoMod : polyOfNat 0x11d = cuiCaoModPoly := by
  ext i
  rw [coeff_polyOfNat, cuiCaoModPoly]
  simp only [coeff_add, coeff_X_pow, coeff_one]
  by_cases hi : i < 9
  · have hi_fin : (⟨i, hi⟩ : Fin 9).val = i := rfl
    rw [← hi_fin]
    generalize (⟨i, hi⟩ : Fin 9) = k
    fin_cases k <;> decide
  · have hlt : (0x11d : ℕ) < 2 ^ i := lt_of_lt_of_le (by decide : (0x11d : ℕ) < 2 ^ 9)
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [testBit_lt_two_pow_false hlt]
    have h8 : i ≠ 8 := by omega
    have h4 : i ≠ 4 := by omega
    have h3 : i ≠ 3 := by omega
    have h2 : i ≠ 2 := by omega
    have h0 : i ≠ 0 := by omega
    simp [h8, h4, h3, h2, h0]

/-- The AES modulus `X⁸ + X⁴ + X³ + X + 1` is irreducible over `𝔽₂`. -/
theorem irreducible_aesModPoly : Irreducible aesModPoly := by
  rw [← polyOfNat_aesMod]
  exact irreducible_polyOfNat_deg8 (by decide) (by decide) (by decide)

/-- The Cui–Cao modulus `X⁸ + X⁴ + X³ + X² + 1` is irreducible over `𝔽₂`. -/
theorem irreducible_cuiCaoModPoly : Irreducible cuiCaoModPoly := by
  rw [← polyOfNat_cuiCaoMod]
  exact irreducible_polyOfNat_deg8 (by decide) (by decide) (by decide)

/-- The finite field `GF(2⁸) = 𝔽₂[X] / (X⁸ + X⁴ + X³ + X + 1)` (`paper.md`, Section 3.3). -/
abbrev GF256AES : Type := AdjoinRoot aesModPoly

/-- The finite field `GF(2⁸) = 𝔽₂[X] / (X⁸ + X⁴ + X³ + X² + 1)` (Cui & Cao [3]). -/
abbrev GF256CuiCao : Type := AdjoinRoot cuiCaoModPoly

/-- `GF256AES` is a field. -/
noncomputable instance instFieldGF256AES : Field GF256AES :=
  @AdjoinRoot.instField (ZMod 2) _ aesModPoly ⟨irreducible_aesModPoly⟩

/-- `GF256CuiCao` is a field. -/
noncomputable instance instFieldGF256CuiCao : Field GF256CuiCao :=
  @AdjoinRoot.instField (ZMod 2) _ cuiCaoModPoly ⟨irreducible_cuiCaoModPoly⟩

/-- `GF256AES` has characteristic `2`. -/
noncomputable instance instCharPGF256AES : CharP GF256AES 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) GF256AES).injective 2

/-- `GF256CuiCao` has characteristic `2`. -/
noncomputable instance instCharPGF256CuiCao : CharP GF256CuiCao 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) GF256CuiCao).injective 2

/-- Strict kernel evaluation combinator for `BitVec 8` (forces call-by-value reduction during
`decide` without changing extensional semantics). -/
@[expose]
def strictByte (x : BitVec 8) (f : BitVec 8 → BitVec 8) : BitVec 8 :=
  match x with
  | ⟨⟨0, h⟩⟩ => f ⟨⟨0, h⟩⟩
  | ⟨⟨n + 1, h⟩⟩ => f ⟨⟨n + 1, h⟩⟩

private theorem strictByte_eq (x : BitVec 8) (f : BitVec 8 → BitVec 8) :
    strictByte x f = f x := by
  rcases x with ⟨⟨_ | _, _⟩⟩ <;> rfl

/-- Multiplication by `X` modulo `X⁸ + poly` on 8-bit vectors. -/
@[expose]
def gfMulX (poly a : BitVec 8) : BitVec 8 :=
  strictByte a fun a ↦ if a.getMsbD 0 then (a <<< 1) ^^^ poly else a <<< 1

/-- Structural helper loop for carry-less multiplication modulo `X⁸ + poly`. -/
@[expose]
def gfMulAux (poly : BitVec 8) : ℕ → BitVec 8 → BitVec 8 → BitVec 8 → BitVec 8
  | 0, _, _, acc => acc
  | k + 1, cur, b, acc =>
    strictByte cur fun cur ↦
      strictByte b fun b ↦
        strictByte acc fun acc ↦
          let acc' := if b.getLsbD 0 then acc ^^^ cur else acc
          gfMulAux poly k (gfMulX poly cur) (b >>> 1) acc'

/-- Computable multiplication in `GF(2⁸)` modulo `X⁸ + poly`. -/
@[expose]
def gfMul (poly a b : BitVec 8) : BitVec 8 :=
  gfMulAux poly 8 a b 0#8

/-- Structural binary-squaring loop for exponentiation modulo `X⁸ + poly`. -/
@[expose]
def gfPowAux (poly : BitVec 8) : ℕ → BitVec 8 → ℕ → BitVec 8 → BitVec 8
  | 0, _, _, acc => acc
  | k + 1, base, n, acc =>
    strictByte base fun base ↦
      strictByte acc fun acc ↦
        let acc' := if n % 2 = 1 then gfMul poly acc base else acc
        gfPowAux poly k (gfMul poly base base) (n / 2) acc'

/-- Fallback structural exponentiation for exponents `n ≥ 256`. -/
@[expose]
def gfPowLinear (poly a : BitVec 8) : ℕ → BitVec 8
  | 0 => 1#8
  | n + 1 => gfMul poly a (gfPowLinear poly a n)

/-- Computable exponentiation in `GF(2⁸)` modulo `X⁸ + poly` (fast 8-step binary squaring for
`n < 256`, structural fallback for `n ≥ 256`). -/
@[expose]
def gfPow (poly a : BitVec 8) (n : ℕ) : BitVec 8 :=
  if n < 256 then gfPowAux poly 8 a n 1#8 else gfPowLinear poly a n

/-- Computable multiplicative inverse (with `0 ↦ 0`) in `GF(2⁸)` via `x ↦ x²⁵⁴`. -/
@[expose]
def gfInv (poly a : BitVec 8) : BitVec 8 :=
  gfPow poly a 254

private theorem byteToRoot_bijective {f : Polynomial (ZMod 2)} {p : ℕ}
    (hf : f = polyOfNat p) (hp_ge : 256 ≤ p) (hp_lt : p < 512) :
    Function.Bijective (fun a : BitVec 8 ↦ AdjoinRoot.mk f (polyOfNat a.toNat)) := by
  subst hf
  have hp_ne : p ≠ 0 := by omega
  have hlog : Nat.log 2 p = 8 := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hp_ne (by omega : p < 2 ^ 9))
    · exact Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 8 ≤ p)
  have hdeg : (polyOfNat p).natDegree = 8 := by rw [polyOfNat_natDegree_eq hp_ne, hlog]
  have hmonic : (polyOfNat p).Monic := polyOfNat_monic hp_ne
  constructor
  · intro a b hab
    have hdvd : polyOfNat p ∣ polyOfNat a.toNat - polyOfNat b.toNat :=
      AdjoinRoot.mk_eq_mk.mp hab
    have hsub : polyOfNat a.toNat - polyOfNat b.toNat = polyOfNat (a ^^^ b).toNat := by
      rw [BitVec.toNat_xor, polyOfNat_xor, sub_eq_add_neg, CharTwo.neg_eq]
    rw [hsub] at hdvd
    by_contra hne
    have hxor_ne : (a ^^^ b).toNat ≠ 0 := by
      intro hz
      apply hne
      have hbv : a ^^^ b = 0#8 := BitVec.eq_of_toNat_eq hz
      have hxb := congrArg (· ^^^ b) hbv
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at hxb
      exact hxb
    have hnz : polyOfNat (a ^^^ b).toNat ≠ 0 := (polyOfNat_eq_zero_iff _).not.mpr hxor_ne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hnz
    have hlt := polyOfNat_natDegree_lt (a ^^^ b).isLt (by decide : 0 < 8)
    omega
  · intro z
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
    set r := g %ₘ polyOfNat p
    have hr_deg : r.degree < (polyOfNat p).degree := Polynomial.degree_modByMonic_lt g hmonic
    have hr_coeff : ∀ i, 8 ≤ i → r.coeff i = 0 := by
      intro i hi
      apply Polynomial.coeff_eq_zero_of_degree_lt
      have hp_deg : (polyOfNat p).degree = (8 : ℕ) := by
        rw [Polynomial.degree_eq_natDegree ((polyOfNat_eq_zero_iff p).not.mpr hp_ne), hdeg]
      rw [hp_deg] at hr_deg
      exact lt_of_lt_of_le hr_deg (WithBot.coe_le_coe.mpr hi)
    let a : BitVec 8 := BitVec.ofNat 8 (natOfPoly r 8)
    refine ⟨a, ?_⟩
    dsimp only
    have ha_val : a.toNat = natOfPoly r 8 := by
      simp only [a, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (natOfPoly_lt (bound := 8))
    rw [ha_val, polyOfNat_natOfPoly hr_coeff]
    exact AdjoinRoot.mk_eq_mk.mpr (by
      dsimp only [r]
      rw [Polynomial.modByMonic_eq_sub_mul_div]
      simp)

private theorem byteToRoot_xor {f : Polynomial (ZMod 2)} (a b : BitVec 8) :
    AdjoinRoot.mk f (polyOfNat (a ^^^ b).toNat) =
      AdjoinRoot.mk f (polyOfNat a.toNat) + AdjoinRoot.mk f (polyOfNat b.toNat) := by
  rw [BitVec.toNat_xor, polyOfNat_xor, map_add]

private theorem xor_256_of_lt {n : ℕ} (hn : n < 256) : n + 256 = (1 <<< 8) ^^^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h1 : (1 <<< 8 : ℕ) = 2 ^ 8 := by decide
  rw [h1, show (256 : ℕ) = 2 ^ 8 by decide, testBit_add_two_pow hn, Nat.testBit_xor,
    Nat.testBit_two_pow]
  by_cases hi : i = 8
  · subst hi; rw [testBit_lt_two_pow_false hn]; decide
  · have hne : 8 ≠ i := Ne.symm hi
    simp [hi, hne]

private theorem byteToRoot_mulX {f : Polynomial (ZMod 2)} {poly : BitVec 8}
    (hf : f = polyOfNat (256 + poly.toNat)) (a : BitVec 8) :
    AdjoinRoot.mk f (polyOfNat (gfMulX poly a).toNat) =
      AdjoinRoot.root f * AdjoinRoot.mk f (polyOfNat a.toNat) := by
  subst hf
  set p := 256 + poly.toNat
  have hp_xor : p = (1 <<< 8) ^^^ poly.toNat := by
    have := xor_256_of_lt poly.isLt
    dsimp only [p]; omega
  have hmod_eq : polyOfNat p = X ^ 8 + polyOfNat poly.toNat := by
    rw [hp_xor, polyOfNat_xor, polyOfNat_shiftLeft, polyOfNat_one, mul_one]
  have h256 : polyOfNat 256 = X ^ 8 := by
    have : (256 : ℕ) = 1 <<< 8 := by decide
    rw [this, polyOfNat_shiftLeft, polyOfNat_one, mul_one]
  have hsh : (a <<< 1).toNat = (a.toNat <<< 1) % 256 := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  unfold gfMulX
  rw [strictByte_eq]
  have hmsb : a.getMsbD 0 = decide (128 ≤ a.toNat) := by
    rw [BitVec.getMsbD_eq_getLsbD]
    have h7 : 8 - 1 - 0 = 7 := by decide
    rw [h7, decide_eq_true (by decide : 0 < 8), Bool.true_and,
      BitVec.getLsbD_eq_getElem (by decide : 7 < 8),
      BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    have ha := a.isLt
    have h27 : 2 ^ 7 = 128 := by decide
    rw [h27]
    by_cases h : 128 ≤ a.toNat
    · have : a.toNat / 128 = 1 := by omega
      simp [h, this]
    · have : a.toNat / 128 = 0 := by omega
      simp [h, this]
  rw [hmsb]
  by_cases h128 : 128 ≤ a.toNat
  · simp only [decide_eq_true h128, ↓reduceIte]
    have hlt := a.isLt
    have hsh_eq : (a <<< 1).toNat = (a.toNat <<< 1) ^^^ 256 := by
      rw [hsh]
      have h2a : a.toNat <<< 1 = (a.toNat * 2 - 256) + 256 := by rw [Nat.shiftLeft_eq]; omega
      have hmod : (a.toNat <<< 1) % 256 = a.toNat * 2 - 256 := by rw [Nat.shiftLeft_eq]; omega
      rw [hmod, h2a, xor_256_of_lt (by omega : a.toNat * 2 - 256 < 256)]
      have h1 : (1 <<< 8 : ℕ) = 256 := by decide
      rw [h1, Nat.xor_comm 256 _, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [BitVec.toNat_xor, hsh_eq, polyOfNat_xor, polyOfNat_xor, polyOfNat_shiftLeft, h256,
      pow_one]
    have hsum : X * polyOfNat a.toNat + X ^ 8 + polyOfNat poly.toNat =
        X * polyOfNat a.toNat + polyOfNat p := by
      rw [hmod_eq, add_assoc]
    rw [hsum, map_add, AdjoinRoot.mk_self, add_zero, map_mul]
    rfl
  · simp only [decide_eq_false h128, Bool.false_eq_true, ↓reduceIte]
    have hsh_eq : (a <<< 1).toNat = a.toNat <<< 1 := by
      rw [hsh, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hsh_eq, polyOfNat_shiftLeft, pow_one, map_mul]
    rfl

private theorem byteToRoot_mulAux {f : Polynomial (ZMod 2)} {poly : BitVec 8}
    (hf : f = polyOfNat (256 + poly.toNat)) :
    ∀ (k : ℕ) (cur b acc : BitVec 8),
      b.toNat < 2 ^ k →
      AdjoinRoot.mk f (polyOfNat (gfMulAux poly k cur b acc).toNat) =
        AdjoinRoot.mk f (polyOfNat acc.toNat) +
          AdjoinRoot.mk f (polyOfNat cur.toNat) * AdjoinRoot.mk f (polyOfNat b.toNat)
  | 0, cur, b, acc, hb => by
    have hb0 : b.toNat = 0 := by omega
    simp only [gfMulAux, hb0, polyOfNat_zero, map_zero, mul_zero, add_zero]
  | k + 1, cur, b, acc, hb => by
    unfold gfMulAux
    rw [strictByte_eq, strictByte_eq, strictByte_eq]
    have hbshr : (b >>> 1).toNat < 2 ^ k := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_one]
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    rw [byteToRoot_mulAux hf k (gfMulX poly cur) (b >>> 1) _ hbshr, byteToRoot_mulX hf]
    have hb_split : polyOfNat b.toNat =
        (if b.getLsbD 0 then (1 : Polynomial (ZMod 2)) else 0) +
          X * polyOfNat (b >>> 1).toNat := by
      ext i
      rw [coeff_polyOfNat, Polynomial.coeff_add]
      cases i with
      | zero =>
        rw [Polynomial.coeff_X_mul_zero, add_zero,
          BitVec.getLsbD_eq_getElem (by decide : 0 < 8), BitVec.getElem_eq_testBit_toNat]
        cases b.toNat.testBit 0 <;> simp
      | succ j =>
        rw [Polynomial.coeff_X_mul, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_one]
        have htb : (b.toNat / 2).testBit j = b.toNat.testBit (j + 1) := by
          rw [Nat.testBit_div_two]
        rw [coeff_polyOfNat, htb]
        split_ifs <;> simp [Polynomial.coeff_one]
    rw [hb_split, map_add, map_mul]
    have hroot : AdjoinRoot.mk f X = AdjoinRoot.root f := rfl
    rw [hroot]
    cases h0 : b.getLsbD 0 with
    | true =>
      simp only [↓reduceIte, byteToRoot_xor, map_one]
      ring
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, map_zero]
      ring

private theorem byteToRoot_mul {f : Polynomial (ZMod 2)} {poly : BitVec 8}
    (hf : f = polyOfNat (256 + poly.toNat)) (a b : BitVec 8) :
    AdjoinRoot.mk f (polyOfNat (gfMul poly a b).toNat) =
      AdjoinRoot.mk f (polyOfNat a.toNat) * AdjoinRoot.mk f (polyOfNat b.toNat) := by
  unfold gfMul
  rw [byteToRoot_mulAux hf 8 a b 0#8 b.isLt]
  simp [polyOfNat_zero]

private theorem byteToRoot_powAux {f : Polynomial (ZMod 2)} {poly : BitVec 8}
    (hf : f = polyOfNat (256 + poly.toNat)) :
    ∀ (k : ℕ) (base : BitVec 8) (n : ℕ) (acc : BitVec 8),
      n < 2 ^ k →
      AdjoinRoot.mk f (polyOfNat (gfPowAux poly k base n acc).toNat) =
        AdjoinRoot.mk f (polyOfNat acc.toNat) *
          (AdjoinRoot.mk f (polyOfNat base.toNat)) ^ n
  | 0, base, n, acc, hn => by
    have hn0 : n = 0 := by omega
    subst hn0
    simp [gfPowAux]
  | k + 1, base, n, acc, hn => by
    unfold gfPowAux
    rw [strictByte_eq, strictByte_eq]
    have hdiv : n / 2 < 2 ^ k := by rw [pow_succ] at hn; omega
    have hb2 : AdjoinRoot.mk f (polyOfNat (gfMul poly base base).toNat) =
        (AdjoinRoot.mk f (polyOfNat base.toNat)) ^ 2 := by
      rw [byteToRoot_mul hf, sq]
    rw [byteToRoot_powAux hf k _ _ _ hdiv, hb2, ← pow_mul]
    split_ifs with hodd
    · rw [byteToRoot_mul hf, mul_assoc, ← pow_succ']
      congr 2; omega
    · congr 2; omega

private theorem byteToRoot_powLinear {f : Polynomial (ZMod 2)} {poly : BitVec 8}
    (hf : f = polyOfNat (256 + poly.toNat)) (a : BitVec 8) :
    ∀ n : ℕ,
      AdjoinRoot.mk f (polyOfNat (gfPowLinear poly a n).toNat) =
        (AdjoinRoot.mk f (polyOfNat a.toNat)) ^ n
  | 0 => by
    simp only [gfPowLinear, pow_zero]
    have h1 : (1#8 : BitVec 8).toNat = 1 := rfl
    rw [h1, polyOfNat_one, map_one]
  | n + 1 => by
    rw [gfPowLinear, byteToRoot_mul hf, byteToRoot_powLinear hf a n, pow_succ']

private theorem byteToRoot_pow {f : Polynomial (ZMod 2)} {poly : BitVec 8}
    (hf : f = polyOfNat (256 + poly.toNat)) (a : BitVec 8) (n : ℕ) :
    AdjoinRoot.mk f (polyOfNat (gfPow poly a n).toNat) =
      (AdjoinRoot.mk f (polyOfNat a.toNat)) ^ n := by
  unfold gfPow
  split_ifs with hn
  · rw [byteToRoot_powAux hf 8 a n 1#8 (by omega)]
    have h1 : (1#8 : BitVec 8).toNat = 1 := rfl
    rw [h1, polyOfNat_one, map_one, one_mul]
  · exact byteToRoot_powLinear hf a n

/-- Canonical equivalence between 8-bit vectors `BitVec 8` and `GF256AES`. -/
noncomputable def byteEquivAES : BitVec 8 ≃ GF256AES :=
  Equiv.ofBijective
    (fun a : BitVec 8 ↦ AdjoinRoot.mk aesModPoly (polyOfNat a.toNat))
    (byteToRoot_bijective polyOfNat_aesMod.symm (by decide) (by decide))

/-- Canonical equivalence between 8-bit vectors `BitVec 8` and `GF256CuiCao`. -/
noncomputable def byteEquivCuiCao : BitVec 8 ≃ GF256CuiCao :=
  Equiv.ofBijective
    (fun a : BitVec 8 ↦ AdjoinRoot.mk cuiCaoModPoly (polyOfNat a.toNat))
    (byteToRoot_bijective polyOfNat_cuiCaoMod.symm (by decide) (by decide))

/-- `GF256AES` is finite of cardinality `256`. -/
noncomputable instance instFintypeGF256AES : Fintype GF256AES :=
  Fintype.ofEquiv (BitVec 8) byteEquivAES

/-- `GF256CuiCao` is finite of cardinality `256`. -/
noncomputable instance instFintypeGF256CuiCao : Fintype GF256CuiCao :=
  Fintype.ofEquiv (BitVec 8) byteEquivCuiCao

/-- `GF256AES` has exactly `256 = 2⁸` elements. -/
theorem card_GF256AES : Fintype.card GF256AES = 256 := by
  rw [Fintype.card_congr byteEquivAES.symm, ← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]
  decide

/-- `GF256CuiCao` has exactly `256 = 2⁸` elements. -/
theorem card_GF256CuiCao : Fintype.card GF256CuiCao = 256 := by
  rw [Fintype.card_congr byteEquivCuiCao.symm, ← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]
  decide

/-- `GF256AES` is `ZMod 2`-algebra isomorphic to Mathlib's `GaloisField 2 8`. -/
noncomputable def gf256AESEquivGaloisField : GF256AES ≃ₐ[ZMod 2] GaloisField 2 8 :=
  GaloisField.algEquivGaloisFieldOfFintype 2 8 (by rw [card_GF256AES]; decide)

/-- `GF256CuiCao` is `ZMod 2`-algebra isomorphic to Mathlib's `GaloisField 2 8`. -/
noncomputable def gf256CuiCaoEquivGaloisField : GF256CuiCao ≃ₐ[ZMod 2] GaloisField 2 8 :=
  GaloisField.algEquivGaloisFieldOfFintype 2 8 (by rw [card_GF256CuiCao]; decide)

/-- `byteEquivAES` maps `0#8` to `0`. -/
@[simp]
theorem byteEquivAES_zero : byteEquivAES 0#8 = 0 := by
  change AdjoinRoot.mk aesModPoly (polyOfNat 0) = 0
  rw [polyOfNat_zero, map_zero]

/-- `byteEquivCuiCao` maps `0#8` to `0`. -/
@[simp]
theorem byteEquivCuiCao_zero : byteEquivCuiCao 0#8 = 0 := by
  change AdjoinRoot.mk cuiCaoModPoly (polyOfNat 0) = 0
  rw [polyOfNat_zero, map_zero]

/-- `byteEquivAES` maps `1#8` to `1`. -/
@[simp]
theorem byteEquivAES_one : byteEquivAES 1#8 = 1 := by
  change AdjoinRoot.mk aesModPoly (polyOfNat 1) = 1
  rw [polyOfNat_one, map_one]

/-- `byteEquivCuiCao` maps `1#8` to `1`. -/
@[simp]
theorem byteEquivCuiCao_one : byteEquivCuiCao 1#8 = 1 := by
  change AdjoinRoot.mk cuiCaoModPoly (polyOfNat 1) = 1
  rw [polyOfNat_one, map_one]

/-- `byteEquivAES` sends bitwise XOR to addition in `GF256AES`. -/
theorem byteEquivAES_xor (a b : BitVec 8) :
    byteEquivAES (a ^^^ b) = byteEquivAES a + byteEquivAES b :=
  byteToRoot_xor a b

/-- `byteEquivCuiCao` sends bitwise XOR to addition in `GF256CuiCao`. -/
theorem byteEquivCuiCao_xor (a b : BitVec 8) :
    byteEquivCuiCao (a ^^^ b) = byteEquivCuiCao a + byteEquivCuiCao b :=
  byteToRoot_xor a b

/-- `byteEquivAES` sends `gfMul 0x1b#8` to multiplication in `GF256AES`. -/
theorem byteEquivAES_mul (a b : BitVec 8) :
    byteEquivAES (gfMul 0x1b#8 a b) = byteEquivAES a * byteEquivAES b :=
  byteToRoot_mul polyOfNat_aesMod.symm a b

/-- `byteEquivCuiCao` sends `gfMul 0x1d#8` to multiplication in `GF256CuiCao`. -/
theorem byteEquivCuiCao_mul (a b : BitVec 8) :
    byteEquivCuiCao (gfMul 0x1d#8 a b) = byteEquivCuiCao a * byteEquivCuiCao b :=
  byteToRoot_mul polyOfNat_cuiCaoMod.symm a b

/-- `byteEquivAES` sends `gfPow 0x1b#8` to powers in `GF256AES`. -/
theorem byteEquivAES_pow (a : BitVec 8) (n : ℕ) :
    byteEquivAES (gfPow 0x1b#8 a n) = (byteEquivAES a) ^ n :=
  byteToRoot_pow polyOfNat_aesMod.symm a n

/-- `byteEquivCuiCao` sends `gfPow 0x1d#8` to powers in `GF256CuiCao`. -/
theorem byteEquivCuiCao_pow (a : BitVec 8) (n : ℕ) :
    byteEquivCuiCao (gfPow 0x1d#8 a n) = (byteEquivCuiCao a) ^ n :=
  byteToRoot_pow polyOfNat_cuiCaoMod.symm a n

/-! ### Power Function `P(x)` and AES Affine Map `A(x)` (Section 3.3) -/

/-- The power function `P(x) = x⁻¹` for `x ≠ 0` and `P(0) = 0` (`paper.md`, Section 3.3,
lines 58–61). -/
def powerMap {K : Type*} [Field K] (x : K) : K :=
  x⁻¹

/-- Semantic characterization of `powerMap` as field inversion (with `0⁻¹ = 0`). -/
theorem powerMap_eq_inv {K : Type*} [Field K] (x : K) : powerMap x = x⁻¹ := by
  rfl

/-- `powerMap 0 = 0`. -/
@[simp]
theorem powerMap_zero {K : Type*} [Field K] : powerMap (0 : K) = 0 :=
  inv_zero

/-- `powerMap` agrees with the piecewise definition (`x⁻¹` if `x ≠ 0`, `0` if `x = 0`). -/
theorem powerMap_eq_ite {K : Type*} [Field K] [DecidableEq K] (x : K) :
    powerMap x = if x = 0 then 0 else x⁻¹ := by
  unfold powerMap
  split_ifs with h
  · rw [h, inv_zero]
  · rfl

/-- The power map `P` is an involution (`P (P x) = x`). -/
theorem powerMap_involutive {K : Type*} [Field K] : Function.Involutive (powerMap (K := K)) :=
  fun x ↦ inv_inv x

/-- The power map `P` is a bijection on any field `K`. -/
theorem powerMap_bijective {K : Type*} [Field K] : Function.Bijective (powerMap (K := K)) :=
  powerMap_involutive.bijective

/-- Every nonzero element of a field of order `256` satisfies `x²⁵⁵ = 1`. -/
theorem pow_255_eq_one_of_ne_zero {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 256) {x : K} (hx : x ≠ 0) : x ^ 255 = 1 := by
  have h := FiniteField.pow_card_sub_one_eq_one x hx
  rwa [hcard] at h

/-- In any field of order `256`, `P(x) = x²⁵⁴` for every `x` (including `x = 0`). -/
theorem powerMap_eq_pow_254 {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 256) (x : K) : powerMap x = x ^ 254 := by
  by_cases hx : x = 0
  · subst hx; simp [powerMap]
  · unfold powerMap
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', show (254 + 1 : ℕ) = 255 by decide]
    exact pow_255_eq_one_of_ne_zero hcard hx

/-- `byteEquivAES` sends `gfInv 0x1b#8` to `powerMap` in `GF256AES`. -/
theorem byteEquivAES_inv (a : BitVec 8) :
    byteEquivAES (gfInv 0x1b#8 a) = powerMap (byteEquivAES a) := by
  rw [gfInv, byteEquivAES_pow, powerMap_eq_pow_254 card_GF256AES]

/-- `byteEquivCuiCao` sends `gfInv 0x1d#8` to `powerMap` in `GF256CuiCao`. -/
theorem byteEquivCuiCao_inv (a : BitVec 8) :
    byteEquivCuiCao (gfInv 0x1d#8 a) = powerMap (byteEquivCuiCao a) := by
  rw [gfInv, byteEquivCuiCao_pow, powerMap_eq_pow_254 card_GF256CuiCao]

/-- The `8 × 8` circulant matrix `M` over `𝔽₂` defining the AES affine transformation `A(x)`
(`paper.md`, Section 3.3, lines 62–71). -/
def aesAffineMatrix : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  Matrix.of fun i j ↦
    let d := (j.val + 8 - i.val) % 8
    if d = 0 ∨ 4 ≤ d then 1 else 0

/-- The explicit inverse `M⁻¹` over `𝔽₂` of `aesAffineMatrix`. -/
def aesAffineMatrixInv : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  Matrix.of fun i j ↦
    let d := (j.val + 8 - i.val) % 8
    if d = 2 ∨ d = 5 ∨ d = 7 then 1 else 0

/-- The constant vector `c = (1, 1, 0, 0, 0, 1, 1, 0)ᵀ` (`0x63`) of the AES affine transformation
(`paper.md`, Section 3.3, lines 80–89). -/
def aesAffineConst : Fin 8 → ZMod 2 :=
  fun i ↦ if (0x63#8).getLsbD i.val then 1 else 0

/-- `M · M⁻¹ = I` over `𝔽₂`. -/
theorem aesAffineMatrix_mul_inv : aesAffineMatrix * aesAffineMatrixInv = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  revert i j
  decide

/-- `M⁻¹ · M = I` over `𝔽₂`. -/
theorem aesAffineMatrixInv_mul : aesAffineMatrixInv * aesAffineMatrix = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  revert i j
  decide

/-- The AES affine matrix has determinant `1` over `𝔽₂` and is therefore invertible. -/
theorem aesAffineMatrix_det : aesAffineMatrix.det = 1 := by
  have h : aesAffineMatrix.det * aesAffineMatrixInv.det = 1 := by
    rw [← Matrix.det_mul, aesAffineMatrix_mul_inv, Matrix.det_one]
  rcases zmod2_eq_zero_or_one aesAffineMatrix.det with h0 | h1
  · rw [h0, zero_mul] at h; exact absurd h (by decide)
  · exact h1

/-- Equivalence between `BitVec 8` and `(Fin 8 → ZMod 2)` reading LSB-first bits (compatible with
`Cslib.BitString.equivBitVec`). -/
def bitVecZMod8Equiv : BitVec 8 ≃ (Fin 8 → ZMod 2) where
  toFun b i := if b.getLsbD i.val then 1 else 0
  invFun v := Cslib.BitString.equivBitVec (fun i : Fin 8 ↦ decide (v i = 1))
  left_inv b := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    dsimp only
    rw [Cslib.BitString.getLsbD_equivBitVec _ ⟨i, hi⟩]
    change decide ((if b.getLsbD i = true then (1 : ZMod 2) else 0) = 1) = b.getLsbD i
    cases b.getLsbD i <;> decide
  right_inv v := by
    funext i
    dsimp only
    rw [Cslib.BitString.getLsbD_equivBitVec]
    rcases zmod2_eq_zero_or_one (v i) with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide

private theorem bitVecZMod8Equiv_xor (a b : BitVec 8) :
    bitVecZMod8Equiv (a ^^^ b) = bitVecZMod8Equiv a + bitVecZMod8Equiv b := by
  funext i
  simp only [Pi.add_apply, bitVecZMod8Equiv, Equiv.coe_fn_mk, BitVec.getLsbD_xor]
  cases a.getLsbD i.val <;> cases b.getLsbD i.val <;> decide

/-- Linear part `x ↦ M · x` of the AES affine map on `BitVec 8` (circulant bit-rotation form). -/
@[expose]
def affineLinByte (x : BitVec 8) : BitVec 8 :=
  strictByte x fun x ↦
    x ^^^ x.rotateLeft 1 ^^^ x.rotateLeft 2 ^^^ x.rotateLeft 3 ^^^ x.rotateLeft 4

/-- Inverse of the linear part `x ↦ M⁻¹ · x` on `BitVec 8`. -/
@[expose]
def affineLinByteInv (x : BitVec 8) : BitVec 8 :=
  strictByte x fun x ↦ x.rotateLeft 1 ^^^ x.rotateLeft 3 ^^^ x.rotateLeft 6

/-- The AES affine transformation `A(x) = M · x ⊕ 0x63` on 8-bit bytes (`paper.md`, §3.3). -/
@[expose]
def affineByte (x : BitVec 8) : BitVec 8 :=
  affineLinByte x ^^^ 0x63#8

/-- The inverse AES affine transformation `A⁻¹(y) = M⁻¹ · (y ⊕ 0x63)` on 8-bit bytes. -/
@[expose]
def affineByteInv (y : BitVec 8) : BitVec 8 :=
  affineLinByteInv (y ^^^ 0x63#8)

private theorem bool_xor5_zmod2 (a b c d e : Bool) :
    (if a = (b != (c != (d != e))) then (0 : ZMod 2) else 1) =
      (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) +
        (if d then 1 else 0) + (if e then 1 else 0) := by
  revert a b c d e; decide

private theorem bool_xor3_zmod2 (a b c : Bool) :
    (if a = (b != c) then (0 : ZMod 2) else 1) =
      (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := by
  revert a b c; decide

private theorem bitVecZMod8Equiv_affineLinByte (x : BitVec 8) :
    bitVecZMod8Equiv (affineLinByte x) = aesAffineMatrix.mulVec (bitVecZMod8Equiv x) := by
  funext i
  simp only [bitVecZMod8Equiv, Equiv.coe_fn_mk, affineLinByte, strictByte_eq, Matrix.mulVec,
    dotProduct, Fin.sum_univ_eight, BitVec.getLsbD_xor, BitVec.getLsbD_rotateLeft]
  fin_cases i <;>
    (simp only [aesAffineMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.isValue];
     norm_num;
     rw [bool_xor5_zmod2];
     ring)

private theorem bitVecZMod8Equiv_affineLinByteInv (x : BitVec 8) :
    bitVecZMod8Equiv (affineLinByteInv x) = aesAffineMatrixInv.mulVec (bitVecZMod8Equiv x) := by
  funext i
  simp only [bitVecZMod8Equiv, Equiv.coe_fn_mk, affineLinByteInv, strictByte_eq, Matrix.mulVec,
    dotProduct, Fin.sum_univ_eight, BitVec.getLsbD_xor, BitVec.getLsbD_rotateLeft]
  fin_cases i <;>
    (simp only [aesAffineMatrixInv, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.isValue];
     norm_num;
     rw [bool_xor3_zmod2];
     ring)

/-- `affineLinByte` preserves bitwise XOR (`𝔽₂`-linearity). -/
theorem affineLinByte_xor (a b : BitVec 8) :
    affineLinByte (a ^^^ b) = affineLinByte a ^^^ affineLinByte b := by
  apply bitVecZMod8Equiv.injective
  simp only [bitVecZMod8Equiv_affineLinByte, bitVecZMod8Equiv_xor, Matrix.mulVec_add]

/-- `affineLinByteInv` preserves bitwise XOR (`𝔽₂`-linearity). -/
theorem affineLinByteInv_xor (a b : BitVec 8) :
    affineLinByteInv (a ^^^ b) = affineLinByteInv a ^^^ affineLinByteInv b := by
  apply bitVecZMod8Equiv.injective
  simp only [bitVecZMod8Equiv_affineLinByteInv, bitVecZMod8Equiv_xor, Matrix.mulVec_add]

/-- `affineByteInv` is a left inverse of `affineByte`. -/
theorem affineByteInv_affineByte (x : BitVec 8) : affineByteInv (affineByte x) = x := by
  unfold affineByteInv affineByte
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  apply bitVecZMod8Equiv.injective
  simp only [bitVecZMod8Equiv_affineLinByteInv, bitVecZMod8Equiv_affineLinByte,
    Matrix.mulVec_mulVec, aesAffineMatrixInv_mul, Matrix.one_mulVec]

/-- `affineByteInv` is a right inverse of `affineByte`. -/
theorem affineByte_affineByteInv (y : BitVec 8) : affineByte (affineByteInv y) = y := by
  unfold affineByte affineByteInv
  have hlin : affineLinByte (affineLinByteInv (y ^^^ 0x63#8)) = y ^^^ 0x63#8 := by
    apply bitVecZMod8Equiv.injective
    simp only [bitVecZMod8Equiv_affineLinByte, bitVecZMod8Equiv_affineLinByteInv,
      Matrix.mulVec_mulVec, aesAffineMatrix_mul_inv, Matrix.one_mulVec]
  rw [hlin, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- The AES affine transformation `A` is a bijection on `BitVec 8`. -/
theorem affineByte_bijective : Function.Bijective affineByte :=
  Function.bijective_iff_has_inverse.mpr
    ⟨affineByteInv, affineByteInv_affineByte, affineByte_affineByteInv⟩

/-- `affineByte` matches `M · x + c` in `(Fin 8 → ZMod 2)` coordinates (`paper.md`, lines 62–90). -/
theorem bitVecZMod8Equiv_affineByte (x : BitVec 8) :
    bitVecZMod8Equiv (affineByte x) =
      aesAffineMatrix.mulVec (bitVecZMod8Equiv x) + aesAffineConst := by
  unfold affineByte
  rw [bitVecZMod8Equiv_xor, bitVecZMod8Equiv_affineLinByte]
  rfl

/-- The AES affine transformation transported to `GF256AES`. -/
noncomputable def affineAES (x : GF256AES) : GF256AES :=
  byteEquivAES (affineByte (byteEquivAES.symm x))

/-- The inverse AES affine transformation transported to `GF256AES`. -/
noncomputable def affineAESInv (x : GF256AES) : GF256AES :=
  byteEquivAES (affineByteInv (byteEquivAES.symm x))

/-- The AES affine transformation transported to `GF256CuiCao`. -/
noncomputable def affineCuiCao (x : GF256CuiCao) : GF256CuiCao :=
  byteEquivCuiCao (affineByte (byteEquivCuiCao.symm x))

/-- The inverse AES affine transformation transported to `GF256CuiCao`. -/
noncomputable def affineCuiCaoInv (x : GF256CuiCao) : GF256CuiCao :=
  byteEquivCuiCao (affineByteInv (byteEquivCuiCao.symm x))

/-- Semantic decomposition of `affineByte` into its linear part plus `0x63`. -/
theorem affineByte_eq_xor (x : BitVec 8) : affineByte x = affineLinByte x ^^^ 0x63#8 := by
  rfl

/-- Semantic decomposition of `affineByteInv` into `affineLinByteInv` of `y ⊕ 0x63`. -/
theorem affineByteInv_eq_xor (y : BitVec 8) :
    affineByteInv y = affineLinByteInv (y ^^^ 0x63#8) := by
  rfl

/-- `affineAES` acts on `byteEquivAES b` via `affineByte b`. -/
theorem affineAES_byteEquiv (b : BitVec 8) :
    affineAES (byteEquivAES b) = byteEquivAES (affineByte b) := by
  simp [affineAES]

/-- `affineCuiCao` acts on `byteEquivCuiCao b` via `affineByte b`. -/
theorem affineCuiCao_byteEquiv (b : BitVec 8) :
    affineCuiCao (byteEquivCuiCao b) = byteEquivCuiCao (affineByte b) := by
  simp [affineCuiCao]

/-- `affineCuiCaoInv` acts on `byteEquivCuiCao b` via `affineByteInv b`. -/
theorem affineCuiCaoInv_byteEquiv (b : BitVec 8) :
    affineCuiCaoInv (byteEquivCuiCao b) = byteEquivCuiCao (affineByteInv b) := by
  simp [affineCuiCaoInv]

/-- `affineAESInv` is a left inverse of `affineAES`. -/
theorem affineAESInv_affineAES (x : GF256AES) : affineAESInv (affineAES x) = x := by
  simp [affineAESInv, affineAES, affineByteInv_affineByte]

/-- `affineAESInv` is a right inverse of `affineAES`. -/
theorem affineAES_affineAESInv (x : GF256AES) : affineAES (affineAESInv x) = x := by
  simp [affineAESInv, affineAES, affineByte_affineByteInv]

/-- `affineCuiCaoInv` is a left inverse of `affineCuiCao`. -/
theorem affineCuiCaoInv_affineCuiCao (x : GF256CuiCao) : affineCuiCaoInv (affineCuiCao x) = x := by
  simp [affineCuiCaoInv, affineCuiCao, affineByteInv_affineByte]

/-- `affineCuiCaoInv` is a right inverse of `affineCuiCao`. -/
theorem affineCuiCao_affineCuiCaoInv (x : GF256CuiCao) : affineCuiCao (affineCuiCaoInv x) = x := by
  simp [affineCuiCaoInv, affineCuiCao, affineByte_affineByteInv]

end Papers.arxiv_1709_07620
