module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Thomas Chuna, "Honors Thesis: On the faithfulness of the
Burau representation at roots of unity", arXiv:1712.07527v2 (2018-01-16;
originally submitted 2017-12-20), https://arxiv.org/abs/1712.07527v2. Original
paper copyright (c) 2017 Thomas Chuna, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.KnotTheory.Burau.Basic

/-!
# Burau Representation over Laurent Polynomials and Even Powers of `σ₀ σ₁ σ₀`

This module formalizes Sections 1.2 and 2 of Thomas Chuna's preprint
*Honors Thesis: On the faithfulness of the Burau representation at roots of unity*
(`arXiv:1712.07527v2`, `jams-l-template.tex`).

Building on `TauCeti.BraidGroup` and `TauCeti.KnotTheory.burau`, we instantiate the unreduced
Burau representation over `ℤ[T;T⁻¹]` (`LaurentPolynomial ℤ`), verify the explicit $3 \times 3$
matrix $\zeta = \rho(\sigma_1 \sigma_2 \sigma_1)$ (written `sigma 0 * sigma 1 * sigma 0` in
`0`-indexed `Fin (3 - 1)` notation), define the cyclotomic coefficient polynomials `a_m`
(`burauCoeffPoly m : Polynomial ℤ`), and prove the closed-form matrix formula for all positive
even powers $\zeta^k$.

## Main declarations

- `Papers.arxiv_1712_07527.laurentTUnit`, `Papers.arxiv_1712_07527.burauLaurent`,
  `Papers.arxiv_1712_07527.burauLaurent_sigma`, `Papers.arxiv_1712_07527.evalBurauHom`,
  `Papers.arxiv_1712_07527.evalBurauHom_comp_burauLaurent`: Laurent-polynomial Burau representation
  and scalar specialization to any commutative ring unit `t : Rˣ`.
- `Papers.arxiv_1712_07527.zetaBraid`, `Papers.arxiv_1712_07527.burauZeta`,
  `Papers.arxiv_1712_07527.burauZetaMatrix`, `Papers.arxiv_1712_07527.coe_burauZeta_eq`: explicit
  `3 × 3` Burau matrix of `σ₀ σ₁ σ₀`.
- `Papers.arxiv_1712_07527.burauCoeffPoly`,
  `Papers.arxiv_1712_07527.burauCoeffPoly_mul_cyclotomic_three_zero_mod`,
  `Papers.arxiv_1712_07527.burauCoeffPoly_mul_cyclotomic_three_one_mod`,
  `Papers.arxiv_1712_07527.burauCoeffPoly_mul_cyclotomic_three_two_mod`,
  `Papers.arxiv_1712_07527.burauCoeffPoly_one_mod_three_mul_cyclotomic_three_eq_neg_prod`,
  `Papers.arxiv_1712_07527.burauCoeffPoly_one_mod_three_eq_neg_erase`: cyclotomic polynomials `a_m`
  with divisibility and product identities.
- `Papers.arxiv_1712_07527.burauZetaEvenMatrix`, `Papers.arxiv_1712_07527.coe_burauZeta_pow_two`,
  `Papers.arxiv_1712_07527.coe_burauZeta_pow_even`,
  `Papers.arxiv_1712_07527.coe_burauLaurent_zetaBraid_pow_even`: closed-form even powers `ζ^k`.

## Source correspondence

- `jams-l-template.tex`:
  - Definition 1.1 (braid presentation): `TauCeti.BraidGroup`.
  - Definition 2.1 (Burau representation): `Papers.arxiv_1712_07527.laurentTUnit`,
    `Papers.arxiv_1712_07527.burauLaurent`, `Papers.arxiv_1712_07527.burauLaurent_sigma`,
    `Papers.arxiv_1712_07527.burauLaurent_sigma_apply`, `Papers.arxiv_1712_07527.evalBurauHom`,
    `Papers.arxiv_1712_07527.evalBurauHom_comp_burauLaurent`.
  - Equation (2.1): `Papers.arxiv_1712_07527.zetaBraid`, `Papers.arxiv_1712_07527.burauZeta`,
    `Papers.arxiv_1712_07527.burauZetaMatrix`, `Papers.arxiv_1712_07527.coe_burauZeta_eq`,
    `Papers.arxiv_1712_07527.coe_burauLaurent_zetaBraid`.
  - Equation (2.3): `Papers.arxiv_1712_07527.burauCoeffPoly`,
    `Papers.arxiv_1712_07527.burauCoeffPoly_mul_cyclotomic_three_zero_mod`,
    `Papers.arxiv_1712_07527.burauCoeffPoly_mul_cyclotomic_three_one_mod`,
    `Papers.arxiv_1712_07527.burauCoeffPoly_one_mod_three_mul_cyclotomic_three_eq_neg_prod`,
    `Papers.arxiv_1712_07527.burauCoeffPoly_one_mod_three_eq_neg_erase`,
    `Papers.arxiv_1712_07527.burauCoeffPoly_mul_cyclotomic_three_two_mod`.
  - Lemma 2.1 / Equation (2.2): `Papers.arxiv_1712_07527.burauZetaEvenMatrix`,
    `Papers.arxiv_1712_07527.coe_burauZeta_pow_two`,
    `Papers.arxiv_1712_07527.coe_burauZeta_pow_even`,
    `Papers.arxiv_1712_07527.coe_burauLaurent_zetaBraid_pow_even`.
-/

public section

open Matrix Polynomial TauCeti TauCeti.KnotTheory
open scoped LaurentPolynomial

namespace Papers.arxiv_1712_07527

/-! ### 1. The Burau Representation over `ℤ[t, t⁻¹]` -/

section BurauLaurent

/-- The distinguished unit `t = T 1` in the integer Laurent polynomial ring `ℤ[T;T⁻¹]`. -/
@[expose] noncomputable def laurentTUnit : (ℤ[T;T⁻¹])ˣ :=
  (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit

/-- Defining equation for `laurentTUnit`. -/
theorem laurentTUnit_def : laurentTUnit = (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit :=
  rfl

/-- Coercing `laurentTUnit` to `ℤ[T;T⁻¹]` recovers `LaurentPolynomial.T 1`. -/
@[simp, grind =]
theorem coe_laurentTUnit : (laurentTUnit : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 :=
  (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit_spec

/-- The inverse of `laurentTUnit` coerces to `LaurentPolynomial.T (-1)`. -/
@[simp, grind =]
theorem coe_laurentTUnit_inv : ((laurentTUnit⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) =
    LaurentPolynomial.T (-1) := by
  have hmul : laurentTUnit * (LaurentPolynomial.isUnit_T (R := ℤ) (-1)).unit = 1 := by
    apply Units.ext
    rw [Units.val_mul, coe_laurentTUnit, (LaurentPolynomial.isUnit_T (R := ℤ) (-1)).unit_spec,
      ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, Units.val_one]
  rw [inv_eq_of_mul_eq_one_right hmul, (LaurentPolynomial.isUnit_T (R := ℤ) (-1)).unit_spec]

/-- The unreduced Burau representation `ρ : B_n →* GL_n(ℤ[t, t⁻¹])`. -/
@[expose] noncomputable def burauLaurent (n : ℕ) : BraidGroup n →* GL (Fin n) (ℤ[T;T⁻¹]) :=
  burau n laurentTUnit

/-- Defining equation for `burauLaurent`. -/
theorem burauLaurent_def (n : ℕ) : burauLaurent n = burau n laurentTUnit :=
  rfl

/-- Evaluation of `burauLaurent` on the elementary Artin generator `σ_i`. -/
@[simp, grind =]
theorem burauLaurent_sigma (n : ℕ) (i : Fin (n - 1)) :
    burauLaurent n (BraidGroup.sigma i) = burauGL laurentTUnit i :=
  burau_sigma laurentTUnit i

/-- Entrywise block formula for `burauLaurent n (BraidGroup.sigma i)`: `I_i ⊕ !![1-t, t; 1, 0]
⊕ I_{n-i-2}` in `0`-indexed coordinates. -/
theorem burauLaurent_sigma_apply {n : ℕ} (i : Fin (n - 1)) (a b : Fin n) :
    (burauLaurent n (BraidGroup.sigma i) : Matrix (Fin n) (Fin n) (ℤ[T;T⁻¹])) a b =
      if a = BraidGroup.strand i ∧ b = BraidGroup.strand i then 1 - LaurentPolynomial.T 1
      else if a = BraidGroup.strand i ∧ b = BraidGroup.strandSucc i then LaurentPolynomial.T 1
      else if a = BraidGroup.strandSucc i ∧ b = BraidGroup.strand i then 1
      else if a = BraidGroup.strandSucc i ∧ b = BraidGroup.strandSucc i then 0
      else if a = b then 1 else 0 := by
  rw [burauLaurent_sigma, coe_burauGL, coe_laurentTUnit]
  have hne := BraidGroup.strand_ne_strandSucc i
  rcases eq_or_ne a (BraidGroup.strand i) with rfl | ha1
  · rcases eq_or_ne b (BraidGroup.strand i) with rfl | hb1
    · simp
    · rcases eq_or_ne b (BraidGroup.strandSucc i) with rfl | hb2
      · simp [hne.symm]
      · simp [burauMatrix_apply, burauCol_apply, burauRow_apply, hne, hb1, hb2]
  · rcases eq_or_ne a (BraidGroup.strandSucc i) with rfl | ha2
    · rcases eq_or_ne b (BraidGroup.strand i) with rfl | hb1
      · simp [hne.symm]
      · rcases eq_or_ne b (BraidGroup.strandSucc i) with rfl | hb2
        · simp [hne.symm]
        · simp [burauMatrix_apply, burauCol_apply, burauRow_apply, hne.symm, hb1, hb2]
    · simp [burauMatrix_apply_of_ne _ i ha1 ha2, ha1, ha2]

/-- Specialization map `GL_n(ℤ[t, t⁻¹]) →* GL_n(R)` evaluating `t` at `t₀ : Rˣ`. -/
@[expose] noncomputable def evalBurauHom {R : Type*} [CommRing R] (n : ℕ) (t₀ : Rˣ) :
    GL (Fin n) (ℤ[T;T⁻¹]) →* GL (Fin n) R :=
  Matrix.GeneralLinearGroup.map (LaurentPolynomial.eval₂ (Int.castRingHom R) t₀)

/-- Defining equation for `evalBurauHom`. -/
theorem evalBurauHom_def {R : Type*} [CommRing R] (n : ℕ) (t₀ : Rˣ) :
    evalBurauHom n t₀ =
      Matrix.GeneralLinearGroup.map (LaurentPolynomial.eval₂ (Int.castRingHom R) t₀) :=
  rfl

/-- Evaluating `burauLaurent n` at a unit `t₀ : Rˣ` recovers `burau n t₀`. -/
@[simp, grind =]
theorem evalBurauHom_comp_burauLaurent {R : Type*} [CommRing R] (n : ℕ) (t₀ : Rˣ) :
    (evalBurauHom n t₀).comp (burauLaurent n) = burau n t₀ := by
  refine BraidGroup.hom_ext fun i ↦ Units.ext ?_
  ext a b
  simp only [MonoidHom.comp_apply, evalBurauHom_def, Matrix.GeneralLinearGroup.val_map_apply,
    burauLaurent_sigma, coe_burauGL, burau_sigma, Matrix.map_apply, burauMatrix_apply,
    burauCol_apply, burauRow_apply, coe_laurentTUnit, map_sub, map_mul]
  split_ifs <;> simp

/-- Applied evaluation identity: `evalBurauHom n t₀ (burauLaurent n b) = burau n t₀ b`. -/
@[simp, grind =]
theorem evalBurauHom_burauLaurent {R : Type*} [CommRing R] (n : ℕ) (t₀ : Rˣ) (b : BraidGroup n) :
    evalBurauHom n t₀ (burauLaurent n b) = burau n t₀ b :=
  DFunLike.congr_fun (evalBurauHom_comp_burauLaurent n t₀) b

end BurauLaurent

/-! ### 2. Matrix of `σ₀ σ₁ σ₀` in `B_3` -/

section ZetaMatrix

/-- The braid element `σ₁ σ₂ σ₁` (`sigma 0 * sigma 1 * sigma 0`) in `B_3`. -/
@[expose] def zetaBraid : BraidGroup 3 :=
  BraidGroup.sigma 0 * BraidGroup.sigma 1 * BraidGroup.sigma 0

/-- Defining equation for `zetaBraid`. -/
theorem zetaBraid_def :
    zetaBraid = BraidGroup.sigma 0 * BraidGroup.sigma 1 * BraidGroup.sigma 0 :=
  rfl

/-- The image `ζ = ρ(σ₁ σ₂ σ₁)` in `GL_3(R)` at parameter `t : Rˣ`. -/
@[expose] def burauZeta {R : Type*} [CommRing R] (t : Rˣ) : GL (Fin 3) R :=
  burau 3 t zetaBraid

/-- Defining equation for `burauZeta`. -/
theorem burauZeta_def {R : Type*} [CommRing R] (t : Rˣ) :
    burauZeta t = burau 3 t zetaBraid :=
  rfl

/-- Over `ℤ[T;T⁻¹]`, `burauZeta laurentTUnit` equals `burauLaurent 3 zetaBraid`. -/
@[simp, grind =]
theorem burauZeta_laurentTUnit :
    burauZeta laurentTUnit = burauLaurent 3 zetaBraid :=
  rfl

/-- Evaluating `burauZeta` at `t₀ : Rˣ` agrees with `evalBurauHom 3 t₀ (burauLaurent 3 zetaBraid)`.
-/
theorem evalBurauHom_burauZeta {R : Type*} [CommRing R] (t₀ : Rˣ) :
    evalBurauHom 3 t₀ (burauLaurent 3 zetaBraid) = burauZeta t₀ :=
  evalBurauHom_burauLaurent 3 t₀ zetaBraid

/-- Explicit `3 × 3` matrix form of `ζ` over any commutative ring `R` at `t : R`. -/
@[expose] def burauZetaMatrix {R : Type*} [CommRing R] (t : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 - t
    | 0, 1 => (1 - t) * t
    | 0, 2 => t ^ 2
    | 1, 0 => 1 - t
    | 1, 1 => t
    | 1, 2 => 0
    | 2, 0 => 1
    | 2, 1 => 0
    | 2, 2 => 0

/-- Defining equation for `burauZetaMatrix`. -/
theorem burauZetaMatrix_def {R : Type*} [CommRing R] (t : R) :
    burauZetaMatrix t = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 - t
      | 0, 1 => (1 - t) * t
      | 0, 2 => t ^ 2
      | 1, 0 => 1 - t
      | 1, 1 => t
      | 1, 2 => 0
      | 2, 0 => 1
      | 2, 1 => 0
      | 2, 2 => 0 :=
  rfl

@[simp] theorem burauZetaMatrix_00 {R : Type*} [CommRing R] (t : R) :
    burauZetaMatrix t 0 0 = 1 - t := rfl
@[simp] theorem burauZetaMatrix_01 {R : Type*} [CommRing R] (t : R) :
    burauZetaMatrix t 0 1 = (1 - t) * t := rfl
@[simp] theorem burauZetaMatrix_02 {R : Type*} [CommRing R] (t : R) :
    burauZetaMatrix t 0 2 = t ^ 2 := rfl
@[simp] theorem burauZetaMatrix_10 {R : Type*} [CommRing R] (t : R) :
    burauZetaMatrix t 1 0 = 1 - t := rfl
@[simp] theorem burauZetaMatrix_11 {R : Type*} [CommRing R] (t : R) :
    burauZetaMatrix t 1 1 = t := rfl
@[simp] theorem burauZetaMatrix_12 {R : Type*} [CommRing R] (t : R) :
    burauZetaMatrix t 1 2 = 0 := rfl
@[simp] theorem burauZetaMatrix_20 {R : Type*} [CommRing R] (t : R) :
    burauZetaMatrix t 2 0 = 1 := rfl
@[simp] theorem burauZetaMatrix_21 {R : Type*} [CommRing R] (t : R) :
    burauZetaMatrix t 2 1 = 0 := rfl
@[simp] theorem burauZetaMatrix_22 {R : Type*} [CommRing R] (t : R) :
    burauZetaMatrix t 2 2 = 0 := rfl

/-- Mapping `burauZetaMatrix` along a ring homomorphism evaluates `t` in the target ring. -/
@[simp, grind =]
theorem map_burauZetaMatrix {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (t : R) :
    (burauZetaMatrix t).map φ = burauZetaMatrix (φ t) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [burauZetaMatrix]

/-- The underlying `3 × 3` matrix of `burauZeta t` equals `burauZetaMatrix (t : R)`. -/
@[simp, grind =]
theorem coe_burauZeta_eq {R : Type*} [CommRing R] (t : Rˣ) :
    (burauZeta t : Matrix (Fin 3) (Fin 3) R) = burauZetaMatrix (t : R) := by
  rw [burauZeta_def, zetaBraid_def, map_mul, map_mul, Units.val_mul, Units.val_mul,
    burau_sigma, burau_sigma, coe_burauGL, coe_burauGL]
  have hs00 : BraidGroup.strand (n := 3) (0 : Fin (3 - 1)) = 0 := Fin.ext (by simp)
  have hs01 : BraidGroup.strandSucc (n := 3) (0 : Fin (3 - 1)) = 1 := Fin.ext (by simp)
  have hs10 : BraidGroup.strand (n := 3) (1 : Fin (3 - 1)) = 1 := Fin.ext (by simp)
  have hs11 : BraidGroup.strandSucc (n := 3) (1 : Fin (3 - 1)) = 2 := Fin.ext (by simp)
  have hs0 : ∀ a b : Fin 3, burauMatrix (n := 3) (R := R) (t : R) 0 a b =
      match a, b with
      | 0, 0 => 1 - (t : R)
      | 0, 1 => (t : R)
      | 1, 0 => 1
      | 2, 2 => 1
      | _, _ => 0 := by
    intro a b
    fin_cases a <;> fin_cases b
    · simpa [hs00] using
        burauMatrix_apply_strand_strand (n := 3) (R := R) (t : R) (0 : Fin (3 - 1))
    · simpa [hs00, hs01] using
        burauMatrix_apply_strand_strandSucc (n := 3) (R := R) (t : R) (0 : Fin (3 - 1))
    · rw [burauMatrix_apply, burauCol_apply, burauRow_apply, hs00, hs01]
      simp
    · simpa [hs00, hs01] using
        burauMatrix_apply_strandSucc_strand (n := 3) (R := R) (t : R) (0 : Fin (3 - 1))
    · simpa [hs01] using
        burauMatrix_apply_strandSucc_strandSucc (n := 3) (R := R) (t : R) (0 : Fin (3 - 1))
    · rw [burauMatrix_apply, burauCol_apply, burauRow_apply, hs00, hs01]
      simp
    · exact burauMatrix_apply_of_ne (n := 3) (R := R) (t : R) (0 : Fin (3 - 1))
        (by rw [hs00]; decide) (by rw [hs01]; decide) 0
    · exact burauMatrix_apply_of_ne (n := 3) (R := R) (t : R) (0 : Fin (3 - 1))
        (by rw [hs00]; decide) (by rw [hs01]; decide) 1
    · exact burauMatrix_apply_of_ne (n := 3) (R := R) (t : R) (0 : Fin (3 - 1))
        (by rw [hs00]; decide) (by rw [hs01]; decide) 2
  have hs1 : ∀ a b : Fin 3, burauMatrix (n := 3) (R := R) (t : R) 1 a b =
      match a, b with
      | 0, 0 => 1
      | 1, 1 => 1 - (t : R)
      | 1, 2 => (t : R)
      | 2, 1 => 1
      | _, _ => 0 := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact burauMatrix_apply_of_ne (n := 3) (R := R) (t : R) (1 : Fin (3 - 1))
        (by rw [hs10]; decide) (by rw [hs11]; decide) 0
    · exact burauMatrix_apply_of_ne (n := 3) (R := R) (t : R) (1 : Fin (3 - 1))
        (by rw [hs10]; decide) (by rw [hs11]; decide) 1
    · exact burauMatrix_apply_of_ne (n := 3) (R := R) (t : R) (1 : Fin (3 - 1))
        (by rw [hs10]; decide) (by rw [hs11]; decide) 2
    · rw [burauMatrix_apply, burauCol_apply, burauRow_apply, hs10, hs11]
      simp
    · simpa [hs10] using
        burauMatrix_apply_strand_strand (n := 3) (R := R) (t : R) (1 : Fin (3 - 1))
    · simpa [hs10, hs11] using
        burauMatrix_apply_strand_strandSucc (n := 3) (R := R) (t : R) (1 : Fin (3 - 1))
    · rw [burauMatrix_apply, burauCol_apply, burauRow_apply, hs10, hs11]
      simp
    · simpa [hs10, hs11] using
        burauMatrix_apply_strandSucc_strand (n := 3) (R := R) (t : R) (1 : Fin (3 - 1))
    · simpa [hs11] using
        burauMatrix_apply_strandSucc_strandSucc (n := 3) (R := R) (t : R) (1 : Fin (3 - 1))
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [hs0, hs1] <;> ring

/-- Over `ℤ[T;T⁻¹]`, `burauLaurent 3 zetaBraid` equals `burauZetaMatrix (LaurentPolynomial.T 1)`.
-/
@[simp, grind =]
theorem coe_burauLaurent_zetaBraid :
    (burauLaurent 3 zetaBraid : Matrix (Fin 3) (Fin 3) (ℤ[T;T⁻¹])) =
      burauZetaMatrix (LaurentPolynomial.T 1) := by
  rw [← burauZeta_laurentTUnit, coe_burauZeta_eq, coe_laurentTUnit]

end ZetaMatrix

/-! ### 3. Cyclotomic Coefficient Polynomials `a_m` -/

section CyclotomicCoefficients

private lemma cyclotomic_three_dvd_X_pow_three_mul_sub_one (q : ℕ) :
    Polynomial.cyclotomic 3 ℤ ∣ Polynomial.X ^ (3 * q) - 1 := by
  have hdvd3 : Polynomial.cyclotomic 3 ℤ ∣ Polynomial.X ^ 3 - 1 :=
    Polynomial.cyclotomic.dvd_X_pow_sub_one 3 ℤ
  have hpow : Polynomial.X ^ 3 - (1 : ℤ[X]) ∣ Polynomial.X ^ (3 * q) - 1 := by
    rw [pow_mul]
    simpa only [one_pow] using sub_dvd_pow_sub_pow (Polynomial.X ^ 3 : ℤ[X]) 1 q
  exact hdvd3.trans hpow

/-- When `m % 3 = 0`, `Polynomial.cyclotomic 3 ℤ` divides `1 + X ^ (m + 1) + X ^ (m + 2)`. -/
theorem cyclotomic_three_dvd_case_zero {m : ℕ} (hm : m % 3 = 0) :
    Polynomial.cyclotomic 3 ℤ ∣
      1 + Polynomial.X ^ (m + 1) + Polynomial.X ^ (m + 2) := by
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hm
  subst hq
  have hdecomp :
      (1 : ℤ[X]) + Polynomial.X ^ (3 * q + 1) + Polynomial.X ^ (3 * q + 2) =
        -(Polynomial.X ^ (3 * q) - 1) + Polynomial.X ^ (3 * q) * Polynomial.cyclotomic 3 ℤ := by
    rw [Polynomial.cyclotomic_three]
    ring
  rw [hdecomp]
  exact dvd_add (dvd_neg.mpr (cyclotomic_three_dvd_X_pow_three_mul_sub_one q))
    (dvd_mul_left _ _)

/-- When `m % 3 = 1`, `Polynomial.cyclotomic 3 ℤ` divides `1 - X ^ (m + 2)`. -/
theorem cyclotomic_three_dvd_case_one {m : ℕ} (hm : m % 3 = 1) :
    Polynomial.cyclotomic 3 ℤ ∣ 1 - Polynomial.X ^ (m + 2) := by
  have h3 : 3 ∣ m + 2 := by omega
  obtain ⟨q, hq⟩ := h3
  rw [hq, ← neg_sub (Polynomial.X ^ (3 * q)) 1]
  exact dvd_neg.mpr (cyclotomic_three_dvd_X_pow_three_mul_sub_one q)

/-- When `m % 3 = 2`, `Polynomial.cyclotomic 3 ℤ` divides `1 + X ^ m + X ^ (m + 2)`. -/
theorem cyclotomic_three_dvd_case_two {m : ℕ} (hm : m % 3 = 2) :
    Polynomial.cyclotomic 3 ℤ ∣ 1 + Polynomial.X ^ m + Polynomial.X ^ (m + 2) := by
  have hm2 : m = 3 * (m / 3) + 2 := by omega
  rw [hm2]
  have hdecomp :
      (1 : ℤ[X]) + Polynomial.X ^ (3 * (m / 3) + 2) + Polynomial.X ^ (3 * (m / 3) + 2 + 2) =
        -(Polynomial.X ^ (3 * (m / 3)) - 1) +
          Polynomial.X ^ (3 * (m / 3)) * Polynomial.cyclotomic 3 ℤ *
            (Polynomial.X ^ 2 - Polynomial.X + 1) := by
    rw [Polynomial.cyclotomic_three]
    ring
  rw [hdecomp]
  exact dvd_add (dvd_neg.mpr (cyclotomic_three_dvd_X_pow_three_mul_sub_one (m / 3)))
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

/-- Integer polynomial `a_m ∈ ℤ[X]` obtained by exact monic polynomial division of
`1 + X ^ (m + 1) + X ^ (m + 2)` (`m % 3 = 0`), `1 - X ^ (m + 2)` (`m % 3 = 1`), or
`1 + X ^ m + X ^ (m + 2)` (`m % 3 = 2`) by `Φ₃(X) = X² + X + 1`. -/
@[expose] noncomputable def burauCoeffPoly (m : ℕ) : ℤ[X] :=
  if m % 3 = 0 then
    (1 + Polynomial.X ^ (m + 1) + Polynomial.X ^ (m + 2)) /ₘ Polynomial.cyclotomic 3 ℤ
  else if m % 3 = 1 then
    (1 - Polynomial.X ^ (m + 2)) /ₘ Polynomial.cyclotomic 3 ℤ
  else
    (1 + Polynomial.X ^ m + Polynomial.X ^ (m + 2)) /ₘ Polynomial.cyclotomic 3 ℤ

/-- Defining equation for `burauCoeffPoly`. -/
theorem burauCoeffPoly_def (m : ℕ) :
    burauCoeffPoly m =
      if m % 3 = 0 then
        (1 + Polynomial.X ^ (m + 1) + Polynomial.X ^ (m + 2)) /ₘ Polynomial.cyclotomic 3 ℤ
      else if m % 3 = 1 then
        (1 - Polynomial.X ^ (m + 2)) /ₘ Polynomial.cyclotomic 3 ℤ
      else
        (1 + Polynomial.X ^ m + Polynomial.X ^ (m + 2)) /ₘ Polynomial.cyclotomic 3 ℤ :=
  rfl

private lemma mul_divByMonic_cyclotomic_three {p : ℤ[X]}
    (hp : Polynomial.cyclotomic 3 ℤ ∣ p) :
    (p /ₘ Polynomial.cyclotomic 3 ℤ) * Polynomial.cyclotomic 3 ℤ = p := by
  have hmon : (Polynomial.cyclotomic 3 ℤ).Monic := Polynomial.cyclotomic.monic 3 ℤ
  have hmod : p %ₘ Polynomial.cyclotomic 3 ℤ = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr hp
  have hadd := Polynomial.modByMonic_add_div p (Polynomial.cyclotomic 3 ℤ)
  rw [hmod, zero_add, mul_comm] at hadd
  exact hadd

/-- In the `m ≡ 0 (mod 3)` case, `burauCoeffPoly m * Φ₃ = 1 + X^(m + 1) + X^(m + 2)`. -/
theorem burauCoeffPoly_mul_cyclotomic_three_zero_mod {m : ℕ} (hm : m % 3 = 0) :
    burauCoeffPoly m * Polynomial.cyclotomic 3 ℤ =
      1 + Polynomial.X ^ (m + 1) + Polynomial.X ^ (m + 2) := by
  rw [burauCoeffPoly_def, ite_eq_left hm]
  exact mul_divByMonic_cyclotomic_three (cyclotomic_three_dvd_case_zero hm)

/-- In the `m ≡ 1 (mod 3)` case, `burauCoeffPoly m * Φ₃ = 1 - X^(m + 2)`. -/
theorem burauCoeffPoly_mul_cyclotomic_three_one_mod {m : ℕ} (hm : m % 3 = 1) :
    burauCoeffPoly m * Polynomial.cyclotomic 3 ℤ = 1 - Polynomial.X ^ (m + 2) := by
  rw [burauCoeffPoly_def, ite_eq_right (by omega), ite_eq_left hm]
  exact mul_divByMonic_cyclotomic_three (cyclotomic_three_dvd_case_one hm)

/-- In the `m ≡ 1 (mod 3)` case, `burauCoeffPoly m * Φ₃ = - ∏ d ∈ (m + 2).divisors, Φ_d`. -/
theorem burauCoeffPoly_one_mod_three_mul_cyclotomic_three_eq_neg_prod {m : ℕ} (hm : m % 3 = 1) :
    burauCoeffPoly m * Polynomial.cyclotomic 3 ℤ =
      -∏ d ∈ (m + 2).divisors, Polynomial.cyclotomic d ℤ := by
  rw [burauCoeffPoly_mul_cyclotomic_three_one_mod hm,
    Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < m + 2) ℤ, neg_sub]

/-- In the `m ≡ 1 (mod 3)` case, `burauCoeffPoly m = - ∏ d ∈ (m + 2).divisors.erase 3, Φ_d`. -/
theorem burauCoeffPoly_one_mod_three_eq_neg_erase {m : ℕ} (hm : m % 3 = 1) :
    burauCoeffPoly m = -∏ d ∈ (m + 2).divisors.erase 3, Polynomial.cyclotomic d ℤ := by
  have hne : Polynomial.cyclotomic 3 ℤ ≠ 0 := Polynomial.cyclotomic_ne_zero 3 ℤ
  refine mul_right_cancel₀ hne ?_
  rw [burauCoeffPoly_one_mod_three_mul_cyclotomic_three_eq_neg_prod hm, neg_mul,
    Finset.prod_erase_mul _ _ (Nat.mem_divisors.mpr ⟨by omega, by omega⟩)]

/-- In the `m ≡ 2 (mod 3)` case, `burauCoeffPoly m * Φ₃ = 1 + X^m + X^(m + 2)`. -/
theorem burauCoeffPoly_mul_cyclotomic_three_two_mod {m : ℕ} (hm : m % 3 = 2) :
    burauCoeffPoly m * Polynomial.cyclotomic 3 ℤ =
      1 + Polynomial.X ^ m + Polynomial.X ^ (m + 2) := by
  rw [burauCoeffPoly_def, ite_eq_right (by omega), ite_eq_right (by omega)]
  exact mul_divByMonic_cyclotomic_three (cyclotomic_three_dvd_case_two hm)

@[simp]
theorem burauCoeffPoly_zero : burauCoeffPoly 0 = 1 := by
  refine mul_right_cancel₀ (Polynomial.cyclotomic_ne_zero 3 ℤ) ?_
  rw [burauCoeffPoly_mul_cyclotomic_three_zero_mod rfl, one_mul, Polynomial.cyclotomic_three]
  ring

@[simp]
theorem burauCoeffPoly_one : burauCoeffPoly 1 = 1 - Polynomial.X := by
  refine mul_right_cancel₀ (Polynomial.cyclotomic_ne_zero 3 ℤ) ?_
  rw [burauCoeffPoly_mul_cyclotomic_three_one_mod rfl, Polynomial.cyclotomic_three]
  ring

@[simp]
theorem burauCoeffPoly_two : burauCoeffPoly 2 = 1 - Polynomial.X + Polynomial.X ^ 2 := by
  refine mul_right_cancel₀ (Polynomial.cyclotomic_ne_zero 3 ℤ) ?_
  rw [burauCoeffPoly_mul_cyclotomic_three_two_mod rfl, Polynomial.cyclotomic_three]
  ring

@[simp]
theorem burauCoeffPoly_three : burauCoeffPoly 3 = 1 - Polynomial.X + Polynomial.X ^ 3 := by
  refine mul_right_cancel₀ (Polynomial.cyclotomic_ne_zero 3 ℤ) ?_
  rw [burauCoeffPoly_mul_cyclotomic_three_zero_mod rfl, Polynomial.cyclotomic_three]
  ring

/-- Evaluated `m ≡ 0 (mod 3)` identity in any commutative ring `R`. -/
theorem aeval_burauCoeffPoly_mul_zero_mod {R : Type*} [CommRing R] (t : R) {m : ℕ}
    (hm : m % 3 = 0) :
    Polynomial.aeval t (burauCoeffPoly m) * (1 + t + t ^ 2) = 1 + t ^ (m + 1) + t ^ (m + 2) := by
  have h := congrArg (Polynomial.aeval t) (burauCoeffPoly_mul_cyclotomic_three_zero_mod hm)
  simpa [Polynomial.cyclotomic_three, add_comm, add_left_comm, add_assoc] using h

/-- Evaluated `m ≡ 1 (mod 3)` identity in any commutative ring `R`. -/
theorem aeval_burauCoeffPoly_mul_one_mod {R : Type*} [CommRing R] (t : R) {m : ℕ}
    (hm : m % 3 = 1) :
    Polynomial.aeval t (burauCoeffPoly m) * (1 + t + t ^ 2) = 1 - t ^ (m + 2) := by
  have h := congrArg (Polynomial.aeval t) (burauCoeffPoly_mul_cyclotomic_three_one_mod hm)
  simpa [Polynomial.cyclotomic_three, add_comm, add_left_comm, add_assoc] using h

/-- Evaluated `m ≡ 2 (mod 3)` identity in any commutative ring `R`. -/
theorem aeval_burauCoeffPoly_mul_two_mod {R : Type*} [CommRing R] (t : R) {m : ℕ}
    (hm : m % 3 = 2) :
    Polynomial.aeval t (burauCoeffPoly m) * (1 + t + t ^ 2) = 1 + t ^ m + t ^ (m + 2) := by
  have h := congrArg (Polynomial.aeval t) (burauCoeffPoly_mul_cyclotomic_three_two_mod hm)
  simpa [Polynomial.cyclotomic_three, add_comm, add_left_comm, add_assoc] using h

end CyclotomicCoefficients

/-! ### 4. Even Powers of `ζ` -/

section EvenPowers

/-- Explicit `3 × 3` matrix formula for positive even powers `ζ^k`, evaluated at `t : R`. -/
@[expose] noncomputable def burauZetaEvenMatrix {R : Type*} [CommRing R] (t : R) (k : ℕ) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    let a := fun m ↦ Polynomial.aeval t (burauCoeffPoly m)
    match i, j with
    | 0, 0 => a (3 * k / 2)
    | 0, 1 => t * a (3 * k / 2 - 2)
    | 0, 2 => t ^ 2 * a (3 * k / 2 - 2)
    | 1, 0 => a (3 * k / 2 - 2)
    | 1, 1 => t * a (3 * k / 2 - 1)
    | 1, 2 => t ^ 2 * a (3 * k / 2 - 2)
    | 2, 0 => a (3 * k / 2 - 2)
    | 2, 1 => t * a (3 * k / 2 - 2)
    | 2, 2 => t ^ 2 * a (3 * k / 2 - 3)

/-- Defining equation for `burauZetaEvenMatrix`. -/
theorem burauZetaEvenMatrix_def {R : Type*} [CommRing R] (t : R) (k : ℕ) :
    burauZetaEvenMatrix t k = Matrix.of fun i j ↦
      let a := fun m ↦ Polynomial.aeval t (burauCoeffPoly m)
      match i, j with
      | 0, 0 => a (3 * k / 2)
      | 0, 1 => t * a (3 * k / 2 - 2)
      | 0, 2 => t ^ 2 * a (3 * k / 2 - 2)
      | 1, 0 => a (3 * k / 2 - 2)
      | 1, 1 => t * a (3 * k / 2 - 1)
      | 1, 2 => t ^ 2 * a (3 * k / 2 - 2)
      | 2, 0 => a (3 * k / 2 - 2)
      | 2, 1 => t * a (3 * k / 2 - 2)
      | 2, 2 => t ^ 2 * a (3 * k / 2 - 3) :=
  rfl

@[simp] theorem burauZetaEvenMatrix_00 {R : Type*} [CommRing R] (t : R) (k : ℕ) :
    burauZetaEvenMatrix t k 0 0 = Polynomial.aeval t (burauCoeffPoly (3 * k / 2)) := rfl
@[simp] theorem burauZetaEvenMatrix_01 {R : Type*} [CommRing R] (t : R) (k : ℕ) :
    burauZetaEvenMatrix t k 0 1 = t * Polynomial.aeval t (burauCoeffPoly (3 * k / 2 - 2)) := rfl
@[simp] theorem burauZetaEvenMatrix_02 {R : Type*} [CommRing R] (t : R) (k : ℕ) :
    burauZetaEvenMatrix t k 0 2 = t ^ 2 * Polynomial.aeval t (burauCoeffPoly (3 * k / 2 - 2)) := rfl
@[simp] theorem burauZetaEvenMatrix_10 {R : Type*} [CommRing R] (t : R) (k : ℕ) :
    burauZetaEvenMatrix t k 1 0 = Polynomial.aeval t (burauCoeffPoly (3 * k / 2 - 2)) := rfl
@[simp] theorem burauZetaEvenMatrix_11 {R : Type*} [CommRing R] (t : R) (k : ℕ) :
    burauZetaEvenMatrix t k 1 1 = t * Polynomial.aeval t (burauCoeffPoly (3 * k / 2 - 1)) := rfl
@[simp] theorem burauZetaEvenMatrix_12 {R : Type*} [CommRing R] (t : R) (k : ℕ) :
    burauZetaEvenMatrix t k 1 2 = t ^ 2 * Polynomial.aeval t (burauCoeffPoly (3 * k / 2 - 2)) := rfl
@[simp] theorem burauZetaEvenMatrix_20 {R : Type*} [CommRing R] (t : R) (k : ℕ) :
    burauZetaEvenMatrix t k 2 0 = Polynomial.aeval t (burauCoeffPoly (3 * k / 2 - 2)) := rfl
@[simp] theorem burauZetaEvenMatrix_21 {R : Type*} [CommRing R] (t : R) (k : ℕ) :
    burauZetaEvenMatrix t k 2 1 = t * Polynomial.aeval t (burauCoeffPoly (3 * k / 2 - 2)) := rfl
@[simp] theorem burauZetaEvenMatrix_22 {R : Type*} [CommRing R] (t : R) (k : ℕ) :
    burauZetaEvenMatrix t k 2 2 = t ^ 2 * Polynomial.aeval t (burauCoeffPoly (3 * k / 2 - 3)) := rfl

private lemma map_aeval_int_poly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (t : R)
    (p : ℤ[X]) : φ (Polynomial.aeval t p) = Polynomial.aeval (φ t) p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

/-- Mapping `burauZetaEvenMatrix` along a ring homomorphism evaluates `t` in the target ring. -/
@[simp, grind =]
theorem map_burauZetaEvenMatrix {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (t : R)
    (k : ℕ) : (burauZetaEvenMatrix t k).map φ = burauZetaEvenMatrix (φ t) k := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [burauZetaEvenMatrix, map_mul, map_pow, map_aeval_int_poly]

private lemma burauZetaMatrix_sq_eq_even_two :
    burauZetaMatrix (Polynomial.X : ℤ[X]) ^ 2 = burauZetaEvenMatrix (Polynomial.X : ℤ[X]) 2 := by
  rw [sq]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [burauZetaMatrix, burauZetaEvenMatrix] <;> ring

private lemma aeval_X_self_int {inst : Algebra ℤ ℤ[X]} (p : ℤ[X]) :
    @Polynomial.aeval ℤ ℤ[X] _ _ inst (Polynomial.X : ℤ[X]) p = p := by
  rw [Polynomial.aeval_def, RingHom.ext_int (@algebraMap ℤ ℤ[X] _ _ inst) Polynomial.C]
  simp

private lemma burauZetaEvenMatrix_mul_two_poly (m : ℕ) (hm : 1 ≤ m) :
    burauZetaEvenMatrix (Polynomial.X : ℤ[X]) (2 * m) *
        burauZetaEvenMatrix (Polynomial.X : ℤ[X]) 2 =
      burauZetaEvenMatrix (Polynomial.X : ℤ[X]) (2 * (m + 1)) := by
  have hk1 : 3 * (2 * m) / 2 = 3 * m := by omega
  have hk2 : 3 * (2 * (m + 1)) / 2 = 3 * m + 3 := by omega
  have hc0 : (3 * m) % 3 = 0 := by omega
  have hc1 : (3 * m - 2) % 3 = 1 := by omega
  have hc2 : (3 * m - 1) % 3 = 2 := by omega
  have hc3 : (3 * m - 3) % 3 = 0 := by omega
  have hn0 : (3 * m + 3) % 3 = 0 := by omega
  have hn1 : (3 * m + 1) % 3 = 1 := by omega
  have hn2 : (3 * m + 2) % 3 = 2 := by omega
  have hΦ : Polynomial.cyclotomic 3 ℤ ≠ 0 := Polynomial.cyclotomic_ne_zero 3 ℤ
  have hL0 := burauCoeffPoly_mul_cyclotomic_three_zero_mod hc0
  have hL1 := burauCoeffPoly_mul_cyclotomic_three_one_mod hc1
  have hL2 := burauCoeffPoly_mul_cyclotomic_three_two_mod hc2
  have hL3 := burauCoeffPoly_mul_cyclotomic_three_zero_mod hc3
  have hR0 := burauCoeffPoly_mul_cyclotomic_three_zero_mod hn0
  have hR1 := burauCoeffPoly_mul_cyclotomic_three_one_mod hn1
  have hR2 := burauCoeffPoly_mul_cyclotomic_three_two_mod hn2
  have hexp1 : 3 * m - 2 + 2 = 3 * m := by omega
  have hexp2 : 3 * m - 1 + 2 = 3 * m + 1 := by omega
  have hexp3 : 3 * m - 3 + 1 = 3 * m - 2 := by omega
  have hexp4 : 3 * m - 3 + 2 = 3 * m - 1 := by omega
  rw [hexp1] at hL1
  rw [hexp2] at hL2
  rw [hexp3, hexp4] at hL3
  have hL2X : burauCoeffPoly (3 * m - 1) * Polynomial.cyclotomic 3 ℤ * Polynomial.X =
      Polynomial.X + Polynomial.X ^ (3 * m) + Polynomial.X ^ (3 * m + 2) := by
    have h1 : (Polynomial.X : ℤ[X]) ^ (3 * m - 1) * Polynomial.X = Polynomial.X ^ (3 * m) := by
      rw [← pow_succ, show 3 * m - 1 + 1 = 3 * m by omega]
    calc
      burauCoeffPoly (3 * m - 1) * Polynomial.cyclotomic 3 ℤ * Polynomial.X
        = (1 + Polynomial.X ^ (3 * m - 1) + Polynomial.X ^ (3 * m + 1)) * Polynomial.X := by
          rw [hL2]
      _ = Polynomial.X + Polynomial.X ^ (3 * m - 1) * Polynomial.X +
            Polynomial.X ^ (3 * m + 1) * Polynomial.X := by ring
      _ = Polynomial.X + Polynomial.X ^ (3 * m) + Polynomial.X ^ (3 * m + 2) := by
          rw [h1, ← pow_succ]
  have hL3X2 : burauCoeffPoly (3 * m - 3) * Polynomial.cyclotomic 3 ℤ * Polynomial.X ^ 2 =
      Polynomial.X ^ 2 + Polynomial.X ^ (3 * m) + Polynomial.X ^ (3 * m + 1) := by
    have h1 : (Polynomial.X : ℤ[X]) ^ (3 * m - 2) * Polynomial.X ^ 2 = Polynomial.X ^ (3 * m) := by
      rw [← pow_add, hexp1]
    have h2 : (Polynomial.X : ℤ[X]) ^ (3 * m - 1) * Polynomial.X ^ 2 =
        Polynomial.X ^ (3 * m + 1) := by
      rw [← pow_add, hexp2]
    calc
      burauCoeffPoly (3 * m - 3) * Polynomial.cyclotomic 3 ℤ * Polynomial.X ^ 2
        = (1 + Polynomial.X ^ (3 * m - 2) + Polynomial.X ^ (3 * m - 1)) * Polynomial.X ^ 2 := by
          rw [hL3]
      _ = Polynomial.X ^ 2 + Polynomial.X ^ (3 * m - 2) * Polynomial.X ^ 2 +
            Polynomial.X ^ (3 * m - 1) * Polynomial.X ^ 2 := by ring
      _ = Polynomial.X ^ 2 + Polynomial.X ^ (3 * m) + Polynomial.X ^ (3 * m + 1) := by
          rw [h1, h2]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  refine mul_right_cancel₀ hΦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [burauZetaEvenMatrix, Matrix.of_apply, hk1, hk2, show 3 * 2 / 2 = 3 by decide,
      show 3 - 2 = 1 by decide, show 3 - 1 = 2 by decide, show 3 - 3 = 0 by decide,
      show 3 * m + 3 - 2 = 3 * m + 1 by omega, show 3 * m + 3 - 1 = 3 * m + 2 by omega,
      show 3 * m + 3 - 3 = 3 * m by omega, aeval_X_self_int, burauCoeffPoly_zero,
      burauCoeffPoly_one, burauCoeffPoly_two, burauCoeffPoly_three]
  · linear_combination (1 - X + X ^ 3) * hL0 + (X * (1 - X) + X ^ 2 * (1 - X)) * hL1 - hR0
  · linear_combination X * (1 - X) * hL0 +
      X * (X * (1 - X + X ^ 2) + X ^ 2 * (1 - X)) * hL1 - X * hR1
  · linear_combination X ^ 2 * (1 - X) * hL0 + X ^ 2 * (X * (1 - X) + X ^ 2) * hL1 - X ^ 2 * hR1
  · linear_combination ((1 - X + X ^ 3) + X ^ 2 * (1 - X)) * hL1 + (1 - X) * hL2X - hR1
  · linear_combination X * ((1 - X) + X ^ 2 * (1 - X)) * hL1 +
      X * (1 - X + X ^ 2) * hL2X - X * hR2
  · linear_combination X ^ 2 * ((1 - X) + X ^ 2) * hL1 + X ^ 2 * (1 - X) * hL2X - X ^ 2 * hR1
  · linear_combination ((1 - X + X ^ 3) + X * (1 - X)) * hL1 + (1 - X) * hL3X2 - hR1
  · linear_combination X * ((1 - X) + X * (1 - X + X ^ 2)) * hL1 + X * (1 - X) * hL3X2 - X * hR1
  · linear_combination X ^ 2 * ((1 - X) + X * (1 - X)) * hL1 + X ^ 2 * hL3X2 - X ^ 2 * hL0

private lemma burauZetaMatrix_pow_two_mul_poly (m : ℕ) (hm : 1 ≤ m) :
    burauZetaMatrix (Polynomial.X : ℤ[X]) ^ (2 * m) =
      burauZetaEvenMatrix (Polynomial.X : ℤ[X]) (2 * m) := by
  induction m with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => simpa using burauZetaMatrix_sq_eq_even_two
    | succ s =>
      have hr : 1 ≤ s + 1 := Nat.succ_pos s
      rw [show 2 * (s + 1 + 1) = 2 * (s + 1) + 2 by ring, pow_add, ih hr,
        burauZetaMatrix_sq_eq_even_two]
      simpa only [mul_add, mul_one] using burauZetaEvenMatrix_mul_two_poly (s + 1) hr

private lemma burauZetaMatrix_pow_even_poly (k : ℕ) (hk_pos : 0 < k) (hk_even : Even k) :
    burauZetaMatrix (Polynomial.X : ℤ[X]) ^ k = burauZetaEvenMatrix (Polynomial.X : ℤ[X]) k := by
  obtain ⟨m, rfl⟩ := hk_even
  rw [← two_mul]
  exact burauZetaMatrix_pow_two_mul_poly m (by omega)

/-- Base case `k = 2` of the even-power matrix formula for `ζ^k` over any commutative ring `R`.
-/
theorem coe_burauZeta_pow_two {R : Type*} [CommRing R] (t : Rˣ) :
    ((burauZeta t ^ 2 : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      burauZetaEvenMatrix (t : R) 2 := by
  have hmap := congrArg (Matrix.map · (Polynomial.aeval (t : R)).toRingHom)
    burauZetaMatrix_sq_eq_even_two
  rw [Matrix.map_pow, map_burauZetaMatrix, map_burauZetaEvenMatrix] at hmap
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X,
    Units.val_pow_eq_pow_val, coe_burauZeta_eq] using hmap

/-- For every positive even `k : ℕ`, the matrix of `burauZeta t ^ k` equals
`burauZetaEvenMatrix (t : R) k`. -/
theorem coe_burauZeta_pow_even {R : Type*} [CommRing R] (t : Rˣ) {k : ℕ}
    (hk_pos : 0 < k) (hk_even : Even k) :
    ((burauZeta t ^ k : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      burauZetaEvenMatrix (t : R) k := by
  have hmap := congrArg (Matrix.map · (Polynomial.aeval (t : R)).toRingHom)
    (burauZetaMatrix_pow_even_poly k hk_pos hk_even)
  rw [Matrix.map_pow, map_burauZetaMatrix, map_burauZetaEvenMatrix] at hmap
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X,
    Units.val_pow_eq_pow_val, coe_burauZeta_eq] using hmap

/-- Even-power matrix formula for `burauLaurent 3 (zetaBraid ^ k)` over `ℤ[T;T⁻¹]`. -/
theorem coe_burauLaurent_zetaBraid_pow_even {k : ℕ} (hk_pos : 0 < k) (hk_even : Even k) :
    (burauLaurent 3 (zetaBraid ^ k) : Matrix (Fin 3) (Fin 3) (ℤ[T;T⁻¹])) =
      burauZetaEvenMatrix (LaurentPolynomial.T 1) k := by
  rw [map_pow, ← burauZeta_laurentTUnit, coe_burauZeta_pow_even laurentTUnit hk_pos hk_even,
    coe_laurentTUnit]

end EvenPowers

end Papers.arxiv_1712_07527
