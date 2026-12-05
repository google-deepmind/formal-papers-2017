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

public import Papers.arxiv_1712_02081.ReciprocalPoly
public import Mathlib.FieldTheory.Separable

/-!
# Polynomial Component Maps and Hensel Lifting over $\mathbb{F}_{2^m} + u\mathbb{F}_{2^m}$

Algebraic decomposition of polynomials over `DualNumber F` into `(fstPoly, sndPoly)` over `F`,
separability of `X ^ n - 1` for odd `n` in characteristic `2`, coprimality lifting, and unique
monic Hensel lifting of coprime factorizations for Section 6 of `arXiv:1712.02081v2`:

1. Component projections `fstPoly`, `sndPoly`, and embedding `inlPoly` with `poly_decomp_dual`:
   `p = inlPoly (fstPoly p) + C DualNumber.eps * inlPoly (sndPoly p)`.
2. Monicity and degree preservation under `fstPoly`, coprimality lifting `isCoprime_of_fstPoly`,
   and Hensel uniqueness `hensel_unique_monic_factor`.
3. Separability `separable_X_pow_sub_one_of_odd` for odd `n` in characteristic `2` and
   `isCoprime_of_squarefree_mul`.

## Main declarations

* `Papers.arxiv_1712_02081.fstPoly`, `Papers.arxiv_1712_02081.sndPoly`,
  `Papers.arxiv_1712_02081.inlPoly`, `Papers.arxiv_1712_02081.poly_decomp_dual`.
* `Papers.arxiv_1712_02081.fstPoly_monic`,
  `Papers.arxiv_1712_02081.natDegree_fstPoly_of_monic`,
  `Papers.arxiv_1712_02081.fstPoly_X_pow_sub_onePlusU`.
* `Papers.arxiv_1712_02081.isCoprime_of_fstPoly`,
  `Papers.arxiv_1712_02081.hensel_unique_monic_factor`,
  `Papers.arxiv_1712_02081.separable_X_pow_sub_one_of_odd`,
  `Papers.arxiv_1712_02081.isCoprime_of_squarefree_mul`.

## Source correspondence

Corresponds to the reduction-modulo-`u` and Hensel-lifting arguments underlying Section 6
(`Theorems 6.1–6.2`) of `main.tex` (`arXiv:1712.02081v2`).
-/

public section

namespace Papers.arxiv_1712_02081

open Polynomial

/-! ### 1. Component maps `fstPoly`, `sndPoly`, `inlPoly` -/

section PolyComponents

/-- Coefficientwise projection `(DualNumber F)[X] →+* F[X]` onto the `1`-component. -/
@[expose] noncomputable def fstPoly {F : Type*} [CommRing F] : (DualNumber F)[X] →+* F[X] :=
  Polynomial.mapRingHom (TrivSqZeroExt.fstHom F F F).toRingHom

/-- Definitional unfolding of `fstPoly`. -/
theorem fstPoly_def {F : Type*} [CommRing F] (p : (DualNumber F)[X]) :
    fstPoly p = Polynomial.mapRingHom (TrivSqZeroExt.fstHom F F F).toRingHom p := rfl

/-- Coefficient evaluation of `fstPoly`. -/
@[simp, grind =]
theorem coeff_fstPoly {F : Type*} [CommRing F] (p : (DualNumber F)[X]) (k : ℕ) :
    (fstPoly p).coeff k = (p.coeff k).fst := by
  rw [fstPoly_def, Polynomial.coe_mapRingHom, Polynomial.coeff_map]; rfl

/-- Coefficientwise projection `(DualNumber F)[X] → F[X]` onto the `u`-component. -/
@[expose] noncomputable def sndPoly {F : Type*} [CommRing F] (p : (DualNumber F)[X]) : F[X] :=
  ∑ k ∈ p.support, Polynomial.monomial k (p.coeff k).snd

/-- Definitional unfolding of `sndPoly`. -/
theorem sndPoly_def {F : Type*} [CommRing F] (p : (DualNumber F)[X]) :
    sndPoly p = ∑ k ∈ p.support, Polynomial.monomial k (p.coeff k).snd := rfl

/-- Coefficient evaluation of `sndPoly`. -/
@[simp, grind =]
theorem coeff_sndPoly {F : Type*} [CommRing F] (p : (DualNumber F)[X]) (k : ℕ) :
    (sndPoly p).coeff k = (p.coeff k).snd := by
  classical
  rw [sndPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk]
    · intro hnot; exact absurd hk hnot
  · rw [Polynomial.notMem_support_iff] at hk
    rw [Finset.sum_eq_zero]
    · simp [hk]
    · intro b hb; rw [Polynomial.mem_support_iff] at hb
      simp [show b ≠ k from fun h ↦ hb (h ▸ hk)]

/-- Additivity of `sndPoly`. -/
theorem sndPoly_add {F : Type*} [CommRing F] (p q : (DualNumber F)[X]) :
    sndPoly (p + q) = sndPoly p + sndPoly q := by
  ext k; simp [coeff_sndPoly]

/-- Leibniz rule for `sndPoly` on products. -/
theorem sndPoly_mul {F : Type*} [CommRing F] (p q : (DualNumber F)[X]) :
    sndPoly (p * q) = fstPoly p * sndPoly q + sndPoly p * fstPoly q := by
  ext k
  rw [coeff_sndPoly, Polynomial.coeff_mul, TrivSqZeroExt.snd_sum, Polynomial.coeff_add,
    Polynomial.coeff_mul, Polynomial.coeff_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  simp only [coeff_fstPoly, coeff_sndPoly, TrivSqZeroExt.snd_mul, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]

/-- Coefficientwise embedding `F[X] →+* (DualNumber F)[X]` via `TrivSqZeroExt.inl`. -/
@[expose] noncomputable def inlPoly {F : Type*} [CommRing F] : F[X] →+* (DualNumber F)[X] :=
  Polynomial.mapRingHom (TrivSqZeroExt.inlHom F F)

/-- Definitional unfolding of `inlPoly`. -/
theorem inlPoly_def {F : Type*} [CommRing F] (a : F[X]) :
    inlPoly a = Polynomial.mapRingHom (TrivSqZeroExt.inlHom F F) a := rfl

/-- Coefficient evaluation of `inlPoly`. -/
@[simp, grind =]
theorem coeff_inlPoly {F : Type*} [CommRing F] (a : F[X]) (k : ℕ) :
    (inlPoly a).coeff k = TrivSqZeroExt.inl (a.coeff k) := by
  rw [inlPoly_def, Polynomial.coe_mapRingHom, Polynomial.coeff_map]; rfl

/-- Left inverse `fstPoly (inlPoly a) = a`. -/
@[simp, grind =]
theorem fstPoly_inlPoly {F : Type*} [CommRing F] (a : F[X]) : fstPoly (inlPoly a) = a := by
  ext k; simp [coeff_fstPoly, coeff_inlPoly]

/-- `sndPoly (inlPoly a) = 0`. -/
@[simp, grind =]
theorem sndPoly_inlPoly {F : Type*} [CommRing F] (a : F[X]) : sndPoly (inlPoly a) = 0 := by
  ext k; simp [coeff_sndPoly, coeff_inlPoly]

/-- `fstPoly (C z) = C z.fst`. -/
@[simp, grind =]
theorem fstPoly_C {F : Type*} [CommRing F] (z : DualNumber F) :
    fstPoly (Polynomial.C z) = Polynomial.C z.fst := by
  rw [fstPoly_def, Polynomial.coe_mapRingHom, Polynomial.map_C]; rfl

/-- `fstPoly X = X`. -/
@[simp, grind =]
theorem fstPoly_X {F : Type*} [CommRing F] :
    fstPoly (Polynomial.X : (DualNumber F)[X]) = Polynomial.X := by
  rw [fstPoly_def, Polynomial.coe_mapRingHom, Polynomial.map_X]

/-- `fstPoly (C DualNumber.eps * p) = 0`. -/
@[simp, grind =]
theorem fstPoly_C_eps_mul {F : Type*} [CommRing F] (p : (DualNumber F)[X]) :
    fstPoly (Polynomial.C DualNumber.eps * p) = 0 := by
  rw [map_mul, fstPoly_C, DualNumber.eps, TrivSqZeroExt.fst_inr]
  simp

/-- `sndPoly (C DualNumber.eps * p) = fstPoly p`. -/
@[simp, grind =]
theorem sndPoly_C_eps_mul {F : Type*} [CommRing F] (p : (DualNumber F)[X]) :
    sndPoly (Polynomial.C DualNumber.eps * p) = fstPoly p := by
  ext k; simp [coeff_sndPoly, coeff_fstPoly, Polynomial.coeff_C_mul]

/-- `fstPoly (X ^ n - C (onePlusU F)) = X ^ n - 1`. -/
@[simp, grind =]
theorem fstPoly_X_pow_sub_onePlusU {F : Type*} [CommRing F] (n : ℕ) :
    fstPoly (X ^ n - Polynomial.C (onePlusU F)) = X ^ n - 1 := by
  simp [onePlusU_def]

/-- Canonical decomposition `p = inlPoly (fstPoly p) + C DualNumber.eps * inlPoly (sndPoly p)`. -/
theorem poly_decomp_dual {F : Type*} [CommRing F] (p : (DualNumber F)[X]) :
    p = inlPoly (fstPoly p) + Polynomial.C DualNumber.eps * inlPoly (sndPoly p) := by
  rw [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
  intro k
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_inlPoly, coeff_inlPoly,
    coeff_fstPoly, coeff_sndPoly, TrivSqZeroExt.ext_iff]
  simp

end PolyComponents

/-! ### 2. Monicity, Hensel lifting, and separability -/

section HenselAndSeparable

/-- `fstPoly p` preserves `natDegree` when `p` is monic. -/
theorem natDegree_fstPoly_of_monic {F : Type*} [Field F] {p : (DualNumber F)[X]}
    (hm : p.Monic) : (fstPoly p).natDegree = p.natDegree := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN; rw [coeff_fstPoly, Polynomial.coeff_eq_zero_of_natDegree_lt hN]; rfl
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_fstPoly, show p.coeff p.natDegree = p.leadingCoeff from rfl, hm.leadingCoeff]
    exact one_ne_zero

/-- `fstPoly p` is monic whenever `p` is monic. -/
theorem fstPoly_monic {F : Type*} [Field F] {p : (DualNumber F)[X]} (hm : p.Monic) :
    (fstPoly p).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_fstPoly_of_monic hm, coeff_fstPoly,
    show p.coeff p.natDegree = p.leadingCoeff from rfl, hm.leadingCoeff]
  rfl

/-- Coprimality over `F[X]` after `fstPoly` lifts to coprimality over `(DualNumber F)[X]`. -/
theorem isCoprime_of_fstPoly {F : Type*} [Field F] {p q : (DualNumber F)[X]}
    (hcop : IsCoprime (fstPoly p) (fstPoly q)) : IsCoprime p q := by
  obtain ⟨A, B, hAB⟩ := hcop
  set W : (DualNumber F)[X] :=
    inlPoly A * inlPoly (sndPoly p) + inlPoly B * inlPoly (sndPoly q)
  have h1 : inlPoly A * p + inlPoly B * q = 1 + Polynomial.C DualNumber.eps * W := by
    conv_lhs => rw [poly_decomp_dual p, poly_decomp_dual q]
    have hAB' : inlPoly A * inlPoly (fstPoly p) + inlPoly B * inlPoly (fstPoly q) = 1 := by
      rw [← map_mul, ← map_mul, ← map_add, hAB, map_one]
    calc inlPoly A * (inlPoly (fstPoly p) + Polynomial.C DualNumber.eps * inlPoly (sndPoly p)) +
          inlPoly B * (inlPoly (fstPoly q) + Polynomial.C DualNumber.eps * inlPoly (sndPoly q))
        = (inlPoly A * inlPoly (fstPoly p) + inlPoly B * inlPoly (fstPoly q)) +
            Polynomial.C DualNumber.eps * W := by simp only [W]; ring
      _ = 1 + Polynomial.C DualNumber.eps * W := by rw [hAB']
  have heps2 : (Polynomial.C DualNumber.eps : (DualNumber F)[X]) *
      Polynomial.C DualNumber.eps = 0 := by rw [← map_mul]; simp
  refine ⟨inlPoly A * (1 - Polynomial.C DualNumber.eps * W),
    inlPoly B * (1 - Polynomial.C DualNumber.eps * W), ?_⟩
  calc inlPoly A * (1 - Polynomial.C DualNumber.eps * W) * p +
        inlPoly B * (1 - Polynomial.C DualNumber.eps * W) * q
      = (inlPoly A * p + inlPoly B * q) * (1 - Polynomial.C DualNumber.eps * W) := by ring
    _ = 1 - (Polynomial.C DualNumber.eps * Polynomial.C DualNumber.eps) * (W * W) := by
        rw [h1]; ring
    _ = 1 := by rw [heps2, zero_mul, sub_zero]

/-- Uniqueness of Hensel-lifted monic coprime factorizations `u₁ * v₁ = u₂ * v₂` over
`(DualNumber F)[X]`. -/
theorem hensel_unique_monic_factor {F : Type*} [Field F] {u₁ v₁ u₂ v₂ : (DualNumber F)[X]}
    (hmu₁ : u₁.Monic) (hmu₂ : u₂.Monic) (hprod : u₁ * v₁ = u₂ * v₂)
    (hfst_u : fstPoly u₁ = fstPoly u₂) (hfst_v : fstPoly v₁ = fstPoly v₂)
    (hcop : IsCoprime (fstPoly u₁) (fstPoly v₁)) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  set δu : F[X] := sndPoly u₂ - sndPoly u₁
  set δv : F[X] := sndPoly v₂ - sndPoly v₁
  have hu₂_eq : u₂ = u₁ + Polynomial.C DualNumber.eps * inlPoly δu := by
    rw [poly_decomp_dual u₂, poly_decomp_dual u₁, ← hfst_u]; simp only [δu, map_sub]; ring
  have hv₂_eq : v₂ = v₁ + Polynomial.C DualNumber.eps * inlPoly δv := by
    rw [poly_decomp_dual v₂, poly_decomp_dual v₁, ← hfst_v]; simp only [δv, map_sub]; ring
  have heps2 : (Polynomial.C DualNumber.eps : (DualNumber F)[X]) *
      Polynomial.C DualNumber.eps = 0 := by rw [← map_mul]; simp
  have hmul_zero : Polynomial.C DualNumber.eps * (u₁ * inlPoly δv + v₁ * inlPoly δu) = 0 := by
    have hcalc : u₂ * v₂ = u₁ * v₁ +
        Polynomial.C DualNumber.eps * (u₁ * inlPoly δv + v₁ * inlPoly δu) := by
      rw [hu₂_eq, hv₂_eq]
      calc (u₁ + Polynomial.C DualNumber.eps * inlPoly δu) *
            (v₁ + Polynomial.C DualNumber.eps * inlPoly δv)
          = u₁ * v₁ + Polynomial.C DualNumber.eps * (u₁ * inlPoly δv + v₁ * inlPoly δu) +
              (Polynomial.C DualNumber.eps * Polynomial.C DualNumber.eps) *
                (inlPoly δu * inlPoly δv) := by ring
        _ = _ := by rw [heps2, zero_mul, add_zero]
    rw [← hprod] at hcalc
    linear_combination -hcalc
  have hsnd_zero : fstPoly u₁ * δv + fstPoly v₁ * δu = 0 := by
    have h1 := congrArg sndPoly hmul_zero
    rw [sndPoly_C_eps_mul, map_add, map_mul, map_mul, fstPoly_inlPoly, fstPoly_inlPoly] at h1
    simpa [sndPoly_def] using h1
  have hdvd : fstPoly u₁ ∣ δu :=
    hcop.dvd_of_dvd_mul_left ⟨-δv, by linear_combination hsnd_zero⟩
  have hdeg_δu : δu.degree < (fstPoly u₁).degree := by
    have hdeg_u₁ : u₁.natDegree = (fstPoly u₁).natDegree := (natDegree_fstPoly_of_monic hmu₁).symm
    have hdeg_u₂ : u₂.natDegree = (fstPoly u₁).natDegree := by
      rw [hfst_u]; exact (natDegree_fstPoly_of_monic hmu₂).symm
    rw [Polynomial.degree_eq_natDegree (fstPoly_monic hmu₁).ne_zero,
      Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    dsimp only [δu]
    rw [Polynomial.coeff_sub, coeff_sndPoly, coeff_sndPoly]
    by_cases hmeq : m = (fstPoly u₁).natDegree
    · subst hmeq
      have hdeg_eq : u₂.natDegree = u₁.natDegree := hdeg_u₂.trans hdeg_u₁.symm
      rw [← hdeg_u₂, Polynomial.coeff_natDegree, hmu₂.leadingCoeff, hdeg_eq,
        Polynomial.coeff_natDegree, hmu₁.leadingCoeff, sub_self]
    · have hgt : (fstPoly u₁).natDegree < m := Nat.lt_of_le_of_ne hm (Ne.symm hmeq)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_u₂.symm ▸ hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_u₁.symm ▸ hgt), sub_self]
  have hδu0 : δu = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdeg_δu
  have hu_eq : u₁ = u₂ := by rw [hu₂_eq, hδu0, map_zero, mul_zero, add_zero]
  exact ⟨hu_eq, hmu₁.isRegular.left (by rwa [← hu_eq] at hprod)⟩

/-- Over a field `F` of characteristic `2`, `X ^ n - 1` is separable whenever `n` is odd. -/
theorem separable_X_pow_sub_one_of_odd {F : Type*} [Field F] [CharP F 2] {n : ℕ}
    (hn : Odd n) : Polynomial.Separable (X ^ n - 1 : F[X]) := by
  rw [Polynomial.separable_def]
  have hn_cast : (n : F) = 1 := by
    obtain ⟨k, rfl⟩ := hn; push_cast; rw [CharTwo.two_eq_zero, zero_mul, zero_add]
  have hderiv : Polynomial.derivative (X ^ n - 1 : F[X]) = X ^ (n - 1) := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
      sub_zero, hn_cast, map_one, one_mul]
  rw [hderiv]
  refine ⟨-1, X, ?_⟩
  calc (-1 : F[X]) * (X ^ n - 1) + X * X ^ (n - 1)
      = 1 - X ^ n + X ^ (n - 1 + 1) := by rw [← pow_succ']; ring
    _ = 1 := by rw [Nat.sub_add_cancel hn.pos]; ring

/-- Factors of a squarefree product `a * b` in `F[X]` are coprime. -/
theorem isCoprime_of_squarefree_mul {F : Type*} [Field F] {a b : F[X]}
    (hsq : Squarefree (a * b)) : IsCoprime a b := by
  classical
  refine (EuclideanDomain.gcd_isUnit_iff).mp (hsq (EuclideanDomain.gcd a b) ?_)
  exact mul_dvd_mul (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b)

end HenselAndSeparable

end Papers.arxiv_1712_02081
