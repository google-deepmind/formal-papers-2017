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
public import Papers.arxiv_1712_02081.FieldF4
public import Papers.arxiv_1712_02081.ReciprocalPoly

/-!
# Length-`3` $(1+u)$-Constacyclic Codes over $\mathbb{F}_4 + u\mathbb{F}_4$ (`Example 5.5`)

Formalization of the length-`3` part of `Example 5.5` of `arXiv:1712.02081v2` over
$\mathbb{F}_4 + u\mathbb{F}_4$ (`DualNumber F4`):

1. Explicit factorization $X^3 - (1+u) = f_3(X) g_3(X) h_3(X)$ over `DualNumber F4`
   (`factorization_X_cube_sub_onePlusU_F4`).
2. Constacyclic codes `example55Code1 = ⟨u f_3 g_3⟩` and
   `example55Code2 = ⟨f_3 g_3, u f_3 h_3⟩`, proved equal to the polynomial-ideal codes
   `constacyclicPolyCode 3 ...` (`example55Code1_eq_constacyclicPolyCode`,
   `example55Code2_eq_constacyclicPolyCode`).
3. Constacyclicity and exact binary Gray-image parameters `[12, 2, 8]_2` and `[12, 6, 4]_2`.

## Main declarations

* `Papers.arxiv_1712_02081.f3F4`, `Papers.arxiv_1712_02081.g3F4`,
  `Papers.arxiv_1712_02081.h3F4`,
  `Papers.arxiv_1712_02081.factorization_X_cube_sub_onePlusU_F4`.
* `Papers.arxiv_1712_02081.example55Code1`, `Papers.arxiv_1712_02081.example55Code2`,
  `Papers.arxiv_1712_02081.example55Code1_eq_constacyclicPolyCode`,
  `Papers.arxiv_1712_02081.example55Code2_eq_constacyclicPolyCode`,
  `Papers.arxiv_1712_02081.isConstacyclicCode_example55Code1`,
  `Papers.arxiv_1712_02081.isConstacyclicCode_example55Code2`,
  `Papers.arxiv_1712_02081.finrank_grayImage_example55Code1`,
  `Papers.arxiv_1712_02081.hammingMinDist_grayImage_example55Code1`,
  `Papers.arxiv_1712_02081.finrank_grayImage_example55Code2`,
  `Papers.arxiv_1712_02081.hammingMinDist_grayImage_example55Code2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1712.02081v2`), Example 5.5,
length `n = 3`.
-/

public section

namespace Papers.arxiv_1712_02081

open Finset Module Polynomial

/-! ### 1. Length-`3` Factorization over $\mathbb{F}_4 + u\mathbb{F}_4$ -/

section Length3Factorization

private noncomputable def inlF4 (a : F4) : DualNumber F4 := TrivSqZeroExt.inl a

private noncomputable def uF4 : DualNumber F4 := DualNumber.eps

private lemma f4_two_eq_zero : (2 : F4) = 0 := CharTwo.two_eq_zero

private lemma f4_three_eq_one : (3 : F4) = 1 := by
  rw [show (3 : F4) = 2 + 1 by norm_num, f4_two_eq_zero, zero_add]

private lemma f4_four_eq_zero : (4 : F4) = 0 := by
  rw [show (4 : F4) = 2 * 2 by norm_num, f4_two_eq_zero, mul_zero]

private lemma inlF4_omega_add_sq :
    inlF4 omegaF4 + inlF4 (omegaF4 ^ 2) = (1 : DualNumber F4) := by
  ext
  · simp [inlF4, ← add_assoc, CharTwo.add_self_eq_zero]
  · simp [inlF4]

private lemma inlF4_omega_mul_sq :
    inlF4 omegaF4 * inlF4 (omegaF4 ^ 2) = (1 : DualNumber F4) := by
  ext
  · simp [inlF4, omegaF4_mul_add_one]
  · simp [inlF4]

/-- Factor $f_3(X) = X + 1 + u$ of $X^3 - (1+u)$ over $\mathbb{F}_4 + u\mathbb{F}_4$. -/
noncomputable def f3F4 : (DualNumber F4)[X] :=
  Polynomial.X + Polynomial.C (onePlusU F4)

/-- Factor $g_3(X) = X + \omega(1 + u)$ of $X^3 - (1+u)$ over $\mathbb{F}_4 + u\mathbb{F}_4$. -/
noncomputable def g3F4 : (DualNumber F4)[X] :=
  Polynomial.X + Polynomial.C (TrivSqZeroExt.inl omegaF4 * onePlusU F4)

/-- Factor $h_3(X) = X + \omega^2(1 + u)$ of $X^3 - (1+u)$ over $\mathbb{F}_4 + u\mathbb{F}_4$. -/
noncomputable def h3F4 : (DualNumber F4)[X] :=
  Polynomial.X + Polynomial.C (TrivSqZeroExt.inl (omegaF4 ^ 2) * onePlusU F4)

/-- Factorization $X^3 - (1 + u) = f_3(X) g_3(X) h_3(X)$ over $\mathbb{F}_4 + u\mathbb{F}_4$. -/
theorem factorization_X_cube_sub_onePlusU_F4 :
    Polynomial.X ^ 3 - Polynomial.C (onePlusU F4) = f3F4 * g3F4 * h3F4 := by
  rw [poly_dualNumber_sub_eq_add]
  have h1 : (1 + inlF4 omegaF4 + inlF4 (omegaF4 ^ 2)) * onePlusU F4 = 0 := by
    rw [add_assoc, inlF4_omega_add_sq, dualNumber_add_self, zero_mul]
  have h2 : (inlF4 omegaF4 + inlF4 (omegaF4 ^ 2) + inlF4 omegaF4 * inlF4 (omegaF4 ^ 2)) *
      (onePlusU F4 * onePlusU F4) = 0 := by
    rw [inlF4_omega_add_sq, inlF4_omega_mul_sq, dualNumber_add_self, zero_mul]
  have h3 : (inlF4 omegaF4 * inlF4 (omegaF4 ^ 2)) *
      (onePlusU F4 * onePlusU F4 * onePlusU F4) = onePlusU F4 := by
    rw [inlF4_omega_mul_sq, one_mul, onePlusU_sq, one_mul]
  have hexp :
      (Polynomial.X + Polynomial.C (onePlusU F4)) *
        (Polynomial.X + Polynomial.C (inlF4 omegaF4 * onePlusU F4)) *
        (Polynomial.X + Polynomial.C (inlF4 (omegaF4 ^ 2) * onePlusU F4)) =
      Polynomial.X ^ 3 +
        Polynomial.C ((1 + inlF4 omegaF4 + inlF4 (omegaF4 ^ 2)) * onePlusU F4) *
          Polynomial.X ^ 2 +
        Polynomial.C ((inlF4 omegaF4 + inlF4 (omegaF4 ^ 2) +
          inlF4 omegaF4 * inlF4 (omegaF4 ^ 2)) * (onePlusU F4 * onePlusU F4)) * Polynomial.X +
        Polynomial.C ((inlF4 omegaF4 * inlF4 (omegaF4 ^ 2)) *
          (onePlusU F4 * onePlusU F4 * onePlusU F4)) := by
    simp only [map_add, map_mul, map_one]; ring
  change Polynomial.X ^ 3 + Polynomial.C (onePlusU F4) =
    (Polynomial.X + Polynomial.C (onePlusU F4)) *
      (Polynomial.X + Polynomial.C (inlF4 omegaF4 * onePlusU F4)) *
      (Polynomial.X + Polynomial.C (inlF4 (omegaF4 ^ 2) * onePlusU F4))
  rw [hexp, h1, h2, h3, map_zero, zero_mul, zero_mul, add_zero, add_zero]

private lemma g3F4_monic : g3F4.Monic := by
  rw [g3F4]; exact Polynomial.monic_X_add_C _

private lemma h3F4_monic : h3F4.Monic := by
  rw [h3F4]; exact Polynomial.monic_X_add_C _

private lemma deg_g3F4 : g3F4.degree = (1 : WithBot ℕ) := by
  rw [g3F4, Polynomial.degree_X_add_C]

private lemma deg_h3F4 : h3F4.degree = (1 : WithBot ℕ) := by
  rw [h3F4, Polynomial.degree_X_add_C]

end Length3Factorization

/-! ### 2. Length-`3` Codes `C₁`, `C₂` and Binary Gray Images -/

section Length3Codes

private noncomputable def ex55Gen1 : Fin 3 → DualNumber F4 :=
  ![uF4 * inlF4 omegaF4, uF4 * inlF4 (omegaF4 ^ 2), uF4]

private noncomputable def ex55Gen2a : Fin 3 → DualNumber F4 :=
  ![inlF4 omegaF4, inlF4 (omegaF4 ^ 2) * onePlusU F4, 1]

private noncomputable def ex55Gen2b : Fin 3 → DualNumber F4 :=
  ![uF4 * inlF4 (omegaF4 ^ 2), uF4 * inlF4 omegaF4, uF4]

/-- The `(1 + u)`-constacyclic code $C_1 = \langle u f_3(X) g_3(X) \rangle$ of length `3` over
$\mathbb{F}_4 + u\mathbb{F}_4$. -/
noncomputable def example55Code1 : TauCeti.LinearCode (DualNumber F4) (Fin 3) :=
  Submodule.span (DualNumber F4) {ex55Gen1}

/-- The `(1 + u)`-constacyclic code $C_2 = \langle f_3(X) g_3(X), u f_3(X) h_3(X) \rangle$ of
length `3` over $\mathbb{F}_4 + u\mathbb{F}_4$. -/
noncomputable def example55Code2 : TauCeti.LinearCode (DualNumber F4) (Fin 3) :=
  Submodule.span (DualNumber F4) {ex55Gen2a, ex55Gen2b}

private lemma cyclicShiftPerm_symm_apply_fin3 (i : Fin 3) :
    (TauCeti.cyclicShiftPerm 3).symm i = match i with | 0 => 2 | 1 => 0 | 2 => 1 := by
  fin_cases i <;> apply Fin.ext <;> rw [TauCeti.cyclicShiftPerm_symm_apply_val] <;> rfl

private lemma codewordToPoly_fin3 (v : Fin 3 → DualNumber F4) :
    TauCeti.codewordToPoly v =
      Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X +
        Polynomial.C (v 2) * Polynomial.X ^ 2 := by
  rw [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
  intro k
  rcases k with _ | _ | _ | k
  · simpa using TauCeti.coeff_codewordToPoly v ⟨0, by decide⟩
  · simpa using TauCeti.coeff_codewordToPoly v ⟨1, by decide⟩
  · simpa using TauCeti.coeff_codewordToPoly v ⟨2, by decide⟩
  · rw [TauCeti.coeff_codewordToPoly_of_ge v (by omega)]
    simp

private lemma eps_mul_onePlusU :
    (DualNumber.eps : DualNumber F4) * onePlusU F4 = DualNumber.eps := by
  ext <;> simp [onePlusU_def]

private lemma one_add_inl_omega :
    (1 : DualNumber F4) + inlF4 omegaF4 = inlF4 (omegaF4 ^ 2) := by
  ext
  · simp [inlF4, omegaF4_sq, add_comm]
  · simp [inlF4]

private lemma one_add_inl_omega_sq :
    (1 : DualNumber F4) + inlF4 (omegaF4 ^ 2) = inlF4 omegaF4 := by
  ext
  · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one, inlF4, TrivSqZeroExt.fst_inl,
      omegaF4_sq]
    rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  · simp [inlF4]

private lemma codewordToPoly_ex55Gen2a :
    TauCeti.codewordToPoly ex55Gen2a = f3F4 * g3F4 := by
  rw [codewordToPoly_fin3]
  have h0 : ex55Gen2a 0 = inlF4 omegaF4 := rfl
  have h1 : ex55Gen2a 1 = inlF4 (omegaF4 ^ 2) * onePlusU F4 := rfl
  have h2 : ex55Gen2a 2 = 1 := rfl
  rw [h0, h1, h2]
  dsimp only [f3F4, g3F4]
  have hexp :
      (Polynomial.X + Polynomial.C (onePlusU F4)) *
        (Polynomial.X + Polynomial.C (TrivSqZeroExt.inl omegaF4 * onePlusU F4)) =
      Polynomial.C (inlF4 omegaF4 * (onePlusU F4 * onePlusU F4)) +
        Polynomial.C ((1 + inlF4 omegaF4) * onePlusU F4) * Polynomial.X +
        Polynomial.X ^ 2 := by
    dsimp only [inlF4]; simp only [map_add, map_mul, map_one]; ring
  rw [hexp, onePlusU_sq, mul_one, one_add_inl_omega, map_one, one_mul]

private lemma codewordToPoly_ex55Gen1 :
    TauCeti.codewordToPoly ex55Gen1 = Polynomial.C DualNumber.eps * f3F4 * g3F4 := by
  rw [mul_assoc, ← codewordToPoly_ex55Gen2a, codewordToPoly_fin3, codewordToPoly_fin3]
  have h0 : ex55Gen1 0 = DualNumber.eps * ex55Gen2a 0 := rfl
  have h1 : ex55Gen1 1 = DualNumber.eps * ex55Gen2a 1 := by
    have ha : ex55Gen1 1 = DualNumber.eps * inlF4 (omegaF4 ^ 2) := rfl
    have hb : ex55Gen2a 1 = inlF4 (omegaF4 ^ 2) * onePlusU F4 := rfl
    rw [ha, hb]
    calc DualNumber.eps * inlF4 (omegaF4 ^ 2)
        = (DualNumber.eps * onePlusU F4) * inlF4 (omegaF4 ^ 2) := by rw [eps_mul_onePlusU]
      _ = DualNumber.eps * (inlF4 (omegaF4 ^ 2) * onePlusU F4) := by ring
  have h2 : ex55Gen1 2 = DualNumber.eps * ex55Gen2a 2 := by
    have ha : ex55Gen1 2 = DualNumber.eps := rfl
    have hb : ex55Gen2a 2 = 1 := rfl
    rw [ha, hb, mul_one]
  rw [h0, h1, h2]
  simp only [map_mul]; ring

private lemma codewordToPoly_ex55Gen2b :
    TauCeti.codewordToPoly ex55Gen2b = Polynomial.C DualNumber.eps * f3F4 * h3F4 := by
  rw [codewordToPoly_fin3]
  have h0 : ex55Gen2b 0 = DualNumber.eps * inlF4 (omegaF4 ^ 2) := rfl
  have h1 : ex55Gen2b 1 = DualNumber.eps * inlF4 omegaF4 := rfl
  have h2 : ex55Gen2b 2 = DualNumber.eps := rfl
  rw [h0, h1, h2]
  dsimp only [f3F4, h3F4, inlF4]
  have hexp :
      Polynomial.C DualNumber.eps * (Polynomial.X + Polynomial.C (onePlusU F4)) *
        (Polynomial.X + Polynomial.C (TrivSqZeroExt.inl (omegaF4 ^ 2) * onePlusU F4)) =
      Polynomial.C ((DualNumber.eps * onePlusU F4) *
          (TrivSqZeroExt.inl (omegaF4 ^ 2) * onePlusU F4)) +
        Polynomial.C (DualNumber.eps * (1 + TrivSqZeroExt.inl (omegaF4 ^ 2)) * onePlusU F4) *
          Polynomial.X +
        Polynomial.C DualNumber.eps * Polynomial.X ^ 2 := by
    simp only [map_add, map_mul, map_one]; ring
  have h0' : DualNumber.eps * onePlusU F4 *
      (TrivSqZeroExt.inl (omegaF4 ^ 2) * onePlusU F4) =
      DualNumber.eps * TrivSqZeroExt.inl (omegaF4 ^ 2) := by
    rw [eps_mul_onePlusU]
    calc DualNumber.eps * (TrivSqZeroExt.inl (omegaF4 ^ 2) * onePlusU F4)
        = (DualNumber.eps * onePlusU F4) * TrivSqZeroExt.inl (omegaF4 ^ 2) := by ring
      _ = DualNumber.eps * TrivSqZeroExt.inl (omegaF4 ^ 2) := by rw [eps_mul_onePlusU]
  have h1' : DualNumber.eps * (1 + TrivSqZeroExt.inl (omegaF4 ^ 2)) * onePlusU F4 =
      DualNumber.eps * TrivSqZeroExt.inl omegaF4 := by
    rw [show (1 : DualNumber F4) + TrivSqZeroExt.inl (omegaF4 ^ 2) =
      TrivSqZeroExt.inl omegaF4 from one_add_inl_omega_sq]
    calc DualNumber.eps * TrivSqZeroExt.inl omegaF4 * onePlusU F4
        = (DualNumber.eps * onePlusU F4) * TrivSqZeroExt.inl omegaF4 := by ring
      _ = DualNumber.eps * TrivSqZeroExt.inl omegaF4 := by rw [eps_mul_onePlusU]
  rw [hexp, h0', h1']

private lemma modByMonic_deg_one_eq_C {R : Type*} [CommRing R] [Nontrivial R]
    (a d : R[X]) (hdm : d.Monic) (hd : d.degree = 1) :
    a %ₘ d = Polynomial.C ((a %ₘ d).coeff 0) := by
  by_cases hz : a %ₘ d = 0
  · simp [hz]
  · have hnat : (a %ₘ d).natDegree < 1 := (Polynomial.natDegree_lt_iff_degree_lt hz).mpr
      ((Polynomial.degree_modByMonic_lt a hdm).trans_eq hd)
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp hnat)

private lemma eq_zero_of_dvd_X_cube_sub_onePlusU {v : Fin 3 → DualNumber F4}
    (hdvd : (Polynomial.X ^ 3 - Polynomial.C (onePlusU F4) : (DualNumber F4)[X]) ∣
      TauCeti.codewordToPoly v) :
    v = 0 := by
  obtain ⟨q, hq⟩ := hdvd
  have hM_monic : (Polynomial.X ^ 3 - Polynomial.C (onePlusU F4) : (DualNumber F4)[X]).Monic :=
    Polynomial.monic_X_pow_sub_C _ (by decide : 3 ≠ 0)
  by_cases hq0 : q = 0
  · apply TauCeti.codewordToPoly_injective
    rw [hq, hq0, mul_zero, map_zero]
  · have hlc : (Polynomial.X ^ 3 - Polynomial.C (onePlusU F4) :
        (DualNumber F4)[X]).leadingCoeff * q.leadingCoeff ≠ 0 := by
      rw [hM_monic.leadingCoeff, one_mul]; exact Polynomial.leadingCoeff_ne_zero.mpr hq0
    have hge : 3 ≤ (TauCeti.codewordToPoly v).natDegree := by
      rw [hq, Polynomial.natDegree_mul' hlc, Polynomial.natDegree_X_pow_sub_C]
      exact Nat.le_add_right 3 q.natDegree
    exact absurd hge (not_le_of_gt (TauCeti.natDegree_codewordToPoly_lt v))

/-- `example55Code1` equals the polynomial-ideal `(1+u)`-constacyclic code
`⟨u f₃ g₃⟩` in `R[x] / (x³ - (1+u))` (`Example 5.5`). -/
theorem example55Code1_eq_constacyclicPolyCode :
    example55Code1 =
      constacyclicPolyCode 3 (f3F4 * g3F4 * h3F4) (Polynomial.C DualNumber.eps * f3F4 * g3F4) := by
  apply le_antisymm
  · rw [example55Code1, Submodule.span_singleton_le_iff_mem, mem_constacyclicPolyCode,
      codewordToPoly_ex55Gen1]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · intro v hv
    rw [mem_constacyclicPolyCode] at hv
    obtain ⟨a₁, z₁, hz₁, ha₁⟩ := Ideal.mem_span_insert.mp hv
    obtain ⟨a₂, z₂, hz₂, ha₂⟩ := Ideal.mem_span_insert.mp hz₁
    obtain ⟨a₃, ha₃⟩ := Ideal.mem_span_singleton.mp hz₂
    have ha : TauCeti.codewordToPoly v =
        a₁ * (f3F4 * g3F4 * h3F4) +
          (a₂ * (Polynomial.C DualNumber.eps * f3F4 * g3F4) +
            a₃ * (Polynomial.X ^ 3 - Polynomial.C (onePlusU F4))) := by
      simpa only [smul_eq_mul] using ha₁.trans (by rw [ha₂, ha₃, mul_comm _ a₃])
    set r : DualNumber F4 := (a₂ %ₘ h3F4).coeff 0
    have ha₂_div : a₂ = Polynomial.C r + h3F4 * (a₂ /ₘ h3F4) := by
      rw [← modByMonic_deg_one_eq_C a₂ h3F4 h3F4_monic deg_h3F4]
      exact (Polynomial.modByMonic_add_div a₂ h3F4).symm
    have hv_sub : v - r • ex55Gen1 = 0 := by
      apply eq_zero_of_dvd_X_cube_sub_onePlusU
      refine ⟨a₁ + Polynomial.C DualNumber.eps * (a₂ /ₘ h3F4) + a₃, ?_⟩
      conv_lhs =>
        rw [map_sub, map_smul, Polynomial.smul_eq_C_mul, codewordToPoly_ex55Gen1, ha, ha₂_div]
      rw [factorization_X_cube_sub_onePlusU_F4]
      ring
    rw [sub_eq_zero.mp hv_sub, example55Code1]
    exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton _))

/-- `example55Code2` equals the polynomial-ideal `(1+u)`-constacyclic code
`⟨f₃ g₃, u f₃ h₃⟩` in `R[x] / (x³ - (1+u))` (`Example 5.5`). -/
theorem example55Code2_eq_constacyclicPolyCode :
    example55Code2 =
      constacyclicPolyCode 3 (f3F4 * g3F4) (Polynomial.C DualNumber.eps * f3F4 * h3F4) := by
  apply le_antisymm
  · rw [example55Code2, Submodule.span_le]
    rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, mem_constacyclicPolyCode, codewordToPoly_ex55Gen2a]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [SetLike.mem_coe, mem_constacyclicPolyCode, codewordToPoly_ex55Gen2b]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · intro v hv
    rw [mem_constacyclicPolyCode] at hv
    obtain ⟨a₁, z₁, hz₁, ha₁_span⟩ := Ideal.mem_span_insert.mp hv
    obtain ⟨a₂, z₂, hz₂, ha₂_span⟩ := Ideal.mem_span_insert.mp hz₁
    obtain ⟨a₃, ha₃⟩ := Ideal.mem_span_singleton.mp hz₂
    have ha : TauCeti.codewordToPoly v =
        a₁ * (f3F4 * g3F4) +
          (a₂ * (Polynomial.C DualNumber.eps * f3F4 * h3F4) +
            a₃ * (Polynomial.X ^ 3 - Polynomial.C (onePlusU F4))) := by
      simpa only [smul_eq_mul] using ha₁_span.trans (by rw [ha₂_span, ha₃, mul_comm _ a₃])
    set r₁ : DualNumber F4 := (a₁ %ₘ h3F4).coeff 0
    set r₂ : DualNumber F4 := (a₂ %ₘ g3F4).coeff 0
    have ha₁ : a₁ = Polynomial.C r₁ + h3F4 * (a₁ /ₘ h3F4) := by
      rw [← modByMonic_deg_one_eq_C a₁ h3F4 h3F4_monic deg_h3F4]
      exact (Polynomial.modByMonic_add_div a₁ h3F4).symm
    have ha₂ : a₂ = Polynomial.C r₂ + g3F4 * (a₂ /ₘ g3F4) := by
      rw [← modByMonic_deg_one_eq_C a₂ g3F4 g3F4_monic deg_g3F4]
      exact (Polynomial.modByMonic_add_div a₂ g3F4).symm
    have hv_sub : v - (r₁ • ex55Gen2a + r₂ • ex55Gen2b) = 0 := by
      apply eq_zero_of_dvd_X_cube_sub_onePlusU
      refine ⟨(a₁ /ₘ h3F4) + Polynomial.C DualNumber.eps * (a₂ /ₘ g3F4) + a₃, ?_⟩
      conv_lhs =>
        rw [map_sub, map_add, map_smul, map_smul, Polynomial.smul_eq_C_mul,
          Polynomial.smul_eq_C_mul, codewordToPoly_ex55Gen2a, codewordToPoly_ex55Gen2b, ha,
          ha₁, ha₂]
      rw [factorization_X_cube_sub_onePlusU_F4]
      ring
    rw [sub_eq_zero.mp hv_sub, example55Code2]
    exact Submodule.add_mem _ (Submodule.smul_mem _ r₁ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ r₂ (Submodule.subset_span (by simp)))

private lemma shift_ex55Gen1 :
    TauCeti.constacyclicShift (DualNumber F4) 3 (onePlusUUnit F4) ex55Gen1 =
      inlF4 (omegaF4 ^ 2) • ex55Gen1 := by
  ext i <;> fin_cases i <;>
    simp [ex55Gen1, uF4, inlF4, onePlusU_def, TauCeti.constacyclicShift_apply,
      cyclicShiftPerm_symm_apply_fin3, omegaF4_sq, add_one_mul_omegaF4, add_one_mul_self_F4]

private lemma shift_ex55Gen2a :
    TauCeti.constacyclicShift (DualNumber F4) 3 (onePlusUUnit F4) ex55Gen2a =
      (inlF4 (omegaF4 ^ 2) * onePlusU F4) • ex55Gen2a := by
  ext i : 1
  fin_cases i
  · rw [TauCeti.constacyclicShift_apply, cyclicShiftPerm_symm_apply_fin3]
    change ex55Gen2a 2 * (onePlusUUnit F4 : DualNumber F4) =
      (inlF4 (omegaF4 ^ 2) * onePlusU F4) * ex55Gen2a 0
    have h0 : ex55Gen2a 0 = inlF4 omegaF4 := rfl
    have h2 : ex55Gen2a 2 = 1 := rfl
    have hu : (onePlusUUnit F4 : DualNumber F4) = onePlusU F4 := rfl
    rw [h0, h2, hu, one_mul]
    calc onePlusU F4 = (1 : DualNumber F4) * onePlusU F4 := (one_mul _).symm
      _ = (inlF4 (omegaF4 ^ 2) * inlF4 omegaF4) * onePlusU F4 := by
          rw [mul_comm (inlF4 (omegaF4 ^ 2)), inlF4_omega_mul_sq]
      _ = (inlF4 (omegaF4 ^ 2) * onePlusU F4) * inlF4 omegaF4 := by ring
  · rw [TauCeti.constacyclicShift_apply, cyclicShiftPerm_symm_apply_fin3]
    change ex55Gen2a 0 = (inlF4 (omegaF4 ^ 2) * onePlusU F4) * ex55Gen2a 1
    have h0 : ex55Gen2a 0 = inlF4 omegaF4 := rfl
    have h1 : ex55Gen2a 1 = inlF4 (omegaF4 ^ 2) * onePlusU F4 := rfl
    rw [h0, h1]
    calc inlF4 omegaF4
        = inlF4 (omegaF4 ^ 2 * omegaF4 ^ 2) * 1 := by rw [omegaF4_sq_mul_sq, mul_one]
      _ = (inlF4 (omegaF4 ^ 2) * inlF4 (omegaF4 ^ 2)) * (onePlusU F4 * onePlusU F4) := by
          rw [onePlusU_sq]; congr 1; ext <;> simp [inlF4]
      _ = (inlF4 (omegaF4 ^ 2) * onePlusU F4) * (inlF4 (omegaF4 ^ 2) * onePlusU F4) := by ring
  · rw [TauCeti.constacyclicShift_apply, cyclicShiftPerm_symm_apply_fin3]
    change ex55Gen2a 1 = (inlF4 (omegaF4 ^ 2) * onePlusU F4) * ex55Gen2a 2
    have h2 : ex55Gen2a 2 = 1 := rfl
    rw [h2, mul_one]; rfl

private lemma shift_ex55Gen2b :
    TauCeti.constacyclicShift (DualNumber F4) 3 (onePlusUUnit F4) ex55Gen2b =
      inlF4 omegaF4 • ex55Gen2b := by
  ext i <;> fin_cases i <;>
    simp [ex55Gen2b, uF4, inlF4, TauCeti.constacyclicShift_apply,
      cyclicShiftPerm_symm_apply_fin3, omegaF4_sq, omegaF4_mul_add_one, omegaF4_mul_self]

/-- `example55Code1` is `(1 + u)`-constacyclic. -/
theorem isConstacyclicCode_example55Code1 :
    TauCeti.IsConstacyclicCode (onePlusUUnit F4) example55Code1 := by
  rw [TauCeti.isConstacyclicCode_iff_map_le, example55Code1, Submodule.map_span_le]
  rintro _ ⟨v, rfl, rfl⟩
  rw [shift_ex55Gen1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- `example55Code2` is `(1 + u)`-constacyclic. -/
theorem isConstacyclicCode_example55Code2 :
    TauCeti.IsConstacyclicCode (onePlusUUnit F4) example55Code2 := by
  rw [TauCeti.isConstacyclicCode_iff_map_le, example55Code2, Submodule.map_span_le]
  rintro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl
  · rw [shift_ex55Gen2a]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [shift_ex55Gen2b]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private lemma fin12_eq_blockIndexEquiv (idx : Fin (2 * 2 * 3)) :
    ∃ b : Fin 2, ∃ i : Fin 3, ∃ j : Fin 2, idx = blockIndexEquiv 2 3 ((b, i), j) := by
  obtain ⟨⟨⟨b, i⟩, j⟩, rfl⟩ := (blockIndexEquiv 2 3).surjective idx
  exact ⟨b, i, j, rfl⟩

private noncomputable def ex55Basis1 : Fin 2 → (Fin (2 * 2 * 3) → ZMod 2) :=
  ![grayMap basisF4 3 ex55Gen1, grayMap basisF4 3 (inlF4 omegaF4 • ex55Gen1)]

private lemma grayMap_fin3_eq_of_coords (c : Fin 3 → DualNumber F4)
    (w : Fin (2 * 2 * 3) → ZMod 2)
    (h0s : basisF4.equivFun (c 0).snd = ![w 0, w 1])
    (h1s : basisF4.equivFun (c 1).snd = ![w 2, w 3])
    (h2s : basisF4.equivFun (c 2).snd = ![w 4, w 5])
    (h0a : basisF4.equivFun ((c 0).fst + (c 0).snd) = ![w 6, w 7])
    (h1a : basisF4.equivFun ((c 1).fst + (c 1).snd) = ![w 8, w 9])
    (h2a : basisF4.equivFun ((c 2).fst + (c 2).snd) = ![w 10, w 11]) :
    grayMap basisF4 3 c = w := by
  ext idx
  obtain ⟨b, i, j, rfl⟩ := fin12_eq_blockIndexEquiv idx
  rw [grayMap_basisF4_block]
  fin_cases b
  · change basisF4.equivFun (c i).snd j = w (blockIndexEquiv 2 3 ((0, i), j))
    fin_cases i <;> fin_cases j
    · exact congrFun h0s 0
    · exact congrFun h0s 1
    · exact congrFun h1s 0
    · exact congrFun h1s 1
    · exact congrFun h2s 0
    · exact congrFun h2s 1
  · change basisF4.equivFun ((c i).fst + (c i).snd) j = w (blockIndexEquiv 2 3 ((1, i), j))
    fin_cases i <;> fin_cases j
    · exact congrFun h0a 0
    · exact congrFun h0a 1
    · exact congrFun h1a 0
    · exact congrFun h1a 1
    · exact congrFun h2a 0
    · exact congrFun h2a 1

private lemma ex55Basis1_val :
    ex55Basis1 = ![
      ![1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1],
      ![0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0]
    ] := by
  ext k : 1
  fin_cases k
  · change grayMap basisF4 3 ex55Gen1 = ![1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1]
    refine grayMap_fin3_eq_of_coords ex55Gen1 _ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [ex55Gen1, uF4, inlF4] using basisF4_equivFun_omega
    · simpa [ex55Gen1, uF4, inlF4] using basisF4_equivFun_omega_sq
    · simpa [ex55Gen1, uF4] using basisF4_equivFun_one
    · simpa [ex55Gen1, uF4, inlF4] using basisF4_equivFun_omega
    · simpa [ex55Gen1, uF4, inlF4] using basisF4_equivFun_omega_sq
    · simpa [ex55Gen1, uF4] using basisF4_equivFun_one
  · change grayMap basisF4 3 (inlF4 omegaF4 • ex55Gen1) =
      ![0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0]
    refine grayMap_fin3_eq_of_coords (inlF4 omegaF4 • ex55Gen1) _ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [ex55Gen1, uF4, inlF4, omegaF4_mul_self] using basisF4_equivFun_omega_add_one
    · simpa [ex55Gen1, uF4, inlF4, omegaF4_mul_add_one] using basisF4_equivFun_one
    · simpa [ex55Gen1, uF4, inlF4] using basisF4_equivFun_omega
    · simpa [ex55Gen1, uF4, inlF4, omegaF4_mul_self] using basisF4_equivFun_omega_add_one
    · simpa [ex55Gen1, uF4, inlF4, omegaF4_mul_add_one] using basisF4_equivFun_one
    · simpa [ex55Gen1, uF4, inlF4] using basisF4_equivFun_omega

private lemma grayImage_example55Code1_eq_span :
    grayImage basisF4 example55Code1 = Submodule.span (ZMod 2) (Set.range ex55Basis1) := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, Submodule.restrictScalars_mem, example55Code1,
      Submodule.mem_span_singleton] at hv
    rcases hv with ⟨r, rfl⟩
    obtain ⟨a, b, c, d, rfl⟩ := dualNumber_F4_span_eq r
    have h_u : uF4 • ex55Gen1 = 0 := by ext i <;> fin_cases i <;> simp [ex55Gen1, uF4]
    have h_uw : (uF4 * inlF4 omegaF4) • ex55Gen1 = 0 := by
      ext i <;> fin_cases i <;> simp [ex55Gen1, uF4, inlF4]
    have hlin : (a • (1 : DualNumber F4) + b • inlF4 omegaF4 + c • uF4 +
        d • (uF4 * inlF4 omegaF4)) • ex55Gen1 =
        a • ex55Gen1 + b • (inlF4 omegaF4 • ex55Gen1) := by
      rw [add_smul, add_smul, add_smul, smul_assoc, one_smul, smul_assoc, smul_assoc,
        smul_assoc, h_u, h_uw, smul_zero, smul_zero, add_zero, add_zero]
    dsimp only [inlF4, uF4] at hlin
    rw [hlin, map_add, map_smul, map_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ b (Submodule.subset_span ⟨1, rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact ⟨ex55Gen1, Submodule.subset_span rfl, rfl⟩
    · exact ⟨inlF4 omegaF4 • ex55Gen1, Submodule.smul_mem _ _ (Submodule.subset_span rfl), rfl⟩

/-- The binary Gray image of `example55Code1` has dimension `2`. -/
theorem finrank_grayImage_example55Code1 :
    Module.finrank (ZMod 2) (grayImage basisF4 example55Code1) = 2 := by
  rw [grayImage_example55Code1_eq_span]
  have hli : LinearIndependent (ZMod 2) ex55Basis1 := by
    rw [ex55Basis1_val, Fintype.linearIndependent_iff]; decide
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- The binary Gray image of `example55Code1` is a `[12, 2, 8]_2` code (`hammingMinDist = 8`). -/
theorem hammingMinDist_grayImage_example55Code1 :
    Set.hammingMinDist (grayImage basisF4 example55Code1 : Set (Fin (2 * 2 * 3) → ZMod 2)) = 8 := by
  rw [linearCode_hammingMinDist_eq_sInf, grayImage_example55Code1_eq_span]
  apply le_antisymm
  · refine Nat.sInf_le ⟨ex55Basis1 0, Submodule.subset_span ⟨0, rfl⟩, ?_, ?_⟩ <;>
      rw [ex55Basis1_val] <;> decide
  · refine le_csInf ⟨8, ex55Basis1 0, Submodule.subset_span ⟨0, rfl⟩,
        by rw [ex55Basis1_val]; decide, by rw [ex55Basis1_val]; decide⟩ ?_
    rintro d ⟨v, hv, hv0, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨c, rfl⟩
    have hc0 : c ≠ 0 := fun h ↦ hv0 (by simp [h])
    revert c hc0; rw [ex55Basis1_val]; decide

private noncomputable def ex55Basis2 : Fin 6 → (Fin (2 * 2 * 3) → ZMod 2) :=
  ![grayMap basisF4 3 ex55Gen2a,
    grayMap basisF4 3 (inlF4 omegaF4 • ex55Gen2a),
    grayMap basisF4 3 (uF4 • ex55Gen2a),
    grayMap basisF4 3 ((uF4 * inlF4 omegaF4) • ex55Gen2a),
    grayMap basisF4 3 ex55Gen2b,
    grayMap basisF4 3 (inlF4 omegaF4 • ex55Gen2b)]

private lemma ex55Basis2_val :
    ex55Basis2 = ![
      ![0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1],
      ![0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0],
      ![1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1],
      ![0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0],
      ![0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1],
      ![1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0]
    ] := by
  ext k : 1
  fin_cases k
  · change grayMap basisF4 3 ex55Gen2a = ![0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1]
    refine grayMap_fin3_eq_of_coords ex55Gen2a _ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [ex55Gen2a, inlF4] using basisF4_equivFun_zero
    · simpa [ex55Gen2a, inlF4, onePlusU_def] using basisF4_equivFun_omega_sq
    · simpa [ex55Gen2a] using basisF4_equivFun_zero
    · simpa [ex55Gen2a, inlF4] using basisF4_equivFun_omega
    · simpa [ex55Gen2a, inlF4, onePlusU_def, CharTwo.add_self_eq_zero] using basisF4_equivFun_zero
    · simpa [ex55Gen2a] using basisF4_equivFun_one
  · change grayMap basisF4 3 (inlF4 omegaF4 • ex55Gen2a) =
      ![0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0]
    refine grayMap_fin3_eq_of_coords (inlF4 omegaF4 • ex55Gen2a) _ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [ex55Gen2a, inlF4] using basisF4_equivFun_zero
    · simpa [ex55Gen2a, inlF4, onePlusU_def, omegaF4_mul_add_one] using basisF4_equivFun_one
    · simpa [ex55Gen2a, inlF4] using basisF4_equivFun_zero
    · simpa [ex55Gen2a, inlF4, omegaF4_mul_self] using basisF4_equivFun_omega_add_one
    · simpa [ex55Gen2a, inlF4, onePlusU_def, omegaF4_mul_add_one, CharTwo.add_self_eq_zero] using
        basisF4_equivFun_zero
    · simpa [ex55Gen2a, inlF4] using basisF4_equivFun_omega
  · change grayMap basisF4 3 (uF4 • ex55Gen2a) = ![1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1]
    refine grayMap_fin3_eq_of_coords (uF4 • ex55Gen2a) _ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [ex55Gen2a, uF4, inlF4] using basisF4_equivFun_omega
    · simpa [ex55Gen2a, uF4, inlF4, onePlusU_def] using basisF4_equivFun_omega_sq
    · simpa [ex55Gen2a, uF4] using basisF4_equivFun_one
    · simpa [ex55Gen2a, uF4, inlF4] using basisF4_equivFun_omega
    · simpa [ex55Gen2a, uF4, inlF4, onePlusU_def] using basisF4_equivFun_omega_sq
    · simpa [ex55Gen2a, uF4] using basisF4_equivFun_one
  · change grayMap basisF4 3 ((uF4 * inlF4 omegaF4) • ex55Gen2a) =
      ![0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0]
    refine grayMap_fin3_eq_of_coords ((uF4 * inlF4 omegaF4) • ex55Gen2a) _ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [ex55Gen2a, uF4, inlF4, omegaF4_mul_self] using basisF4_equivFun_omega_add_one
    · simpa [ex55Gen2a, uF4, inlF4, onePlusU_def, omegaF4_mul_add_one] using basisF4_equivFun_one
    · simpa [ex55Gen2a, uF4, inlF4] using basisF4_equivFun_omega
    · simpa [ex55Gen2a, uF4, inlF4, omegaF4_mul_self] using basisF4_equivFun_omega_add_one
    · simpa [ex55Gen2a, uF4, inlF4, onePlusU_def, omegaF4_mul_add_one] using basisF4_equivFun_one
    · simpa [ex55Gen2a, uF4, inlF4] using basisF4_equivFun_omega
  · change grayMap basisF4 3 ex55Gen2b = ![0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1]
    refine grayMap_fin3_eq_of_coords ex55Gen2b _ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [ex55Gen2b, uF4, inlF4] using basisF4_equivFun_omega_sq
    · simpa [ex55Gen2b, uF4, inlF4] using basisF4_equivFun_omega
    · simpa [ex55Gen2b, uF4] using basisF4_equivFun_one
    · simpa [ex55Gen2b, uF4, inlF4] using basisF4_equivFun_omega_sq
    · simpa [ex55Gen2b, uF4, inlF4] using basisF4_equivFun_omega
    · simpa [ex55Gen2b, uF4] using basisF4_equivFun_one
  · change grayMap basisF4 3 (inlF4 omegaF4 • ex55Gen2b) =
      ![1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0]
    refine grayMap_fin3_eq_of_coords (inlF4 omegaF4 • ex55Gen2b) _ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [ex55Gen2b, uF4, inlF4, omegaF4_mul_add_one] using basisF4_equivFun_one
    · simpa [ex55Gen2b, uF4, inlF4, omegaF4_mul_self] using basisF4_equivFun_omega_add_one
    · simpa [ex55Gen2b, uF4, inlF4] using basisF4_equivFun_omega
    · simpa [ex55Gen2b, uF4, inlF4, omegaF4_mul_add_one] using basisF4_equivFun_one
    · simpa [ex55Gen2b, uF4, inlF4, omegaF4_mul_self] using basisF4_equivFun_omega_add_one
    · simpa [ex55Gen2b, uF4, inlF4] using basisF4_equivFun_omega

private lemma grayImage_example55Code2_eq_span :
    grayImage basisF4 example55Code2 = Submodule.span (ZMod 2) (Set.range ex55Basis2) := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, Submodule.restrictScalars_mem, example55Code2,
      Submodule.mem_span_pair] at hv
    rcases hv with ⟨r₁, r₂, rfl⟩
    obtain ⟨a₁, b₁, c₁, d₁, rfl⟩ := dualNumber_F4_span_eq r₁
    obtain ⟨a₂, b₂, c₂, d₂, rfl⟩ := dualNumber_F4_span_eq r₂
    have h_u2b : uF4 • ex55Gen2b = 0 := by ext i <;> fin_cases i <;> simp [ex55Gen2b, uF4]
    have h_uw2b : (uF4 * inlF4 omegaF4) • ex55Gen2b = 0 := by
      ext i <;> fin_cases i <;> simp [ex55Gen2b, uF4, inlF4]
    have hlin : (a₁ • (1 : DualNumber F4) + b₁ • inlF4 omegaF4 + c₁ • uF4 +
        d₁ • (uF4 * inlF4 omegaF4)) • ex55Gen2a +
        (a₂ • (1 : DualNumber F4) + b₂ • inlF4 omegaF4 + c₂ • uF4 +
        d₂ • (uF4 * inlF4 omegaF4)) • ex55Gen2b =
        (a₁ • ex55Gen2a + b₁ • (inlF4 omegaF4 • ex55Gen2a) +
          c₁ • (uF4 • ex55Gen2a) + d₁ • ((uF4 * inlF4 omegaF4) • ex55Gen2a)) +
        (a₂ • ex55Gen2b + b₂ • (inlF4 omegaF4 • ex55Gen2b)) := by
      simp only [add_smul, smul_assoc, one_smul, h_u2b, h_uw2b, smul_zero, add_zero]
    dsimp only [inlF4, uF4] at hlin
    rw [hlin]
    simp only [map_add, map_smul]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ a₁ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ b₁ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ c₁ (Submodule.subset_span ⟨2, rfl⟩)))
      (Submodule.smul_mem _ d₁ (Submodule.subset_span ⟨3, rfl⟩)))
      (Submodule.add_mem _ (Submodule.smul_mem _ a₂ (Submodule.subset_span ⟨4, rfl⟩))
        (Submodule.smul_mem _ b₂ (Submodule.subset_span ⟨5, rfl⟩)))
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact ⟨ex55Gen2a, Submodule.subset_span (by simp), rfl⟩
    · exact ⟨inlF4 omegaF4 • ex55Gen2a,
        Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), rfl⟩
    · exact ⟨uF4 • ex55Gen2a, Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), rfl⟩
    · exact ⟨(uF4 * inlF4 omegaF4) • ex55Gen2a,
        Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), rfl⟩
    · exact ⟨ex55Gen2b, Submodule.subset_span (by simp), rfl⟩
    · exact ⟨inlF4 omegaF4 • ex55Gen2b,
        Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), rfl⟩

/-- The binary Gray image of `example55Code2` has dimension `6`. -/
theorem finrank_grayImage_example55Code2 :
    Module.finrank (ZMod 2) (grayImage basisF4 example55Code2) = 6 := by
  rw [grayImage_example55Code2_eq_span]
  have hli : LinearIndependent (ZMod 2) ex55Basis2 := by
    rw [ex55Basis2_val, Fintype.linearIndependent_iff]; decide
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- The binary Gray image of `example55Code2` is a `[12, 6, 4]_2` code (`hammingMinDist = 4`). -/
theorem hammingMinDist_grayImage_example55Code2 :
    Set.hammingMinDist (grayImage basisF4 example55Code2 : Set (Fin (2 * 2 * 3) → ZMod 2)) = 4 := by
  rw [linearCode_hammingMinDist_eq_sInf, grayImage_example55Code2_eq_span]
  apply le_antisymm
  · refine Nat.sInf_le ⟨ex55Basis2 0, Submodule.subset_span ⟨0, rfl⟩, ?_, ?_⟩ <;>
      rw [ex55Basis2_val] <;> decide
  · refine le_csInf ⟨4, ex55Basis2 0, Submodule.subset_span ⟨0, rfl⟩,
        by rw [ex55Basis2_val]; decide, by rw [ex55Basis2_val]; decide⟩ ?_
    rintro d ⟨v, hv, hv0, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨c, rfl⟩
    have hc0 : c ≠ 0 := fun h ↦ hv0 (by simp [h])
    revert c hc0; rw [ex55Basis2_val]; decide

end Length3Codes

end Papers.arxiv_1712_02081
