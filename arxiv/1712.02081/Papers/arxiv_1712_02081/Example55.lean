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

public import Papers.arxiv_1712_02081.Example55Length3

/-!
# Length-`5` $(1+u)$-Constacyclic Code over $\mathbb{F}_4 + u\mathbb{F}_4$ (`Example 5.5`)

Formalization of the length-`5` part of `Example 5.5` of `arXiv:1712.02081v2` over
$\mathbb{F}_4 + u\mathbb{F}_4$ (`DualNumber F4`) — extending the length-`3` results in
`Papers.arxiv_1712_02081.Example55Length3`:

1. Explicit factorization $X^5 - (1 + u) = f_5(X) g_5(X) h_5(X)$ over `DualNumber F4`
   (`factorization_X_pow_five_sub_onePlusU_F4`).
2. Constacyclic code `example55Code3 = ⟨f_5 g_5, u f_5 h_5⟩` proved equal to
   `constacyclicPolyCode 5 (f5F4 * g5F4) (C DualNumber.eps * f5F4 * h5F4)`
   (`example55Code3_eq_constacyclicPolyCode`).
3. Constacyclicity (`isConstacyclicCode_example55Code3`) and exact binary Gray-image parameters
   `[20, 12, 4]_2` (`finrank_grayImage_example55Code3`,
   `hammingMinDist_grayImage_example55Code3`).

## Main declarations

* `Papers.arxiv_1712_02081.f5F4`, `Papers.arxiv_1712_02081.g5F4`,
  `Papers.arxiv_1712_02081.h5F4`,
  `Papers.arxiv_1712_02081.factorization_X_pow_five_sub_onePlusU_F4`.
* `Papers.arxiv_1712_02081.example55Code3`,
  `Papers.arxiv_1712_02081.example55Code3_eq_constacyclicPolyCode`,
  `Papers.arxiv_1712_02081.isConstacyclicCode_example55Code3`,
  `Papers.arxiv_1712_02081.finrank_grayImage_example55Code3`,
  `Papers.arxiv_1712_02081.hammingMinDist_grayImage_example55Code3`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1712.02081v2`), Example 5.5,
length `n = 5`.
-/

public section

namespace Papers.arxiv_1712_02081

open Finset Module Polynomial

/-! ### 1. Length-`5` Factorization over $\mathbb{F}_4 + u\mathbb{F}_4$ -/

section Length5Factorization

private noncomputable def inlF4 (a : F4) : DualNumber F4 := TrivSqZeroExt.inl a

private noncomputable def uF4 : DualNumber F4 := DualNumber.eps

private lemma inlF4_omega_add_sq :
    inlF4 omegaF4 + inlF4 (omegaF4 ^ 2) = (1 : DualNumber F4) := by
  rw [inlF4, inlF4, ← TrivSqZeroExt.inl_add, omegaF4_add_omegaF4_sq, TrivSqZeroExt.inl_one]

private lemma inlF4_omega_mul_sq :
    inlF4 omegaF4 * inlF4 (omegaF4 ^ 2) = (1 : DualNumber F4) := by
  rw [inlF4, inlF4, ← TrivSqZeroExt.inl_mul, omegaF4_mul_sq, TrivSqZeroExt.inl_one]

/-- Factor $f_5(X) = X + 1 + u$ of $X^5 - (1+u)$ over $\mathbb{F}_4 + u\mathbb{F}_4$. -/
noncomputable def f5F4 : (DualNumber F4)[X] :=
  Polynomial.X + Polynomial.C (onePlusU F4)

/-- Factor $g_5(X) = (1+u)X^2 + \omega X + 1 + u$ of $X^5 - (1+u)$ over
$\mathbb{F}_4 + u\mathbb{F}_4$. -/
noncomputable def g5F4 : (DualNumber F4)[X] :=
  Polynomial.C (onePlusU F4) * Polynomial.X ^ 2 +
    Polynomial.C (TrivSqZeroExt.inl omegaF4) * Polynomial.X + Polynomial.C (onePlusU F4)

/-- Factor $h_5(X) = (1+u)X^2 + \omega^2 X + 1 + u$ of $X^5 - (1+u)$ over
$\mathbb{F}_4 + u\mathbb{F}_4$. -/
noncomputable def h5F4 : (DualNumber F4)[X] :=
  Polynomial.C (onePlusU F4) * Polynomial.X ^ 2 +
    Polynomial.C (TrivSqZeroExt.inl (omegaF4 ^ 2)) * Polynomial.X + Polynomial.C (onePlusU F4)

/-- Factorization $X^5 - (1 + u) = f_5(X) g_5(X) h_5(X)$ over $\mathbb{F}_4 + u\mathbb{F}_4$. -/
theorem factorization_X_pow_five_sub_onePlusU_F4 :
    Polynomial.X ^ 5 - Polynomial.C (onePlusU F4) = f5F4 * g5F4 * h5F4 := by
  rw [poly_dualNumber_sub_eq_add]
  have h1 : (inlF4 omegaF4 + inlF4 (omegaF4 ^ 2)) * onePlusU F4 = onePlusU F4 := by
    rw [inlF4_omega_add_sq, one_mul]
  have h2 : (onePlusU F4 * onePlusU F4 + inlF4 omegaF4 * inlF4 (omegaF4 ^ 2) +
      onePlusU F4 * onePlusU F4) = 1 := by
    rw [onePlusU_sq, inlF4_omega_mul_sq, dualNumber_add_self, zero_add]
  have hgh : g5F4 * h5F4 =
      Polynomial.X ^ 4 + Polynomial.C (onePlusU F4) * Polynomial.X ^ 3 +
        Polynomial.X ^ 2 + Polynomial.C (onePlusU F4) * Polynomial.X + 1 := by
    change
      (Polynomial.C (onePlusU F4) * Polynomial.X ^ 2 +
        Polynomial.C (inlF4 omegaF4) * Polynomial.X + Polynomial.C (onePlusU F4)) *
      (Polynomial.C (onePlusU F4) * Polynomial.X ^ 2 +
        Polynomial.C (inlF4 (omegaF4 ^ 2)) * Polynomial.X + Polynomial.C (onePlusU F4)) = _
    have hexp :
        (Polynomial.C (onePlusU F4) * Polynomial.X ^ 2 +
          Polynomial.C (inlF4 omegaF4) * Polynomial.X + Polynomial.C (onePlusU F4)) *
        (Polynomial.C (onePlusU F4) * Polynomial.X ^ 2 +
          Polynomial.C (inlF4 (omegaF4 ^ 2)) * Polynomial.X + Polynomial.C (onePlusU F4)) =
        Polynomial.C (onePlusU F4 * onePlusU F4) * Polynomial.X ^ 4 +
        Polynomial.C ((inlF4 omegaF4 + inlF4 (omegaF4 ^ 2)) * onePlusU F4) * Polynomial.X ^ 3 +
        Polynomial.C (onePlusU F4 * onePlusU F4 + inlF4 omegaF4 * inlF4 (omegaF4 ^ 2) +
          onePlusU F4 * onePlusU F4) * Polynomial.X ^ 2 +
        Polynomial.C ((inlF4 omegaF4 + inlF4 (omegaF4 ^ 2)) * onePlusU F4) * Polynomial.X +
        Polynomial.C (onePlusU F4 * onePlusU F4) := by
      simp only [map_add, map_mul]; ring
    rw [hexp, h1, h2, onePlusU_sq, C_1, one_mul, one_mul]
  have hfull : f5F4 * (g5F4 * h5F4) =
      Polynomial.X ^ 5 +
      Polynomial.C (onePlusU F4 + onePlusU F4) * Polynomial.X ^ 4 +
      Polynomial.C (1 + onePlusU F4 * onePlusU F4) * Polynomial.X ^ 3 +
      Polynomial.C (onePlusU F4 + onePlusU F4) * Polynomial.X ^ 2 +
      Polynomial.C (1 + onePlusU F4 * onePlusU F4) * Polynomial.X +
      Polynomial.C (onePlusU F4) := by
    rw [hgh]; dsimp only [f5F4]; simp only [map_add, map_mul, map_one]; ring
  rw [mul_assoc, hfull]
  simp only [onePlusU_sq, dualNumber_add_self, map_zero, zero_mul, add_zero]

end Length5Factorization

/-! ### 2. Length-`5` Code `C` (`[20, 12, 4]_2`) in `Example 5.5` -/

section Length5Code

private noncomputable def ex55Gen3a : Fin 5 → DualNumber F4 :=
  ![1, inlF4 (omegaF4 ^ 2) * onePlusU F4, inlF4 (omegaF4 ^ 2), onePlusU F4, 0]

private noncomputable def ex55Gen3b : Fin 5 → DualNumber F4 :=
  ![uF4, uF4 * inlF4 omegaF4, uF4 * inlF4 omegaF4, uF4, 0]

private noncomputable def ex55Gen3aShift : Fin 5 → DualNumber F4 :=
  TauCeti.constacyclicShift (DualNumber F4) 5 (onePlusUUnit F4) ex55Gen3a

private noncomputable def ex55Gen3bShift : Fin 5 → DualNumber F4 :=
  TauCeti.constacyclicShift (DualNumber F4) 5 (onePlusUUnit F4) ex55Gen3b

/-- The `(1 + u)`-constacyclic code $C = \langle f_5(X) g_5(X), u f_5(X) h_5(X) \rangle$ of
length `5` over $\mathbb{F}_4 + u\mathbb{F}_4$. -/
noncomputable def example55Code3 : TauCeti.LinearCode (DualNumber F4) (Fin 5) :=
  Submodule.span (DualNumber F4) {ex55Gen3a, ex55Gen3aShift, ex55Gen3b, ex55Gen3bShift}

private lemma cyclicShiftPerm_symm_apply_fin5 (i : Fin 5) :
    (TauCeti.cyclicShiftPerm 5).symm i =
      match i with | 0 => 4 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 := by
  fin_cases i <;> apply Fin.ext <;> rw [TauCeti.cyclicShiftPerm_symm_apply_val] <;> rfl

private lemma ex55Gen3aShift_eq :
    ex55Gen3aShift =
      ![0, 1, inlF4 (omegaF4 ^ 2) * onePlusU F4, inlF4 (omegaF4 ^ 2), onePlusU F4] := by
  ext i <;> fin_cases i <;>
    simp [ex55Gen3aShift, ex55Gen3a, TauCeti.constacyclicShift_apply,
      cyclicShiftPerm_symm_apply_fin5]

private lemma ex55Gen3bShift_eq :
    ex55Gen3bShift = ![0, uF4, uF4 * inlF4 omegaF4, uF4 * inlF4 omegaF4, uF4] := by
  ext i <;> fin_cases i <;>
    simp [ex55Gen3bShift, ex55Gen3b, TauCeti.constacyclicShift_apply,
      cyclicShiftPerm_symm_apply_fin5]

private lemma codewordToPoly_fin5 (v : Fin 5 → DualNumber F4) :
    TauCeti.codewordToPoly v =
      Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X +
        Polynomial.C (v 2) * Polynomial.X ^ 2 + Polynomial.C (v 3) * Polynomial.X ^ 3 +
        Polynomial.C (v 4) * Polynomial.X ^ 4 := by
  rw [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
  intro k
  rcases k with _ | _ | _ | _ | _ | k
  · simpa using TauCeti.coeff_codewordToPoly v ⟨0, by decide⟩
  · simpa using TauCeti.coeff_codewordToPoly v ⟨1, by decide⟩
  · simpa using TauCeti.coeff_codewordToPoly v ⟨2, by decide⟩
  · simpa using TauCeti.coeff_codewordToPoly v ⟨3, by decide⟩
  · simpa using TauCeti.coeff_codewordToPoly v ⟨4, by decide⟩
  · rw [TauCeti.coeff_codewordToPoly_of_ge v (by omega)]
    simp

private lemma uF4_mul_onePlusU : uF4 * onePlusU F4 = uF4 := by
  ext <;> simp [uF4, onePlusU_def]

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

private lemma codewordToPoly_ex55Gen3a :
    TauCeti.codewordToPoly ex55Gen3a = f5F4 * g5F4 := by
  rw [codewordToPoly_fin5]
  have h0 : ex55Gen3a 0 = 1 := rfl
  have h1 : ex55Gen3a 1 = inlF4 (omegaF4 ^ 2) * onePlusU F4 := rfl
  have h2 : ex55Gen3a 2 = inlF4 (omegaF4 ^ 2) := rfl
  have h3 : ex55Gen3a 3 = onePlusU F4 := rfl
  have h4 : ex55Gen3a 4 = 0 := rfl
  rw [h0, h1, h2, h3, h4]
  dsimp only [f5F4, g5F4, inlF4]
  have hexp :
      (Polynomial.X + Polynomial.C (onePlusU F4)) *
        (Polynomial.C (onePlusU F4) * Polynomial.X ^ 2 +
          Polynomial.C (TrivSqZeroExt.inl omegaF4) * Polynomial.X + Polynomial.C (onePlusU F4)) =
      Polynomial.C (onePlusU F4 * onePlusU F4) +
        Polynomial.C ((1 + TrivSqZeroExt.inl omegaF4) * onePlusU F4) * Polynomial.X +
        Polynomial.C (TrivSqZeroExt.inl omegaF4 + onePlusU F4 * onePlusU F4) * Polynomial.X ^ 2 +
        Polynomial.C (onePlusU F4) * Polynomial.X ^ 3 := by
    simp only [map_add, map_mul, map_one]; ring
  rw [hexp, onePlusU_sq, show (1 : DualNumber F4) + TrivSqZeroExt.inl omegaF4 =
      TrivSqZeroExt.inl (omegaF4 ^ 2) from one_add_inl_omega,
    add_comm (TrivSqZeroExt.inl omegaF4) 1,
    show (1 : DualNumber F4) + TrivSqZeroExt.inl omegaF4 =
      TrivSqZeroExt.inl (omegaF4 ^ 2) from one_add_inl_omega,
    map_one, map_zero, zero_mul, add_zero]

private lemma codewordToPoly_ex55Gen3aShift :
    TauCeti.codewordToPoly ex55Gen3aShift = Polynomial.X * (f5F4 * g5F4) := by
  rw [ex55Gen3aShift, TauCeti.codewordToPoly_constacyclicShift, codewordToPoly_ex55Gen3a]
  have h4 : ex55Gen3a ⟨5 - 1, by decide⟩ = 0 := rfl
  rw [h4, map_zero, zero_mul, sub_zero]

private lemma codewordToPoly_ex55Gen3b :
    TauCeti.codewordToPoly ex55Gen3b = Polynomial.C DualNumber.eps * f5F4 * h5F4 := by
  rw [codewordToPoly_fin5]
  have h0 : ex55Gen3b 0 = uF4 := rfl
  have h1 : ex55Gen3b 1 = uF4 * inlF4 omegaF4 := rfl
  have h2 : ex55Gen3b 2 = uF4 * inlF4 omegaF4 := rfl
  have h3 : ex55Gen3b 3 = uF4 := rfl
  have h4 : ex55Gen3b 4 = 0 := rfl
  rw [h0, h1, h2, h3, h4]
  dsimp only [f5F4, h5F4, inlF4, uF4]
  have hexp :
      Polynomial.C DualNumber.eps * (Polynomial.X + Polynomial.C (onePlusU F4)) *
        (Polynomial.C (onePlusU F4) * Polynomial.X ^ 2 +
          Polynomial.C (TrivSqZeroExt.inl (omegaF4 ^ 2)) * Polynomial.X +
          Polynomial.C (onePlusU F4)) =
      Polynomial.C ((DualNumber.eps * onePlusU F4) * onePlusU F4) +
        Polynomial.C (DualNumber.eps * onePlusU F4 +
          (DualNumber.eps * onePlusU F4) * TrivSqZeroExt.inl (omegaF4 ^ 2)) * Polynomial.X +
        Polynomial.C ((DualNumber.eps * onePlusU F4) * onePlusU F4 +
          DualNumber.eps * TrivSqZeroExt.inl (omegaF4 ^ 2)) * Polynomial.X ^ 2 +
        Polynomial.C (DualNumber.eps * onePlusU F4) * Polynomial.X ^ 3 := by
    simp only [map_add, map_mul]; ring
  rw [hexp, show DualNumber.eps * onePlusU F4 = DualNumber.eps from uF4_mul_onePlusU,
    show DualNumber.eps * onePlusU F4 = DualNumber.eps from uF4_mul_onePlusU,
    show DualNumber.eps + DualNumber.eps * TrivSqZeroExt.inl (omegaF4 ^ 2) =
      DualNumber.eps * (1 + TrivSqZeroExt.inl (omegaF4 ^ 2)) by ring,
    show (1 : DualNumber F4) + TrivSqZeroExt.inl (omegaF4 ^ 2) = TrivSqZeroExt.inl omegaF4 from
      one_add_inl_omega_sq,
    map_zero, zero_mul, add_zero]

private lemma codewordToPoly_ex55Gen3bShift :
    TauCeti.codewordToPoly ex55Gen3bShift =
      Polynomial.X * (Polynomial.C DualNumber.eps * f5F4 * h5F4) := by
  rw [ex55Gen3bShift, TauCeti.codewordToPoly_constacyclicShift, codewordToPoly_ex55Gen3b]
  have h4 : ex55Gen3b ⟨5 - 1, by decide⟩ = 0 := rfl
  rw [h4, map_zero, zero_mul, sub_zero]

private lemma modByMonic_deg_two_eq {R : Type*} [CommRing R] [Nontrivial R]
    (a d : R[X]) (hdm : d.Monic) (hd : d.degree = 2) :
    a %ₘ d = Polynomial.C ((a %ₘ d).coeff 0) + Polynomial.C ((a %ₘ d).coeff 1) * Polynomial.X := by
  have hlt : (a %ₘ d).degree < (2 : WithBot ℕ) :=
    (Polynomial.degree_modByMonic_lt a hdm).trans_eq hd
  have hlt_nat : (a %ₘ d).natDegree < 2 := by
    by_cases h0 : a %ₘ d = 0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  ext k
  rcases k with _ | _ | k
  · simp
  · simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

private lemma eq_zero_of_dvd_X_pow_five_sub_onePlusU {v : Fin 5 → DualNumber F4}
    (hdvd : (Polynomial.X ^ 5 - Polynomial.C (onePlusU F4) : (DualNumber F4)[X]) ∣
      TauCeti.codewordToPoly v) :
    v = 0 := by
  obtain ⟨q, hq⟩ := hdvd
  have hM_monic : (Polynomial.X ^ 5 - Polynomial.C (onePlusU F4) : (DualNumber F4)[X]).Monic :=
    Polynomial.monic_X_pow_sub_C _ (by decide : 5 ≠ 0)
  by_cases hq0 : q = 0
  · apply TauCeti.codewordToPoly_injective
    rw [hq, hq0, mul_zero, map_zero]
  · have hlc : (Polynomial.X ^ 5 - Polynomial.C (onePlusU F4) :
        (DualNumber F4)[X]).leadingCoeff * q.leadingCoeff ≠ 0 := by
      rw [hM_monic.leadingCoeff, one_mul]; exact Polynomial.leadingCoeff_ne_zero.mpr hq0
    have hge : 5 ≤ (TauCeti.codewordToPoly v).natDegree := by
      rw [hq, Polynomial.natDegree_mul' hlc, Polynomial.natDegree_X_pow_sub_C]
      exact Nat.le_add_right 5 q.natDegree
    exact absurd hge (not_le_of_gt (TauCeti.natDegree_codewordToPoly_lt v))

/-- `example55Code3` equals the polynomial-ideal `(1+u)`-constacyclic code
`⟨f₅ g₅, u f₅ h₅⟩` in `R[x] / (x⁵ - (1+u))` (`Example 5.5`). -/
theorem example55Code3_eq_constacyclicPolyCode :
    example55Code3 =
      constacyclicPolyCode 5 (f5F4 * g5F4) (Polynomial.C DualNumber.eps * f5F4 * h5F4) := by
  apply le_antisymm
  · rw [example55Code3, Submodule.span_le]
    rintro _ (rfl | rfl | rfl | rfl)
    · rw [SetLike.mem_coe, mem_constacyclicPolyCode, codewordToPoly_ex55Gen3a]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [SetLike.mem_coe, mem_constacyclicPolyCode, codewordToPoly_ex55Gen3aShift]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · rw [SetLike.mem_coe, mem_constacyclicPolyCode, codewordToPoly_ex55Gen3b]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · rw [SetLike.mem_coe, mem_constacyclicPolyCode, codewordToPoly_ex55Gen3bShift]
      exact Ideal.mul_mem_left _ _
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  · intro v hv
    rw [mem_constacyclicPolyCode] at hv
    obtain ⟨a₁, z₁, hz₁, ha₁_span⟩ := Ideal.mem_span_insert.mp hv
    obtain ⟨a₂, z₂, hz₂, ha₂_span⟩ := Ideal.mem_span_insert.mp hz₁
    obtain ⟨a₃, ha₃⟩ := Ideal.mem_span_singleton.mp hz₂
    have ha : TauCeti.codewordToPoly v =
        a₁ * (f5F4 * g5F4) +
          (a₂ * (Polynomial.C DualNumber.eps * f5F4 * h5F4) +
            a₃ * (Polynomial.X ^ 5 - Polynomial.C (onePlusU F4))) := by
      simpa only [smul_eq_mul] using ha₁_span.trans (by rw [ha₂_span, ha₃, mul_comm _ a₃])
    set g5m := Polynomial.C (onePlusU F4) * g5F4
    set h5m := Polynomial.C (onePlusU F4) * h5F4
    have hg5m_eq : g5m =
        Polynomial.X ^ 2 + Polynomial.C (onePlusU F4 * inlF4 omegaF4) * Polynomial.X + 1 := by
      dsimp only [g5m, g5F4]
      rw [mul_add, mul_add, ← mul_assoc, ← C_mul, onePlusU_sq, C_1, one_mul,
        ← mul_assoc, ← C_mul]
      rfl
    have hh5m_eq : h5m =
        Polynomial.X ^ 2 + Polynomial.C (onePlusU F4 * inlF4 (omegaF4 ^ 2)) * Polynomial.X + 1 := by
      dsimp only [h5m, h5F4]
      rw [mul_add, mul_add, ← mul_assoc, ← C_mul, onePlusU_sq, C_1, one_mul,
        ← mul_assoc, ← C_mul]
      rfl
    have hlt_g5m :
        (Polynomial.C (onePlusU F4 * inlF4 omegaF4) * Polynomial.X + 1).degree <
          (Polynomial.X ^ 2 : (DualNumber F4)[X]).degree := by
      rw [Polynomial.degree_X_pow]
      calc _ ≤ max (Polynomial.C (onePlusU F4 * inlF4 omegaF4) * Polynomial.X).degree
            (1 : (DualNumber F4)[X]).degree := Polynomial.degree_add_le _ _
        _ ≤ max (0 + 1) 0 := max_le_max
            ((Polynomial.degree_mul_le _ _).trans (add_le_add degree_C_le degree_X_le))
            degree_one_le
        _ < (2 : WithBot ℕ) := by decide
    have hlt_h5m :
        (Polynomial.C (onePlusU F4 * inlF4 (omegaF4 ^ 2)) * Polynomial.X + 1).degree <
          (Polynomial.X ^ 2 : (DualNumber F4)[X]).degree := by
      rw [Polynomial.degree_X_pow]
      calc _ ≤ max (Polynomial.C (onePlusU F4 * inlF4 (omegaF4 ^ 2)) * Polynomial.X).degree
            (1 : (DualNumber F4)[X]).degree := Polynomial.degree_add_le _ _
        _ ≤ max (0 + 1) 0 := max_le_max
            ((Polynomial.degree_mul_le _ _).trans (add_le_add degree_C_le degree_X_le))
            degree_one_le
        _ < (2 : WithBot ℕ) := by decide
    have hg5m_monic : g5m.Monic := by
      rw [hg5m_eq, add_assoc]
      exact Polynomial.monic_X_pow_add
        (by rwa [← Polynomial.degree_X_pow (R := DualNumber F4)])
    have hh5m_monic : h5m.Monic := by
      rw [hh5m_eq, add_assoc]
      exact Polynomial.monic_X_pow_add
        (by rwa [← Polynomial.degree_X_pow (R := DualNumber F4)])
    have hg5m_deg : g5m.degree = 2 := by
      rw [hg5m_eq, add_assoc, Polynomial.degree_add_eq_left_of_degree_lt hlt_g5m,
        Polynomial.degree_X_pow]; rfl
    have hh5m_deg : h5m.degree = 2 := by
      rw [hh5m_eq, add_assoc, Polynomial.degree_add_eq_left_of_degree_lt hlt_h5m,
        Polynomial.degree_X_pow]; rfl
    have hmul_g5m : h5m * (f5F4 * g5F4) =
        Polynomial.C (onePlusU F4) * (Polynomial.X ^ 5 - Polynomial.C (onePlusU F4)) := by
      rw [factorization_X_pow_five_sub_onePlusU_F4]; dsimp only [h5m]; ring
    have hmul_h5m : g5m * (Polynomial.C DualNumber.eps * f5F4 * h5F4) =
        Polynomial.C (DualNumber.eps * onePlusU F4) *
          (Polynomial.X ^ 5 - Polynomial.C (onePlusU F4)) := by
      rw [factorization_X_pow_five_sub_onePlusU_F4]; dsimp only [g5m]; simp only [map_mul]; ring
    set r₀ : DualNumber F4 := (a₁ %ₘ h5m).coeff 0
    set r₁ : DualNumber F4 := (a₁ %ₘ h5m).coeff 1
    set s₀ : DualNumber F4 := (a₂ %ₘ g5m).coeff 0
    set s₁ : DualNumber F4 := (a₂ %ₘ g5m).coeff 1
    have ha₁ : a₁ = Polynomial.C r₀ + Polynomial.C r₁ * Polynomial.X + h5m * (a₁ /ₘ h5m) := by
      rw [← modByMonic_deg_two_eq a₁ h5m hh5m_monic hh5m_deg]
      exact (Polynomial.modByMonic_add_div a₁ h5m).symm
    have ha₂ : a₂ = Polynomial.C s₀ + Polynomial.C s₁ * Polynomial.X + g5m * (a₂ /ₘ g5m) := by
      rw [← modByMonic_deg_two_eq a₂ g5m hg5m_monic hg5m_deg]
      exact (Polynomial.modByMonic_add_div a₂ g5m).symm
    have hv_sub : v - (r₀ • ex55Gen3a + r₁ • ex55Gen3aShift + s₀ • ex55Gen3b +
        s₁ • ex55Gen3bShift) = 0 := by
      apply eq_zero_of_dvd_X_pow_five_sub_onePlusU
      refine ⟨Polynomial.C (onePlusU F4) * (a₁ /ₘ h5m) +
          Polynomial.C (DualNumber.eps * onePlusU F4) * (a₂ /ₘ g5m) + a₃, ?_⟩
      conv_lhs =>
        rw [map_sub, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
          Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
          Polynomial.smul_eq_C_mul, codewordToPoly_ex55Gen3a, codewordToPoly_ex55Gen3aShift,
          codewordToPoly_ex55Gen3b, codewordToPoly_ex55Gen3bShift, ha, ha₁, ha₂]
      calc (Polynomial.C r₀ + Polynomial.C r₁ * Polynomial.X + h5m * (a₁ /ₘ h5m)) * (f5F4 * g5F4) +
            ((Polynomial.C s₀ + Polynomial.C s₁ * Polynomial.X + g5m * (a₂ /ₘ g5m)) *
              (Polynomial.C DualNumber.eps * f5F4 * h5F4) +
              a₃ * (Polynomial.X ^ 5 - Polynomial.C (onePlusU F4))) -
            (Polynomial.C r₀ * (f5F4 * g5F4) + Polynomial.C r₁ * (Polynomial.X * (f5F4 * g5F4)) +
              Polynomial.C s₀ * (Polynomial.C DualNumber.eps * f5F4 * h5F4) +
              Polynomial.C s₁ * (Polynomial.X * (Polynomial.C DualNumber.eps * f5F4 * h5F4)))
          = h5m * (f5F4 * g5F4) * (a₁ /ₘ h5m) +
              g5m * (Polynomial.C DualNumber.eps * f5F4 * h5F4) * (a₂ /ₘ g5m) +
              a₃ * (Polynomial.X ^ 5 - Polynomial.C (onePlusU F4)) := by ring
        _ = (Polynomial.X ^ 5 - Polynomial.C (onePlusU F4)) *
              (Polynomial.C (onePlusU F4) * (a₁ /ₘ h5m) +
                Polynomial.C (DualNumber.eps * onePlusU F4) * (a₂ /ₘ g5m) + a₃) := by
            rw [hmul_g5m, hmul_h5m]; ring
    rw [sub_eq_zero.mp hv_sub, example55Code3]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma shift_shift_ex55Gen3a :
    TauCeti.constacyclicShift (DualNumber F4) 5 (onePlusUUnit F4) ex55Gen3aShift =
      ex55Gen3a + (inlF4 (omegaF4 ^ 2) * onePlusU F4) • ex55Gen3aShift := by
  rw [ex55Gen3aShift_eq]
  ext i : 1
  fin_cases i
  · rw [TauCeti.constacyclicShift_apply, cyclicShiftPerm_symm_apply_fin5]
    change onePlusU F4 * (onePlusUUnit F4 : DualNumber F4) =
      1 + (inlF4 (omegaF4 ^ 2) * onePlusU F4) * 0
    rw [mul_zero, add_zero]; exact onePlusU_sq F4
  · rw [TauCeti.constacyclicShift_apply, cyclicShiftPerm_symm_apply_fin5]
    change (0 : DualNumber F4) =
      inlF4 (omegaF4 ^ 2) * onePlusU F4 + (inlF4 (omegaF4 ^ 2) * onePlusU F4) * 1
    rw [mul_one, dualNumber_add_self]
  · rw [TauCeti.constacyclicShift_apply, cyclicShiftPerm_symm_apply_fin5]
    change (1 : DualNumber F4) =
      inlF4 (omegaF4 ^ 2) +
        (inlF4 (omegaF4 ^ 2) * onePlusU F4) * (inlF4 (omegaF4 ^ 2) * onePlusU F4)
    have hsq : inlF4 (omegaF4 ^ 2) * inlF4 (omegaF4 ^ 2) = inlF4 omegaF4 := by
      rw [inlF4, inlF4, ← TrivSqZeroExt.inl_mul, omegaF4_sq_mul_sq]
    calc (1 : DualNumber F4) = inlF4 (omegaF4 ^ 2) + inlF4 omegaF4 := by
          rw [add_comm, inlF4_omega_add_sq]
      _ = inlF4 (omegaF4 ^ 2) + (inlF4 (omegaF4 ^ 2) * inlF4 (omegaF4 ^ 2)) *
            (onePlusU F4 * onePlusU F4) := by rw [hsq, onePlusU_sq, mul_one]
      _ = _ := by ring
  · rw [TauCeti.constacyclicShift_apply, cyclicShiftPerm_symm_apply_fin5]
    change inlF4 (omegaF4 ^ 2) * onePlusU F4 =
      onePlusU F4 + (inlF4 (omegaF4 ^ 2) * onePlusU F4) * inlF4 (omegaF4 ^ 2)
    have hsq : inlF4 (omegaF4 ^ 2) * inlF4 (omegaF4 ^ 2) = inlF4 omegaF4 := by
      rw [inlF4, inlF4, ← TrivSqZeroExt.inl_mul, omegaF4_sq_mul_sq]
    calc inlF4 (omegaF4 ^ 2) * onePlusU F4
        = (1 + inlF4 omegaF4) * onePlusU F4 := by rw [one_add_inl_omega]
      _ = onePlusU F4 + (inlF4 (omegaF4 ^ 2) * inlF4 (omegaF4 ^ 2)) * onePlusU F4 := by
          rw [hsq, add_mul, one_mul]
      _ = _ := by ring
  · rw [TauCeti.constacyclicShift_apply, cyclicShiftPerm_symm_apply_fin5]
    change inlF4 (omegaF4 ^ 2) = 0 + (inlF4 (omegaF4 ^ 2) * onePlusU F4) * onePlusU F4
    rw [zero_add, mul_assoc, onePlusU_sq, mul_one]

private lemma shift_shift_ex55Gen3b :
    TauCeti.constacyclicShift (DualNumber F4) 5 (onePlusUUnit F4) ex55Gen3bShift =
      ex55Gen3b + inlF4 omegaF4 • ex55Gen3bShift := by
  rw [ex55Gen3bShift_eq]
  ext i : 1
  fin_cases i
  · rw [TauCeti.constacyclicShift_apply, cyclicShiftPerm_symm_apply_fin5]
    change uF4 * (onePlusUUnit F4 : DualNumber F4) = uF4 + inlF4 omegaF4 * 0
    rw [mul_zero, add_zero]; exact uF4_mul_onePlusU
  · rw [TauCeti.constacyclicShift_apply, cyclicShiftPerm_symm_apply_fin5]
    change (0 : DualNumber F4) = uF4 * inlF4 omegaF4 + inlF4 omegaF4 * uF4
    rw [mul_comm (inlF4 omegaF4) uF4, dualNumber_add_self]
  · rw [TauCeti.constacyclicShift_apply, cyclicShiftPerm_symm_apply_fin5]
    change uF4 = uF4 * inlF4 omegaF4 + inlF4 omegaF4 * (uF4 * inlF4 omegaF4)
    have hsq : inlF4 omegaF4 * inlF4 omegaF4 = inlF4 (omegaF4 ^ 2) := by
      rw [inlF4, inlF4, ← TrivSqZeroExt.inl_mul, sq]
    calc uF4 = uF4 * (1 : DualNumber F4) := (mul_one _).symm
      _ = uF4 * (inlF4 omegaF4 + inlF4 (omegaF4 ^ 2)) := by rw [inlF4_omega_add_sq]
      _ = uF4 * inlF4 omegaF4 + inlF4 omegaF4 * (uF4 * inlF4 omegaF4) := by rw [← hsq]; ring
  · rw [TauCeti.constacyclicShift_apply, cyclicShiftPerm_symm_apply_fin5]
    change uF4 * inlF4 omegaF4 = uF4 + inlF4 omegaF4 * (uF4 * inlF4 omegaF4)
    have hsq : inlF4 omegaF4 * inlF4 omegaF4 = inlF4 (omegaF4 ^ 2) := by
      rw [inlF4, inlF4, ← TrivSqZeroExt.inl_mul, sq]
    calc uF4 * inlF4 omegaF4 = uF4 * (1 + inlF4 (omegaF4 ^ 2)) := by rw [one_add_inl_omega_sq]
      _ = uF4 + inlF4 omegaF4 * (uF4 * inlF4 omegaF4) := by rw [← hsq]; ring
  · rw [TauCeti.constacyclicShift_apply, cyclicShiftPerm_symm_apply_fin5]
    change uF4 * inlF4 omegaF4 = 0 + inlF4 omegaF4 * uF4
    rw [zero_add, mul_comm]

/-- `example55Code3` is `(1 + u)`-constacyclic. -/
theorem isConstacyclicCode_example55Code3 :
    TauCeti.IsConstacyclicCode (onePlusUUnit F4) example55Code3 := by
  rw [TauCeti.isConstacyclicCode_iff_map_le, example55Code3, Submodule.map_span_le]
  rintro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact Submodule.subset_span (Or.inr (Or.inl rfl))
  · rw [shift_shift_ex55Gen3a]
    exact Submodule.add_mem _ (Submodule.subset_span (by simp))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · exact Submodule.subset_span (Or.inr (Or.inr (Or.inr rfl)))
  · rw [shift_shift_ex55Gen3b]
    exact Submodule.add_mem _ (Submodule.subset_span (by simp))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private noncomputable def ex55Part1 : Fin 4 → (Fin 5 → DualNumber F4) :=
  ![ex55Gen3a, inlF4 omegaF4 • ex55Gen3a, ex55Gen3aShift, inlF4 omegaF4 • ex55Gen3aShift]

private noncomputable def ex55Part2 : Fin 8 → (Fin 5 → DualNumber F4) :=
  ![uF4 • ex55Gen3a, (uF4 * inlF4 omegaF4) • ex55Gen3a,
    uF4 • ex55Gen3aShift, (uF4 * inlF4 omegaF4) • ex55Gen3aShift,
    ex55Gen3b, inlF4 omegaF4 • ex55Gen3b,
    ex55Gen3bShift, inlF4 omegaF4 • ex55Gen3bShift]

private noncomputable def ex55Part1Gray : Fin 4 → (Fin (2 * 2 * 5) → ZMod 2) :=
  fun k ↦ grayMap basisF4 5 (ex55Part1 k)

private noncomputable def ex55Part2Gray : Fin 8 → (Fin (2 * 2 * 5) → ZMod 2) :=
  fun k ↦ grayMap basisF4 5 (ex55Part2 k)

private lemma fin20_eq_blockIndexEquiv (idx : Fin (2 * 2 * 5)) :
    ∃ b : Fin 2, ∃ i : Fin 5, ∃ j : Fin 2, idx = blockIndexEquiv 2 5 ((b, i), j) := by
  obtain ⟨⟨⟨b, i⟩, j⟩, rfl⟩ := (blockIndexEquiv 2 5).surjective idx
  exact ⟨b, i, j, rfl⟩

private lemma grayMap_fin5_eq_of_coords (c : Fin 5 → DualNumber F4)
    (w : Fin (2 * 2 * 5) → ZMod 2)
    (h0s : basisF4.equivFun (c 0).snd = ![w 0, w 1])
    (h1s : basisF4.equivFun (c 1).snd = ![w 2, w 3])
    (h2s : basisF4.equivFun (c 2).snd = ![w 4, w 5])
    (h3s : basisF4.equivFun (c 3).snd = ![w 6, w 7])
    (h4s : basisF4.equivFun (c 4).snd = ![w 8, w 9])
    (h0a : basisF4.equivFun ((c 0).fst + (c 0).snd) = ![w 10, w 11])
    (h1a : basisF4.equivFun ((c 1).fst + (c 1).snd) = ![w 12, w 13])
    (h2a : basisF4.equivFun ((c 2).fst + (c 2).snd) = ![w 14, w 15])
    (h3a : basisF4.equivFun ((c 3).fst + (c 3).snd) = ![w 16, w 17])
    (h4a : basisF4.equivFun ((c 4).fst + (c 4).snd) = ![w 18, w 19]) :
    grayMap basisF4 5 c = w := by
  ext idx
  obtain ⟨b, i, j, rfl⟩ := fin20_eq_blockIndexEquiv idx
  rw [grayMap_basisF4_block]
  fin_cases b
  · change basisF4.equivFun (c i).snd j = w (blockIndexEquiv 2 5 ((0, i), j))
    fin_cases i <;> fin_cases j <;>
      first
      | exact congrFun h0s 0 | exact congrFun h0s 1
      | exact congrFun h1s 0 | exact congrFun h1s 1
      | exact congrFun h2s 0 | exact congrFun h2s 1
      | exact congrFun h3s 0 | exact congrFun h3s 1
      | exact congrFun h4s 0 | exact congrFun h4s 1
  · change basisF4.equivFun ((c i).fst + (c i).snd) j = w (blockIndexEquiv 2 5 ((1, i), j))
    fin_cases i <;> fin_cases j <;>
      first
      | exact congrFun h0a 0 | exact congrFun h0a 1
      | exact congrFun h1a 0 | exact congrFun h1a 1
      | exact congrFun h2a 0 | exact congrFun h2a 1
      | exact congrFun h3a 0 | exact congrFun h3a 1
      | exact congrFun h4a 0 | exact congrFun h4a 1

private lemma grayMap_fin5_u_eq_of_coords (c : Fin 5 → DualNumber F4)
    (w : Fin (2 * 2 * 5) → ZMod 2)
    (hfst : ∀ i : Fin 5, (c i).fst = 0)
    (hw : ∀ i j, w (blockIndexEquiv 2 5 ((1, i), j)) = w (blockIndexEquiv 2 5 ((0, i), j)))
    (h0s : basisF4.equivFun (c 0).snd = ![w 0, w 1])
    (h1s : basisF4.equivFun (c 1).snd = ![w 2, w 3])
    (h2s : basisF4.equivFun (c 2).snd = ![w 4, w 5])
    (h3s : basisF4.equivFun (c 3).snd = ![w 6, w 7])
    (h4s : basisF4.equivFun (c 4).snd = ![w 8, w 9]) :
    grayMap basisF4 5 c = w := by
  ext idx
  obtain ⟨b, i, j, rfl⟩ := fin20_eq_blockIndexEquiv idx
  rw [grayMap_basisF4_block]
  have hsnd : basisF4.equivFun (c i).snd j = w (blockIndexEquiv 2 5 ((0, i), j)) := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact congrFun h0s 0 | exact congrFun h0s 1
      | exact congrFun h1s 0 | exact congrFun h1s 1
      | exact congrFun h2s 0 | exact congrFun h2s 1
      | exact congrFun h3s 0 | exact congrFun h3s 1
      | exact congrFun h4s 0 | exact congrFun h4s 1
  fin_cases b
  · exact hsnd
  · simp only [hfst i, zero_add]
    rw [hsnd]
    exact (hw i j).symm

private lemma ex55Part1Gray_val :
    ex55Part1Gray = ![
      ![0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0]
    ] := by
  ext k : 1
  fin_cases k
  · refine grayMap_fin5_eq_of_coords (ex55Part1 0) _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [ex55Part1, ex55Gen3a] using basisF4_equivFun_zero
    · simpa [ex55Part1, ex55Gen3a, inlF4, onePlusU_def] using basisF4_equivFun_omega_sq
    · simpa [ex55Part1, ex55Gen3a, inlF4] using basisF4_equivFun_zero
    · simpa [ex55Part1, ex55Gen3a, onePlusU_def] using basisF4_equivFun_one
    · simpa [ex55Part1, ex55Gen3a] using basisF4_equivFun_zero
    · simpa [ex55Part1, ex55Gen3a] using basisF4_equivFun_one
    · simpa [ex55Part1, ex55Gen3a, inlF4, onePlusU_def, CharTwo.add_self_eq_zero] using
        basisF4_equivFun_zero
    · simpa [ex55Part1, ex55Gen3a, inlF4] using basisF4_equivFun_omega_sq
    · simpa [ex55Part1, ex55Gen3a, onePlusU_def, CharTwo.add_self_eq_zero] using
        basisF4_equivFun_zero
    · simpa [ex55Part1, ex55Gen3a] using basisF4_equivFun_zero
  · refine grayMap_fin5_eq_of_coords (ex55Part1 1) _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [ex55Part1, ex55Gen3a, inlF4] using basisF4_equivFun_zero
    · simpa [ex55Part1, ex55Gen3a, inlF4, onePlusU_def, omegaF4_mul_add_one] using
        basisF4_equivFun_one
    · simpa [ex55Part1, ex55Gen3a, inlF4] using basisF4_equivFun_zero
    · simpa [ex55Part1, ex55Gen3a, inlF4, onePlusU_def] using basisF4_equivFun_omega
    · simpa [ex55Part1, ex55Gen3a, inlF4] using basisF4_equivFun_zero
    · simpa [ex55Part1, ex55Gen3a, inlF4] using basisF4_equivFun_omega
    · simpa [ex55Part1, ex55Gen3a, inlF4, onePlusU_def, omegaF4_mul_add_one,
        CharTwo.add_self_eq_zero] using basisF4_equivFun_zero
    · simpa [ex55Part1, ex55Gen3a, inlF4, omegaF4_mul_add_one] using basisF4_equivFun_one
    · simpa [ex55Part1, ex55Gen3a, inlF4, onePlusU_def, CharTwo.add_self_eq_zero] using
        basisF4_equivFun_zero
    · simpa [ex55Part1, ex55Gen3a, inlF4] using basisF4_equivFun_zero
  · refine grayMap_fin5_eq_of_coords (ex55Part1 2) _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [ex55Part1, ex55Gen3aShift_eq] using basisF4_equivFun_zero
    · simpa [ex55Part1, ex55Gen3aShift_eq] using basisF4_equivFun_zero
    · simpa [ex55Part1, ex55Gen3aShift_eq, inlF4, onePlusU_def] using basisF4_equivFun_omega_sq
    · simpa [ex55Part1, ex55Gen3aShift_eq, inlF4] using basisF4_equivFun_zero
    · simpa [ex55Part1, ex55Gen3aShift_eq, onePlusU_def] using basisF4_equivFun_one
    · simpa [ex55Part1, ex55Gen3aShift_eq] using basisF4_equivFun_zero
    · simpa [ex55Part1, ex55Gen3aShift_eq] using basisF4_equivFun_one
    · simpa [ex55Part1, ex55Gen3aShift_eq, inlF4, onePlusU_def, CharTwo.add_self_eq_zero] using
        basisF4_equivFun_zero
    · simpa [ex55Part1, ex55Gen3aShift_eq, inlF4] using basisF4_equivFun_omega_sq
    · simpa [ex55Part1, ex55Gen3aShift_eq, onePlusU_def, CharTwo.add_self_eq_zero] using
        basisF4_equivFun_zero
  · refine grayMap_fin5_eq_of_coords (ex55Part1 3) _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [ex55Part1, ex55Gen3aShift_eq, inlF4] using basisF4_equivFun_zero
    · simpa [ex55Part1, ex55Gen3aShift_eq, inlF4] using basisF4_equivFun_zero
    · simpa [ex55Part1, ex55Gen3aShift_eq, inlF4, onePlusU_def, omegaF4_mul_add_one] using
        basisF4_equivFun_one
    · simpa [ex55Part1, ex55Gen3aShift_eq, inlF4] using basisF4_equivFun_zero
    · simpa [ex55Part1, ex55Gen3aShift_eq, inlF4, onePlusU_def] using basisF4_equivFun_omega
    · simpa [ex55Part1, ex55Gen3aShift_eq, inlF4] using basisF4_equivFun_zero
    · simpa [ex55Part1, ex55Gen3aShift_eq, inlF4] using basisF4_equivFun_omega
    · simpa [ex55Part1, ex55Gen3aShift_eq, inlF4, onePlusU_def, omegaF4_mul_add_one,
        CharTwo.add_self_eq_zero] using basisF4_equivFun_zero
    · simpa [ex55Part1, ex55Gen3aShift_eq, inlF4, omegaF4_mul_add_one] using basisF4_equivFun_one
    · simpa [ex55Part1, ex55Gen3aShift_eq, inlF4, onePlusU_def, CharTwo.add_self_eq_zero] using
        basisF4_equivFun_zero

private lemma ex55Part2Gray_val :
    ex55Part2Gray = ![
      ![1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0],
      ![1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0],
      ![0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1],
      ![0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0],
      ![1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0],
      ![1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0],
      ![0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1],
      ![0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0]
    ] := by
  ext k : 1
  fin_cases k
  · refine grayMap_fin5_u_eq_of_coords (ex55Part2 0) _
        (fun i ↦ by fin_cases i <;> simp [ex55Part2, ex55Gen3a, uF4]) (fun i j ↦ by
          fin_cases i <;> fin_cases j <;> decide) ?_ ?_ ?_ ?_ ?_
    · simpa [ex55Part2, ex55Gen3a, uF4] using basisF4_equivFun_one
    · simpa [ex55Part2, ex55Gen3a, uF4, inlF4, onePlusU_def] using basisF4_equivFun_omega_sq
    · simpa [ex55Part2, ex55Gen3a, uF4, inlF4] using basisF4_equivFun_omega_sq
    · simpa [ex55Part2, ex55Gen3a, uF4, onePlusU_def] using basisF4_equivFun_one
    · simpa [ex55Part2, ex55Gen3a, uF4] using basisF4_equivFun_zero
  · refine grayMap_fin5_u_eq_of_coords (ex55Part2 1) _
        (fun i ↦ by fin_cases i <;> simp [ex55Part2, ex55Gen3a, uF4, inlF4]) (fun i j ↦ by
          fin_cases i <;> fin_cases j <;> decide) ?_ ?_ ?_ ?_ ?_
    · simpa [ex55Part2, ex55Gen3a, uF4, inlF4] using basisF4_equivFun_omega
    · simpa [ex55Part2, ex55Gen3a, uF4, inlF4, onePlusU_def, omegaF4_mul_add_one] using
        basisF4_equivFun_one
    · simpa [ex55Part2, ex55Gen3a, uF4, inlF4, omegaF4_mul_add_one] using basisF4_equivFun_one
    · simpa [ex55Part2, ex55Gen3a, uF4, inlF4, onePlusU_def] using basisF4_equivFun_omega
    · simpa [ex55Part2, ex55Gen3a, uF4, inlF4] using basisF4_equivFun_zero
  · refine grayMap_fin5_u_eq_of_coords (ex55Part2 2) _
        (fun i ↦ by fin_cases i <;> simp [ex55Part2, ex55Gen3aShift_eq, uF4]) (fun i j ↦ by
          fin_cases i <;> fin_cases j <;> decide) ?_ ?_ ?_ ?_ ?_
    · simpa [ex55Part2, ex55Gen3aShift_eq, uF4] using basisF4_equivFun_zero
    · simpa [ex55Part2, ex55Gen3aShift_eq, uF4] using basisF4_equivFun_one
    · simpa [ex55Part2, ex55Gen3aShift_eq, uF4, inlF4, onePlusU_def] using
        basisF4_equivFun_omega_sq
    · simpa [ex55Part2, ex55Gen3aShift_eq, uF4, inlF4] using basisF4_equivFun_omega_sq
    · simpa [ex55Part2, ex55Gen3aShift_eq, uF4, onePlusU_def] using basisF4_equivFun_one
  · refine grayMap_fin5_u_eq_of_coords (ex55Part2 3) _
        (fun i ↦ by fin_cases i <;> simp [ex55Part2, ex55Gen3aShift_eq, uF4, inlF4])
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide) ?_ ?_ ?_ ?_ ?_
    · simpa [ex55Part2, ex55Gen3aShift_eq, uF4, inlF4] using basisF4_equivFun_zero
    · simpa [ex55Part2, ex55Gen3aShift_eq, uF4, inlF4] using basisF4_equivFun_omega
    · simpa [ex55Part2, ex55Gen3aShift_eq, uF4, inlF4, onePlusU_def, omegaF4_mul_add_one] using
        basisF4_equivFun_one
    · simpa [ex55Part2, ex55Gen3aShift_eq, uF4, inlF4, omegaF4_mul_add_one] using
        basisF4_equivFun_one
    · simpa [ex55Part2, ex55Gen3aShift_eq, uF4, inlF4, onePlusU_def] using basisF4_equivFun_omega
  · refine grayMap_fin5_u_eq_of_coords (ex55Part2 4) _
        (fun i ↦ by fin_cases i <;> simp [ex55Part2, ex55Gen3b, uF4]) (fun i j ↦ by
          fin_cases i <;> fin_cases j <;> decide) ?_ ?_ ?_ ?_ ?_
    · simpa [ex55Part2, ex55Gen3b, uF4] using basisF4_equivFun_one
    · simpa [ex55Part2, ex55Gen3b, uF4, inlF4] using basisF4_equivFun_omega
    · simpa [ex55Part2, ex55Gen3b, uF4, inlF4] using basisF4_equivFun_omega
    · simpa [ex55Part2, ex55Gen3b, uF4] using basisF4_equivFun_one
    · simpa [ex55Part2, ex55Gen3b, uF4] using basisF4_equivFun_zero
  · refine grayMap_fin5_u_eq_of_coords (ex55Part2 5) _
        (fun i ↦ by fin_cases i <;> simp [ex55Part2, ex55Gen3b, uF4, inlF4]) (fun i j ↦ by
          fin_cases i <;> fin_cases j <;> decide) ?_ ?_ ?_ ?_ ?_
    · simpa [ex55Part2, ex55Gen3b, uF4, inlF4] using basisF4_equivFun_omega
    · simpa [ex55Part2, ex55Gen3b, uF4, inlF4, omegaF4_mul_self] using
        basisF4_equivFun_omega_add_one
    · simpa [ex55Part2, ex55Gen3b, uF4, inlF4, omegaF4_mul_self] using
        basisF4_equivFun_omega_add_one
    · simpa [ex55Part2, ex55Gen3b, uF4, inlF4] using basisF4_equivFun_omega
    · simpa [ex55Part2, ex55Gen3b, uF4, inlF4] using basisF4_equivFun_zero
  · refine grayMap_fin5_u_eq_of_coords (ex55Part2 6) _
        (fun i ↦ by fin_cases i <;> simp [ex55Part2, ex55Gen3bShift_eq, uF4]) (fun i j ↦ by
          fin_cases i <;> fin_cases j <;> decide) ?_ ?_ ?_ ?_ ?_
    · simpa [ex55Part2, ex55Gen3bShift_eq, uF4] using basisF4_equivFun_zero
    · simpa [ex55Part2, ex55Gen3bShift_eq, uF4] using basisF4_equivFun_one
    · simpa [ex55Part2, ex55Gen3bShift_eq, uF4, inlF4] using basisF4_equivFun_omega
    · simpa [ex55Part2, ex55Gen3bShift_eq, uF4, inlF4] using basisF4_equivFun_omega
    · simpa [ex55Part2, ex55Gen3bShift_eq, uF4] using basisF4_equivFun_one
  · refine grayMap_fin5_u_eq_of_coords (ex55Part2 7) _
        (fun i ↦ by fin_cases i <;> simp [ex55Part2, ex55Gen3bShift_eq, uF4, inlF4])
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide) ?_ ?_ ?_ ?_ ?_
    · simpa [ex55Part2, ex55Gen3bShift_eq, uF4, inlF4] using basisF4_equivFun_zero
    · simpa [ex55Part2, ex55Gen3bShift_eq, uF4, inlF4] using basisF4_equivFun_omega
    · simpa [ex55Part2, ex55Gen3bShift_eq, uF4, inlF4, omegaF4_mul_self] using
        basisF4_equivFun_omega_add_one
    · simpa [ex55Part2, ex55Gen3bShift_eq, uF4, inlF4, omegaF4_mul_self] using
        basisF4_equivFun_omega_add_one
    · simpa [ex55Part2, ex55Gen3bShift_eq, uF4, inlF4] using basisF4_equivFun_omega

private lemma grayImage_example55Code3_eq_sup :
    grayImage basisF4 example55Code3 =
      Submodule.span (ZMod 2) (Set.range ex55Part1Gray) ⊔
        Submodule.span (ZMod 2) (Set.range ex55Part2Gray) := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, Submodule.restrictScalars_mem, example55Code3,
      Submodule.mem_span_insert] at hv
    rcases hv with ⟨r₁, w₁, hw₁, rfl⟩
    rw [Submodule.mem_span_insert] at hw₁; rcases hw₁ with ⟨r₂, w₂, hw₂, rfl⟩
    rw [Submodule.mem_span_insert] at hw₂; rcases hw₂ with ⟨r₃, w₃, hw₃, rfl⟩
    rw [Submodule.mem_span_singleton] at hw₃; rcases hw₃ with ⟨r₄, rfl⟩
    obtain ⟨a₁, b₁, c₁, d₁, rfl⟩ := dualNumber_F4_span_eq r₁
    obtain ⟨a₂, b₂, c₂, d₂, rfl⟩ := dualNumber_F4_span_eq r₂
    obtain ⟨a₃, b₃, c₃, d₃, rfl⟩ := dualNumber_F4_span_eq r₃
    obtain ⟨a₄, b₄, c₄, d₄, rfl⟩ := dualNumber_F4_span_eq r₄
    have h_u3b : uF4 • ex55Gen3b = 0 := by ext i <;> fin_cases i <;> simp [ex55Gen3b, uF4]
    have h_uw3b : (uF4 * inlF4 omegaF4) • ex55Gen3b = 0 := by
      ext i <;> fin_cases i <;> simp [ex55Gen3b, uF4, inlF4]
    have h_u3bs : uF4 • ex55Gen3bShift = 0 := by
      rw [ex55Gen3bShift_eq]
      ext i <;> fin_cases i <;> simp [uF4]
    have h_uw3bs : (uF4 * inlF4 omegaF4) • ex55Gen3bShift = 0 := by
      rw [ex55Gen3bShift_eq]
      ext i <;> fin_cases i <;> simp [uF4, inlF4]
    have hsplit : (a₁ • (1 : DualNumber F4) + b₁ • inlF4 omegaF4 + c₁ • uF4 +
        d₁ • (uF4 * inlF4 omegaF4)) • ex55Gen3a +
      ((a₂ • (1 : DualNumber F4) + b₂ • inlF4 omegaF4 + c₂ • uF4 +
        d₂ • (uF4 * inlF4 omegaF4)) • ex55Gen3aShift +
      ((a₃ • (1 : DualNumber F4) + b₃ • inlF4 omegaF4 + c₃ • uF4 +
        d₃ • (uF4 * inlF4 omegaF4)) • ex55Gen3b +
      (a₄ • (1 : DualNumber F4) + b₄ • inlF4 omegaF4 + c₄ • uF4 +
        d₄ • (uF4 * inlF4 omegaF4)) • ex55Gen3bShift)) =
      (a₁ • ex55Part1 0 + b₁ • ex55Part1 1 + a₂ • ex55Part1 2 + b₂ • ex55Part1 3) +
      (c₁ • ex55Part2 0 + d₁ • ex55Part2 1 + c₂ • ex55Part2 2 + d₂ • ex55Part2 3 +
        a₃ • ex55Part2 4 + b₃ • ex55Part2 5 + a₄ • ex55Part2 6 + b₄ • ex55Part2 7) := by
      simp only [ex55Part1, ex55Part2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, add_smul, smul_assoc,
        one_smul, h_u3b, h_uw3b, h_u3bs, h_uw3bs, smul_zero, add_zero]
      abel
    dsimp only [inlF4, uF4] at hsplit
    change grayMap basisF4 5 _ ∈ _
    rw [hsplit, map_add]
    refine Submodule.add_mem_sup ?_ ?_
    · simp only [map_add, map_smul]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))
    · simp only [map_add, map_smul]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨4, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨5, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨6, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨7, rfl⟩))
  · refine sup_le ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
      · exact ⟨ex55Gen3a, Submodule.subset_span (by simp), rfl⟩
      · exact ⟨inlF4 omegaF4 • ex55Gen3a,
          Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), rfl⟩
      · exact ⟨ex55Gen3aShift, Submodule.subset_span (by simp), rfl⟩
      · exact ⟨inlF4 omegaF4 • ex55Gen3aShift,
          Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), rfl⟩
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
      · exact ⟨uF4 • ex55Gen3a, Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), rfl⟩
      · exact ⟨(uF4 * inlF4 omegaF4) • ex55Gen3a,
          Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), rfl⟩
      · exact ⟨uF4 • ex55Gen3aShift, Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), rfl⟩
      · exact ⟨(uF4 * inlF4 omegaF4) • ex55Gen3aShift,
          Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), rfl⟩
      · exact ⟨ex55Gen3b, Submodule.subset_span (by simp), rfl⟩
      · exact ⟨inlF4 omegaF4 • ex55Gen3b,
          Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), rfl⟩
      · exact ⟨ex55Gen3bShift, Submodule.subset_span (by simp), rfl⟩
      · exact ⟨inlF4 omegaF4 • ex55Gen3bShift,
          Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), rfl⟩

private lemma ex55Part1_2_disjoint :
    Disjoint (Submodule.span (ZMod 2) (Set.range ex55Part1Gray))
      (Submodule.span (ZMod 2) (Set.range ex55Part2Gray)) := by
  rw [Submodule.disjoint_def]
  intro x hx1 hx2
  rw [Submodule.mem_span_range_iff_exists_fun] at hx1 hx2
  rcases hx1 with ⟨c1, rfl⟩; rcases hx2 with ⟨c2, hc2⟩
  have hfst_zero : ∀ (j : Fin 5) (r : Fin 2),
      (∑ i : Fin 4, c1 i • ex55Part1Gray i) (blockIndexEquiv 2 5 ((0, j), r)) +
        (∑ i : Fin 4, c1 i • ex55Part1Gray i) (blockIndexEquiv 2 5 ((1, j), r)) = 0 := by
    intro j r
    have h2 : ∀ k : Fin 8, ex55Part2Gray k (blockIndexEquiv 2 5 ((0, j), r)) =
        ex55Part2Gray k (blockIndexEquiv 2 5 ((1, j), r)) := by
      intro k
      rw [ex55Part2Gray_val]
      fin_cases k <;> fin_cases j <;> fin_cases r <;> decide
    have hsum0 : (∑ k : Fin 8, c2 k • ex55Part2Gray k) (blockIndexEquiv 2 5 ((0, j), r)) =
        (∑ k : Fin 8, c2 k • ex55Part2Gray k) (blockIndexEquiv 2 5 ((1, j), r)) := by
      simp only [Finset.sum_apply, Pi.smul_apply, h2]
    rw [← hc2, hsum0, CharTwo.add_self_eq_zero]
  have hc1_zero : c1 = 0 := by
    clear hc2 c2
    revert c1 hfst_zero
    rw [ex55Part1Gray_val]
    decide
  simp [hc1_zero]

private lemma ex55Part2Gray_linearIndependent :
    LinearIndependent (ZMod 2) ex55Part2Gray := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hc : ∀ idx : Fin (2 * 2 * 5), (∑ i : Fin 8, g i • ex55Part2Gray i) idx = 0 :=
    fun idx ↦ congrFun hg idx
  have hz2 : (2 : ZMod 2) = 0 := rfl
  have h0 : g 0 + g 1 + g 4 + g 5 = 0 := by
    have h := hc 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight,
      ex55Part2Gray_val] at h
    change g 0 * 1 + g 1 * 1 + g 2 * 0 + g 3 * 0 + g 4 * 1 + g 5 * 1 + g 6 * 0 + g 7 * 0 = 0
      at h
    simpa only [mul_one, mul_zero, add_zero, zero_add] using h
  have h1 : g 0 + g 4 = 0 := by
    have h := hc 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight,
      ex55Part2Gray_val] at h
    change g 0 * 1 + g 1 * 0 + g 2 * 0 + g 3 * 0 + g 4 * 1 + g 5 * 0 + g 6 * 0 + g 7 * 0 = 0
      at h
    simpa only [mul_one, mul_zero, add_zero, zero_add] using h
  have h2 : g 1 + g 2 + g 3 + g 4 + g 6 + g 7 = 0 := by
    have h := hc 2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight,
      ex55Part2Gray_val] at h
    change g 0 * 0 + g 1 * 1 + g 2 * 1 + g 3 * 1 + g 4 * 1 + g 5 * 0 + g 6 * 1 + g 7 * 1 = 0
      at h
    simpa only [mul_one, mul_zero, add_zero, zero_add] using h
  have h3 : g 0 + g 1 + g 2 + g 5 + g 6 = 0 := by
    have h := hc 3
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight,
      ex55Part2Gray_val] at h
    change g 0 * 1 + g 1 * 1 + g 2 * 1 + g 3 * 0 + g 4 * 0 + g 5 * 1 + g 6 * 1 + g 7 * 0 = 0
      at h
    simpa only [mul_one, mul_zero, add_zero, zero_add] using h
  have h4 : g 1 + g 3 + g 4 + g 6 = 0 := by
    have h := hc 4
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight,
      ex55Part2Gray_val] at h
    change g 0 * 0 + g 1 * 1 + g 2 * 0 + g 3 * 1 + g 4 * 1 + g 5 * 0 + g 6 * 1 + g 7 * 0 = 0
      at h
    simpa only [mul_one, mul_zero, add_zero, zero_add] using h
  have h5 : g 0 + g 1 + g 2 + g 3 + g 5 + g 7 = 0 := by
    have h := hc 5
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight,
      ex55Part2Gray_val] at h
    change g 0 * 1 + g 1 * 1 + g 2 * 1 + g 3 * 1 + g 4 * 0 + g 5 * 1 + g 6 * 0 + g 7 * 1 = 0
      at h
    simpa only [mul_one, mul_zero, add_zero, zero_add] using h
  have h8 : g 2 + g 3 + g 6 + g 7 = 0 := by
    have h := hc 8
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight,
      ex55Part2Gray_val] at h
    change g 0 * 0 + g 1 * 0 + g 2 * 1 + g 3 * 1 + g 4 * 0 + g 5 * 0 + g 6 * 1 + g 7 * 1 = 0
      at h
    simpa only [mul_one, mul_zero, add_zero, zero_add] using h
  have h9 : g 2 + g 6 = 0 := by
    have h := hc 9
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight,
      ex55Part2Gray_val] at h
    change g 0 * 0 + g 1 * 0 + g 2 * 1 + g 3 * 0 + g 4 * 0 + g 5 * 0 + g 6 * 1 + g 7 * 0 = 0
      at h
    simpa only [mul_one, mul_zero, add_zero, zero_add] using h
  have e0 : g 0 = 0 := by
    calc g 0 = (g 0 + g 1 + g 4 + g 5) + (g 0 + g 4) + (g 0 + g 1 + g 2 + g 5 + g 6) +
          (g 2 + g 6) + (2 : ZMod 2) * (-(g 0 + g 1 + g 2 + g 4 + g 5 + g 6)) := by ring
      _ = 0 := by rw [h0, h1, h3, h9, hz2]; ring
  have e4 : g 4 = 0 := by
    calc g 4 = (g 0 + g 4) - g 0 := by ring
      _ = 0 := by rw [h1, e0]; ring
  have e1 : g 1 = 0 := by
    calc g 1 = (g 1 + g 2 + g 3 + g 4 + g 6 + g 7) + (g 2 + g 3 + g 6 + g 7) - g 4 +
          (2 : ZMod 2) * (-(g 2 + g 3 + g 6 + g 7)) := by ring
      _ = 0 := by rw [h2, h8, e4, hz2]; ring
  have e5 : g 5 = 0 := by
    calc g 5 = (g 0 + g 1 + g 4 + g 5) - g 0 - g 1 - g 4 := by ring
      _ = 0 := by rw [h0, e0, e1, e4]; ring
  have e6 : g 6 = 0 := by
    calc g 6 = (g 0 + g 1 + g 2 + g 3 + g 5 + g 7) + (g 2 + g 3 + g 6 + g 7) -
          (g 0 + g 1 + g 5) + (2 : ZMod 2) * (-(g 2 + g 3 + g 7)) := by ring
      _ = 0 := by rw [h5, h8, e0, e1, e5, hz2]; ring
  have e2 : g 2 = 0 := by
    calc g 2 = (g 2 + g 6) - g 6 := by ring
      _ = 0 := by rw [h9, e6]; ring
  have e3 : g 3 = 0 := by
    calc g 3 = (g 1 + g 3 + g 4 + g 6) - g 1 - g 4 - g 6 := by ring
      _ = 0 := by rw [h4, e1, e4, e6]; ring
  have e7 : g 7 = 0 := by
    calc g 7 = (g 2 + g 3 + g 6 + g 7) - g 2 - g 3 - g 6 := by ring
      _ = 0 := by rw [h8, e2, e3, e6]; ring
  intro i
  fin_cases i <;> assumption

private lemma ex55Part2_min_norm (c2 : Fin 8 → ZMod 2) (hc2 : c2 ≠ 0) :
    4 ≤ hammingNorm (∑ k : Fin 8, c2 k • ex55Part2Gray k) := by
  let v : Fin (2 * 2 * 5) → ZMod 2 := ∑ k : Fin 8, c2 k • ex55Part2Gray k
  change 4 ≤ hammingNorm v
  have hrow_symm : ∀ (k : Fin 8) (j : Fin 10),
      ex55Part2Gray k ⟨j.1 + 10, by omega⟩ = ex55Part2Gray k ⟨j.1, by omega⟩ := by
    intro k j; rw [ex55Part2Gray_val]; fin_cases k <;> fin_cases j <;> decide
  have hrow_even : ∀ k : Fin 8,
      ex55Part2Gray k 0 + ex55Part2Gray k 2 + ex55Part2Gray k 4 +
        ex55Part2Gray k 6 + ex55Part2Gray k 8 = 0 := by
    intro k; rw [ex55Part2Gray_val]; fin_cases k <;> decide
  have hrow_odd : ∀ k : Fin 8,
      ex55Part2Gray k 1 + ex55Part2Gray k 3 + ex55Part2Gray k 5 +
        ex55Part2Gray k 7 + ex55Part2Gray k 9 = 0 := by
    intro k; rw [ex55Part2Gray_val]; fin_cases k <;> decide
  have hv_symm : ∀ j : Fin 10, v ⟨j.1 + 10, by omega⟩ = v ⟨j.1, by omega⟩ := by
    intro j
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hrow_symm]
  have hv_even : v 0 + v 2 + v 4 + v 6 + v 8 = 0 := by
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc (∑ k : Fin 8, c2 k * ex55Part2Gray k 0) + (∑ k : Fin 8, c2 k * ex55Part2Gray k 2) +
          (∑ k : Fin 8, c2 k * ex55Part2Gray k 4) + (∑ k : Fin 8, c2 k * ex55Part2Gray k 6) +
          (∑ k : Fin 8, c2 k * ex55Part2Gray k 8)
        = ∑ k : Fin 8, c2 k * (ex55Part2Gray k 0 + ex55Part2Gray k 2 + ex55Part2Gray k 4 +
            ex55Part2Gray k 6 + ex55Part2Gray k 8) := by
          simp only [mul_add, Finset.sum_add_distrib]
      _ = 0 := by simp [hrow_even]
  have hv_odd : v 1 + v 3 + v 5 + v 7 + v 9 = 0 := by
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc (∑ k : Fin 8, c2 k * ex55Part2Gray k 1) + (∑ k : Fin 8, c2 k * ex55Part2Gray k 3) +
          (∑ k : Fin 8, c2 k * ex55Part2Gray k 5) + (∑ k : Fin 8, c2 k * ex55Part2Gray k 7) +
          (∑ k : Fin 8, c2 k * ex55Part2Gray k 9)
        = ∑ k : Fin 8, c2 k * (ex55Part2Gray k 1 + ex55Part2Gray k 3 + ex55Part2Gray k 5 +
            ex55Part2Gray k 7 + ex55Part2Gray k 9) := by
          simp only [mul_add, Finset.sum_add_distrib]
      _ = 0 := by simp [hrow_odd]
  let S : Finset (Fin 10) := Finset.univ.filter fun j : Fin 10 ↦ v ⟨j.1, by omega⟩ ≠ 0
  have hnorm_eq : hammingNorm v = 2 * S.card := by
    let e : Fin 2 × Fin 10 ≃ Fin (2 * 2 * 5) :=
      { toFun := fun p ↦ ⟨p.1.1 * 10 + p.2.1, by have := p.1.2; have := p.2.2; omega⟩
        invFun := fun i ↦ (⟨i.1 / 10, by omega⟩, ⟨i.1 % 10, by omega⟩)
        left_inv := fun ⟨b, j⟩ ↦ by have := b.2; have := j.2; ext <;> dsimp <;> omega
        right_inv := fun i ↦ by ext; dsimp; omega }
    have he0 : ∀ j : Fin 10, e (0, j) = ⟨j.1, by omega⟩ := fun j ↦ Fin.ext (by simp [e])
    have he1 : ∀ j : Fin 10, e (1, j) = ⟨j.1 + 10, by omega⟩ :=
      fun j ↦ Fin.ext (by simp [e]; omega)
    simp only [hammingNorm, Finset.card_filter, S]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp_rw [he0, he1, hv_symm]
    exact (two_mul _).symm
  have hS_ge2 : 2 ≤ S.card := by
    by_contra hlt
    have hlt2 : S.card < 2 := not_le.mp hlt
    interval_cases hc : S.card
    · have hv0 : v = 0 := by
        have hzero : ∀ j : Fin 10, v ⟨j.1, by omega⟩ = 0 := by
          intro j
          by_contra hne
          have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
          rw [Finset.card_eq_zero.mp hc] at hmem
          cases hmem
        ext i
        by_cases hi : i.1 < 10
        · exact hzero ⟨i.1, hi⟩
        · have hidx : i = ⟨(i.1 - 10) + 10, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx, hv_symm ⟨i.1 - 10, by omega⟩]
          exact hzero ⟨i.1 - 10, by omega⟩
      exact hc2 (funext ((Fintype.linearIndependent_iff.mp ex55Part2Gray_linearIndependent) c2
        hv0))
    · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hc
      have hj₀_mem : j₀ ∈ S := by rw [hj₀]; exact Finset.mem_singleton_self j₀
      have hv_j0 : v ⟨j₀.1, by omega⟩ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
      have h_if : ∀ j : Fin 10,
          v ⟨j.1, by omega⟩ = if j = j₀ then v ⟨j₀.1, by omega⟩ else 0 := by
        intro j
        split_ifs with h
        · subst h; rfl
        · by_contra hne
          have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
          rw [hj₀, Finset.mem_singleton] at hmem
          exact h hmem
      have he0 : (0 : Fin (2 * 2 * 5)) = ⟨(0 : Fin 10).1, by omega⟩ := rfl
      have he1 : (1 : Fin (2 * 2 * 5)) = ⟨(1 : Fin 10).1, by omega⟩ := rfl
      have he2 : (2 : Fin (2 * 2 * 5)) = ⟨(2 : Fin 10).1, by omega⟩ := rfl
      have he3 : (3 : Fin (2 * 2 * 5)) = ⟨(3 : Fin 10).1, by omega⟩ := rfl
      have he4 : (4 : Fin (2 * 2 * 5)) = ⟨(4 : Fin 10).1, by omega⟩ := rfl
      have he5 : (5 : Fin (2 * 2 * 5)) = ⟨(5 : Fin 10).1, by omega⟩ := rfl
      have he6 : (6 : Fin (2 * 2 * 5)) = ⟨(6 : Fin 10).1, by omega⟩ := rfl
      have he7 : (7 : Fin (2 * 2 * 5)) = ⟨(7 : Fin 10).1, by omega⟩ := rfl
      have he8 : (8 : Fin (2 * 2 * 5)) = ⟨(8 : Fin 10).1, by omega⟩ := rfl
      have he9 : (9 : Fin (2 * 2 * 5)) = ⟨(9 : Fin 10).1, by omega⟩ := rfl
      rw [he0, he2, he4, he6, he8, h_if 0, h_if 2, h_if 4, h_if 6, h_if 8] at hv_even
      rw [he1, he3, he5, he7, he9, h_if 1, h_if 3, h_if 5, h_if 7, h_if 9] at hv_odd
      have hv0 : v ⟨j₀.1, by omega⟩ = 0 := by
        fin_cases j₀
        · simpa using hv_even
        · simpa using hv_odd
        · simpa using hv_even
        · simpa using hv_odd
        · simpa using hv_even
        · simpa using hv_odd
        · simpa using hv_even
        · simpa using hv_odd
        · simpa using hv_even
        · simpa using hv_odd
      exact hv_j0 hv0
  omega

/-- The binary Gray image of `example55Code3` has dimension `12`. -/
theorem finrank_grayImage_example55Code3 :
    Module.finrank (ZMod 2) (grayImage basisF4 example55Code3) = 12 := by
  rw [grayImage_example55Code3_eq_sup]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span (ZMod 2) (Set.range ex55Part1Gray))
    (Submodule.span (ZMod 2) (Set.range ex55Part2Gray))
  rw [ex55Part1_2_disjoint.eq_bot, finrank_bot, add_zero] at hdim
  have hli1 : LinearIndependent (ZMod 2) ex55Part1Gray := by
    rw [ex55Part1Gray_val, Fintype.linearIndependent_iff]; decide
  rw [hdim, finrank_span_eq_card hli1, finrank_span_eq_card ex55Part2Gray_linearIndependent,
    Fintype.card_fin, Fintype.card_fin]

/-- The binary Gray image of `example55Code3` is a `[20, 12, 4]_2` code (`hammingMinDist = 4`). -/
theorem hammingMinDist_grayImage_example55Code3 :
    Set.hammingMinDist (grayImage basisF4 example55Code3 : Set (Fin (2 * 2 * 5) → ZMod 2)) = 4 := by
  rw [linearCode_hammingMinDist_eq_sInf, grayImage_example55Code3_eq_sup]
  have hw_witness : hammingNorm (ex55Part2Gray 1 + ex55Part2Gray 5) = 4 := by
    rw [ex55Part2Gray_val]; decide
  have hw_mem : ex55Part2Gray 1 + ex55Part2Gray 5 ∈
      Submodule.span (ZMod 2) (Set.range ex55Part1Gray) ⊔
        Submodule.span (ZMod 2) (Set.range ex55Part2Gray) :=
    Submodule.mem_sup_right (Submodule.add_mem _
      (Submodule.subset_span ⟨1, rfl⟩) (Submodule.subset_span ⟨5, rfl⟩))
  have hw_ne : ex55Part2Gray 1 + ex55Part2Gray 5 ≠ 0 := by
    intro h0; rw [h0, hammingNorm_zero] at hw_witness; omega
  apply le_antisymm
  · exact Nat.sInf_le ⟨_, hw_mem, hw_ne, hw_witness⟩
  · refine le_csInf ⟨4, _, hw_mem, hw_ne, hw_witness⟩ ?_
    rintro d ⟨v, hv, hv0, rfl⟩
    rw [Submodule.mem_sup] at hv
    rcases hv with ⟨v1, hv1, v2, hv2, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hv1 hv2
    rcases hv1 with ⟨c1, rfl⟩; rcases hv2 with ⟨c2, rfl⟩
    by_cases hc1 : c1 = 0
    · subst hc1
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at hv0 ⊢
      exact ex55Part2_min_norm c2 (fun h ↦ hv0 (by simp [h]))
    · have hcount4 :
          4 ≤ ∑ j : Fin 5, ∑ r : Fin 2,
            if (∑ i : Fin 4, c1 i • ex55Part1Gray i) (blockIndexEquiv 2 5 ((0, j), r)) ≠
                (∑ i : Fin 4, c1 i • ex55Part1Gray i) (blockIndexEquiv 2 5 ((1, j), r))
            then 1 else 0 := by
        clear c2 hv0; revert c1 hc1; rw [ex55Part1Gray_val]; decide
      have h2_pair : ∀ (j : Fin 5) (r : Fin 2),
          (∑ i : Fin 8, c2 i • ex55Part2Gray i) (blockIndexEquiv 2 5 ((0, j), r)) =
            (∑ i : Fin 8, c2 i • ex55Part2Gray i) (blockIndexEquiv 2 5 ((1, j), r)) := by
        intro j r
        have hrow : ∀ k : Fin 8, ex55Part2Gray k (blockIndexEquiv 2 5 ((0, j), r)) =
            ex55Part2Gray k (blockIndexEquiv 2 5 ((1, j), r)) := by
          intro k
          rw [ex55Part2Gray_val]; fin_cases k <;> fin_cases j <;> fin_cases r <;> decide
        simp only [Finset.sum_apply, Pi.smul_apply, hrow]
      let f : Fin 5 → Fin 2 → Fin 2 → ℕ := fun j b r ↦
        if ((∑ i : Fin 4, c1 i • ex55Part1Gray i) + (∑ i : Fin 8, c2 i • ex55Part2Gray i))
          (blockIndexEquiv 2 5 ((b, j), r)) ≠ 0 then 1 else 0
      have hnorm_sum :
          hammingNorm ((∑ i : Fin 4, c1 i • ex55Part1Gray i) +
            (∑ i : Fin 8, c2 i • ex55Part2Gray i)) =
          ∑ j : Fin 5, ∑ r : Fin 2, ∑ b : Fin 2, f j b r := by
        simp only [hammingNorm, Finset.card_filter, f]
        rw [← Equiv.sum_comp (blockIndexEquiv 2 5), Fintype.sum_prod_type, Fintype.sum_prod_type,
          Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      rw [hnorm_sum]
      refine le_trans hcount4 (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦ ?_)
      split_ifs with hdiff
      · have hne : ((∑ i : Fin 4, c1 i • ex55Part1Gray i) + (∑ i : Fin 8, c2 i • ex55Part2Gray i))
            (blockIndexEquiv 2 5 ((0, j), r)) ≠ 0 ∨
          ((∑ i : Fin 4, c1 i • ex55Part1Gray i) + (∑ i : Fin 8, c2 i • ex55Part2Gray i))
            (blockIndexEquiv 2 5 ((1, j), r)) ≠ 0 := by
          by_contra hboth
          push Not at hboth
          rcases hboth with ⟨h0, h1⟩
          simp only [Pi.add_apply, h2_pair j r] at h0 h1
          exact hdiff (add_right_cancel (h0.trans h1.symm))
        rw [Fin.sum_univ_two]
        rcases hne with h0 | h1
        · have hf0 : f j 0 r = 1 := ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn)
          omega
        · have hf1 : f j 1 r = 1 := ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn)
          omega
      · exact Nat.zero_le _

end Length5Code

end Papers.arxiv_1712_02081
