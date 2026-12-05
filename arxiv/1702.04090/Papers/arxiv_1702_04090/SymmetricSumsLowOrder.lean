/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Kowalenko, "Generalized Cosecant
   Numbers and the Hurwitz Zeta Function", arXiv:1702.04090 (submitted 2017-02-14, updated
   2018-08-09), https://arxiv.org/abs/1702.04090. Original paper copyright (c) 2017 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1702_04090.SymmetricSums

/-!
# Low-Order Complementary Quadratic Symmetric Sums and Triple-Sum Identities

This module formalizes the explicit low-order complementary-index formulas $s(v, v - 3)$,
$s(v, v - 4)$, and $s(v, v - 5)$ (Eqs. (31) and (34)), together with the distinct-index and
inclusion-exclusion triple-sum decompositions (Eq. (32) and adjusted Eq. (33)) from Section 4 of
Victor Kowalenko, *Generalized Cosecant Numbers and the Hurwitz Zeta Function* (`arXiv:1702.04090`,
submitted 2017-02-14, updated 2018-08-09), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1702_04090.quadEsymm_sub_three`,
  `Papers.arxiv_1702_04090.quadEsymm_sub_four`,
  `Papers.arxiv_1702_04090.quadEsymm_sub_five`: explicit Hurwitz-zeta closed forms for
  $s(v, v - 3)$, $s(v, v - 4)$, and $s(v, v - 5)$ (Eqs. (31) and (34)).
- `Papers.arxiv_1702_04090.quadEsymm_sub_four_eq_sum_distinct`,
  `Papers.arxiv_1702_04090.quadEsymm_sub_four_eq_triple_sum`,
  `Papers.arxiv_1702_04090.quadEsymm_sub_four_ne_paper_eq14`: distinct-index and
  inclusion-exclusion triple-sum identities for $s(v, v - 4)$ (Eq. (32), adjusted Eq. (33) with
  $1/6$ vs $1/2$).

## Source correspondence

Compiled manuscript `main.tex` (Section 4, lines 560–587):
- Eqs. (31)–(34): `quadEsymm_sub_three`, `quadEsymm_sub_four`, `quadEsymm_sub_five`,
  `quadEsymm_sub_four_eq_sum_distinct`, `quadEsymm_sub_four_eq_triple_sum`,
  `quadEsymm_sub_four_ne_paper_eq14`.

## Formalization notes

- In Section 4, Eq. (33) (lines 575–578 of `main.tex`), the outer prefactor is printed as `1/2`
  instead of `1/6` (`quadEsymm_sub_four_eq_triple_sum`, `quadEsymm_sub_four_ne_paper_eq14`).
-/

@[expose] public section

namespace Papers.arxiv_1702_04090

private lemma invEvenPowSum_eq_zeta_sub_ofNat {v : ℕ} (hv1 : 1 ≤ v) (r : ℕ) :
    ((invEvenPowSum v r : ℚ) : ℂ) =
      riemannZeta ((2 * r : ℕ) : ℂ) - hurwitzZetaShift ((2 * r : ℕ) : ℂ) (v : ℝ) := by
  have hz := invEvenPowSum_eq_zeta_sub hv1 r
  simpa [Nat.cast_mul, Nat.cast_ofNat] using hz

private lemma gamma_nat_sq_cast {v : ℕ} (hv1 : 1 ≤ v) :
    ((v - 1).factorial : ℂ) ^ 2 = Complex.Gamma (v : ℂ) ^ 2 := by
  have hvC : (v : ℂ) = ((v - 1 : ℕ) : ℂ) + 1 := by
    rw [Nat.cast_sub hv1]; push_cast; ring
  rw [hvC, Complex.Gamma_nat_eq_factorial]

/-- Closed-form expression for $s(v, v - 3)$ in terms of $\zeta(2) - \zeta(2, v)$ and
$\zeta(4) - \zeta(4, v)$ for $3 \le v$. -/
theorem quadEsymm_sub_three {v : ℕ} (hv : 3 ≤ v) :
    (quadEsymm v (v - 3) : ℂ) =
      (Complex.Gamma (v : ℂ) ^ 2 / 2) *
        ((riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ)) ^ 2 -
          (riemannZeta 4 - hurwitzZetaShift 4 (v : ℝ))) := by
  have hv1 : 1 ≤ v := by omega
  have hrat := quadEsymm_sub_eq_sum_partitionMult (v := v) (ℓ := 3) (by decide) hv
  have hp : partitionMultFinset 2 = {![2, 0], ![0, 1]} := by
    ext m
    simp only [mem_partitionMultFinset_iff_sum, Fin.sum_univ_two, Fin.isValue, Finset.mem_insert,
      Finset.mem_singleton]
    have hm_iff : ∀ a b : ℕ, m = ![a, b] ↔ m 0 = a ∧ m 1 = b := fun a b ↦
      ⟨by rintro rfl; simp, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩
    rw [hm_iff 2 0, hm_iff 0 1]
    change (0 + 1) * m 0 + (1 + 1) * m 1 = 2 ↔ _
    omega
  rw [show 3 - 1 = 2 by decide, hp, Finset.sum_insert (by
    simp only [Finset.mem_singleton]; intro h; exact absurd (congrFun h 0) (by decide)),
    Finset.sum_singleton] at hrat
  simp only [partitionLength_def, Fin.sum_univ_two, Fin.prod_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_add] at hrat
  have hC := congrArg ((↑) : ℚ → ℂ) hrat
  push_cast at hC
  have hz1 : ((invEvenPowSum v (↑(0 : Fin 2) + 1) : ℚ) : ℂ) =
      riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ) := by
    simpa using invEvenPowSum_eq_zeta_sub_ofNat hv1 1
  have hz2 : ((invEvenPowSum v (↑(1 : Fin 2) + 1) : ℚ) : ℂ) =
      riemannZeta 4 - hurwitzZetaShift 4 (v : ℝ) := by
    simpa using invEvenPowSum_eq_zeta_sub_ofNat hv1 2
  rw [hC, hz1, hz2, gamma_nat_sq_cast hv1]
  norm_num [Nat.factorial]
  ring

/-- Closed-form expression for $s(v, v - 4)$ in terms of $\zeta(2k) - \zeta(2k, v)$
($k = 1, 2, 3$) for $4 \le v$. -/
theorem quadEsymm_sub_four {v : ℕ} (hv : 4 ≤ v) :
    (quadEsymm v (v - 4) : ℂ) =
      (Complex.Gamma (v : ℂ) ^ 2 / 6) *
        ((riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ)) ^ 3 -
          3 * (riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ)) *
            (riemannZeta 4 - hurwitzZetaShift 4 (v : ℝ)) +
          2 * (riemannZeta 6 - hurwitzZetaShift 6 (v : ℝ))) := by
  have hv1 : 1 ≤ v := by omega
  have hrat := quadEsymm_sub_eq_sum_partitionMult (v := v) (ℓ := 4) (by decide) hv
  have hp : partitionMultFinset 3 = {![3, 0, 0], ![1, 1, 0], ![0, 0, 1]} := by
    ext m
    simp only [mem_partitionMultFinset_iff_sum, Fin.sum_univ_three, Fin.isValue, Finset.mem_insert,
      Finset.mem_singleton]
    have hm_iff : ∀ a b c : ℕ, m = ![a, b, c] ↔ m 0 = a ∧ m 1 = b ∧ m 2 = c := fun a b c ↦
      ⟨by rintro rfl; simp, fun ⟨h0, h1, h2⟩ ↦ by ext i; fin_cases i <;> assumption⟩
    rw [hm_iff 3 0 0, hm_iff 1 1 0, hm_iff 0 0 1]
    change (0 + 1) * m 0 + (1 + 1) * m 1 + (2 + 1) * m 2 = 3 ↔ _
    omega
  rw [show 4 - 1 = 3 by decide, hp,
    Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> exact absurd (congrFun h 0) (by decide)),
    Finset.sum_insert (by
      simp only [Finset.mem_singleton]
      intro h; exact absurd (congrFun h 0) (by decide)),
    Finset.sum_singleton] at hrat
  simp only [partitionLength_def, Fin.sum_univ_three, Fin.prod_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hrat
  have hC := congrArg ((↑) : ℚ → ℂ) hrat
  push_cast at hC
  have hz1 : ((invEvenPowSum v (↑(0 : Fin 3) + 1) : ℚ) : ℂ) =
      riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ) := by
    simpa using invEvenPowSum_eq_zeta_sub_ofNat hv1 1
  have hz2 : ((invEvenPowSum v (↑(1 : Fin 3) + 1) : ℚ) : ℂ) =
      riemannZeta 4 - hurwitzZetaShift 4 (v : ℝ) := by
    simpa using invEvenPowSum_eq_zeta_sub_ofNat hv1 2
  have hz3 : ((invEvenPowSum v (↑(2 : Fin 3) + 1) : ℚ) : ℂ) =
      riemannZeta 6 - hurwitzZetaShift 6 (v : ℝ) := by
    simpa using invEvenPowSum_eq_zeta_sub_ofNat hv1 3
  rw [hC, hz1, hz2, hz3, gamma_nat_sq_cast hv1]
  norm_num [Nat.factorial]
  ring

/-- Closed-form expression for $s(v, v - 5)$ in terms of $\zeta(2k) - \zeta(2k, v)$
($k = 1, 2, 3, 4$) for $5 \le v$ (Eq. (34)). -/
theorem quadEsymm_sub_five {v : ℕ} (hv : 5 ≤ v) :
    (quadEsymm v (v - 5) : ℂ) =
      (Complex.Gamma (v : ℂ) ^ 2 / 24) *
        ((riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ)) ^ 4 -
          6 * (riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ)) ^ 2 *
            (riemannZeta 4 - hurwitzZetaShift 4 (v : ℝ)) +
          3 * (riemannZeta 4 - hurwitzZetaShift 4 (v : ℝ)) ^ 2 +
          8 * (riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ)) *
            (riemannZeta 6 - hurwitzZetaShift 6 (v : ℝ)) -
          6 * (riemannZeta 8 - hurwitzZetaShift 8 (v : ℝ))) := by
  have hv1 : 1 ≤ v := by omega
  have hrat := quadEsymm_sub_eq_sum_partitionMult (v := v) (ℓ := 5) (by decide) hv
  have hp : partitionMultFinset 4 =
      {![4, 0, 0, 0], ![2, 1, 0, 0], ![1, 0, 1, 0], ![0, 2, 0, 0], ![0, 0, 0, 1]} := by
    ext m
    simp only [mem_partitionMultFinset_iff_sum, Fin.sum_univ_four, Fin.isValue, Finset.mem_insert,
      Finset.mem_singleton]
    have hm_iff : ∀ a b c d : ℕ, m = ![a, b, c, d] ↔
        m 0 = a ∧ m 1 = b ∧ m 2 = c ∧ m 3 = d := fun a b c d ↦
      ⟨by rintro rfl; simp, fun ⟨h0, h1, h2, h3⟩ ↦ by ext i; fin_cases i <;> assumption⟩
    rw [hm_iff 4 0 0 0, hm_iff 2 1 0 0, hm_iff 1 0 1 0, hm_iff 0 2 0 0, hm_iff 0 0 0 1]
    change (0 + 1) * m 0 + (1 + 1) * m 1 + (2 + 1) * m 2 + (3 + 1) * m 3 = 4 ↔ _
    constructor
    · intro h
      have hm3 : m 3 ≤ 1 := by omega
      have hm2 : m 2 ≤ 1 := by omega
      have hm1 : m 1 ≤ 2 := by omega
      have hm0 : m 0 ≤ 4 := by omega
      interval_cases h3 : m 3 <;> interval_cases h2 : m 2 <;>
        interval_cases h1 : m 1 <;> interval_cases h0 : m 0 <;> simp_all
    · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
        ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩) <;> simp [h0, h1, h2, h3]
  rw [show 5 - 1 = 4 by decide, hp,
    Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h | h) <;> exact absurd (congrFun h 0) (by decide)),
    Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;> exact absurd (congrFun h 0) (by decide)),
    Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> exact absurd (congrFun h 0) (by decide)),
    Finset.sum_insert (by
      simp only [Finset.mem_singleton]
      intro h; exact absurd (congrFun h 1) (by decide)),
    Finset.sum_singleton] at hrat
  simp only [partitionLength_def, Fin.sum_univ_four, Fin.prod_univ_four, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hrat
  have hC := congrArg ((↑) : ℚ → ℂ) hrat
  push_cast at hC
  have hz1 : ((invEvenPowSum v (↑(0 : Fin 4) + 1) : ℚ) : ℂ) =
      riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ) := by
    simpa using invEvenPowSum_eq_zeta_sub_ofNat hv1 1
  have hz2 : ((invEvenPowSum v (↑(1 : Fin 4) + 1) : ℚ) : ℂ) =
      riemannZeta 4 - hurwitzZetaShift 4 (v : ℝ) := by
    simpa using invEvenPowSum_eq_zeta_sub_ofNat hv1 2
  have hz3 : ((invEvenPowSum v (↑(2 : Fin 4) + 1) : ℚ) : ℂ) =
      riemannZeta 6 - hurwitzZetaShift 6 (v : ℝ) := by
    simpa using invEvenPowSum_eq_zeta_sub_ofNat hv1 3
  have hz4 : ((invEvenPowSum v (↑(3 : Fin 4) + 1) : ℚ) : ℂ) =
      riemannZeta 8 - hurwitzZetaShift 8 (v : ℝ) := by
    simpa using invEvenPowSum_eq_zeta_sub_ofNat hv1 4
  rw [hC, hz1, hz2, hz3, hz4, gamma_nat_sq_cast hv1]
  norm_num [Nat.factorial]
  ring

/-- Distinct-index triple sum formula for $s(v, v - 4)$ (Eq. (32)), valid for
$4 \le v$. -/
theorem quadEsymm_sub_four_eq_sum_distinct {v : ℕ} (hv : 4 ≤ v) :
    (quadEsymm v (v - 4) : ℝ) =
      (Real.Gamma (v : ℝ) ^ 2 / 6) *
        ∑ f ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc 1 (v - 1)).filter Function.Injective,
          1 / (((f 0 : ℝ) ^ 2) * ((f 1 : ℝ) ^ 2) * ((f 2 : ℝ) ^ 2)) := by
  have h := quadEsymm_sub_eq_gamma_sum_injective (v := v) (ℓ := 4) (by decide) hv
  rw [show 4 - 1 = 3 by decide] at h
  rw [h]
  have hfac : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac]
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Fin.prod_univ_three]
  ring

/-- Adjusted inclusion-exclusion triple-sum formula for $s(v, v - 4)$ (Eq. (33)),
with outer prefactor $1/6$ rather than $1/2$. -/
theorem quadEsymm_sub_four_eq_triple_sum {v : ℕ} (hv : 4 ≤ v) :
    (quadEsymm v (v - 4) : ℝ) =
      (Real.Gamma (v : ℝ) ^ 2 / 6) *
        ((∑ j1 ∈ Finset.Icc 1 (v - 1), ∑ j2 ∈ Finset.Icc 1 (v - 1),
            ∑ j3 ∈ Finset.Icc 1 (v - 1), 1 / ((j1 : ℝ) ^ 2 * (j2 : ℝ) ^ 2 * (j3 : ℝ) ^ 2)) -
          3 * (∑ j1 ∈ Finset.Icc 1 (v - 1), ∑ j2 ∈ Finset.Icc 1 (v - 1),
            1 / ((j1 : ℝ) ^ 4 * (j2 : ℝ) ^ 2)) +
          2 * (∑ j1 ∈ Finset.Icc 1 (v - 1), 1 / ((j1 : ℝ) ^ 6))) := by
  have hv1 : 1 ≤ v := by omega
  have hC := quadEsymm_sub_four hv
  have hC_re := congrArg Complex.re hC
  have hLHS : (quadEsymm v (v - 4) : ℂ).re = (quadEsymm v (v - 4) : ℝ) := by
    norm_cast
  have hz1 : riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ) =
      ((∑ j ∈ Finset.Icc 1 (v - 1), 1 / (j : ℝ) ^ 2 : ℝ) : ℂ) := by
    have hz := invEvenPowSum_eq_zeta_sub hv1 1
    norm_num [invEvenPowSum_def] at hz
    simpa using hz.symm
  have hz2 : riemannZeta 4 - hurwitzZetaShift 4 (v : ℝ) =
      ((∑ j ∈ Finset.Icc 1 (v - 1), 1 / (j : ℝ) ^ 4 : ℝ) : ℂ) := by
    have hz := invEvenPowSum_eq_zeta_sub hv1 2
    norm_num [invEvenPowSum_def] at hz
    simpa using hz.symm
  have hz3 : riemannZeta 6 - hurwitzZetaShift 6 (v : ℝ) =
      ((∑ j ∈ Finset.Icc 1 (v - 1), 1 / (j : ℝ) ^ 6 : ℝ) : ℂ) := by
    have hz := invEvenPowSum_eq_zeta_sub hv1 3
    norm_num [invEvenPowSum_def] at hz
    simpa using hz.symm
  have hgam : Complex.Gamma (v : ℂ) = (Real.Gamma (v : ℝ) : ℂ) := by
    simpa using Complex.Gamma_ofReal (v : ℝ)
  rw [hz1, hz2, hz3, hgam] at hC_re
  have hRHS :
      ((Real.Gamma (v : ℝ) : ℂ) ^ 2 / 6 *
          (((∑ j ∈ Finset.Icc 1 (v - 1), 1 / (j : ℝ) ^ 2 : ℝ) : ℂ) ^ 3 -
            3 * ((∑ j ∈ Finset.Icc 1 (v - 1), 1 / (j : ℝ) ^ 2 : ℝ) : ℂ) *
              ((∑ j ∈ Finset.Icc 1 (v - 1), 1 / (j : ℝ) ^ 4 : ℝ) : ℂ) +
            2 * ((∑ j ∈ Finset.Icc 1 (v - 1), 1 / (j : ℝ) ^ 6 : ℝ) : ℂ))).re =
        (Real.Gamma (v : ℝ) ^ 2 / 6) *
          ((∑ j ∈ Finset.Icc 1 (v - 1), 1 / (j : ℝ) ^ 2) ^ 3 -
            3 * (∑ j ∈ Finset.Icc 1 (v - 1), 1 / (j : ℝ) ^ 2) *
              (∑ j ∈ Finset.Icc 1 (v - 1), 1 / (j : ℝ) ^ 4) +
            2 * (∑ j ∈ Finset.Icc 1 (v - 1), 1 / (j : ℝ) ^ 6)) := by
    norm_cast
  rw [hLHS, hRHS] at hC_re
  rw [hC_re]
  let S2 := ∑ j ∈ Finset.Icc 1 (v - 1), 1 / (j : ℝ) ^ 2
  let S4 := ∑ j ∈ Finset.Icc 1 (v - 1), 1 / (j : ℝ) ^ 4
  have h3 : (∑ j1 ∈ Finset.Icc 1 (v - 1), ∑ j2 ∈ Finset.Icc 1 (v - 1),
      ∑ j3 ∈ Finset.Icc 1 (v - 1), 1 / ((j1 : ℝ) ^ 2 * (j2 : ℝ) ^ 2 * (j3 : ℝ) ^ 2)) = S2 ^ 3 := by
    simp only [S2]
    have hstep1 : ∀ j1 j2 : ℕ, ∑ j3 ∈ Finset.Icc 1 (v - 1),
        1 / ((j1 : ℝ) ^ 2 * (j2 : ℝ) ^ 2 * (j3 : ℝ) ^ 2) =
        (1 / ((j1 : ℝ) ^ 2 * (j2 : ℝ) ^ 2)) * ∑ j3 ∈ Finset.Icc 1 (v - 1), 1 / (j3 : ℝ) ^ 2 := by
      intro j1 j2; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j3 _ ↦ by ring
    simp_rw [hstep1, ← Finset.sum_mul]
    have hstep2 : ∀ j1 : ℕ, ∑ j2 ∈ Finset.Icc 1 (v - 1),
        1 / ((j1 : ℝ) ^ 2 * (j2 : ℝ) ^ 2) =
        (1 / (j1 : ℝ) ^ 2) * ∑ j2 ∈ Finset.Icc 1 (v - 1), 1 / (j2 : ℝ) ^ 2 := by
      intro j1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j2 _ ↦ by ring
    simp_rw [hstep2, ← Finset.sum_mul]
    ring
  have h2 : (∑ j1 ∈ Finset.Icc 1 (v - 1), ∑ j2 ∈ Finset.Icc 1 (v - 1),
      1 / ((j1 : ℝ) ^ 4 * (j2 : ℝ) ^ 2)) = S2 * S4 := by
    simp only [S2, S4]
    have hstep : ∀ j1 : ℕ, ∑ j2 ∈ Finset.Icc 1 (v - 1),
        1 / ((j1 : ℝ) ^ 4 * (j2 : ℝ) ^ 2) =
        (1 / (j1 : ℝ) ^ 4) * ∑ j2 ∈ Finset.Icc 1 (v - 1), 1 / (j2 : ℝ) ^ 2 := by
      intro j1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j2 _ ↦ by ring
    simp_rw [hstep, ← Finset.sum_mul]
    ring
  dsimp only [S2, S4] at h3 h2
  rw [h3, h2]
  ring

/-- Counterexample witnessing the $1/2$ vs $1/6$ prefactor discrepancy in Eq. (33) at
`v = 4`: `quadEsymm 4 0 = 1`, while the literal Eq. (33) RHS equals `3`. -/
theorem quadEsymm_sub_four_ne_paper_eq14 :
    (Real.Gamma (4 : ℝ) ^ 2 / 2) *
        ((∑ j1 ∈ Finset.Icc 1 (4 - 1 : ℕ), ∑ j2 ∈ Finset.Icc 1 (4 - 1 : ℕ),
            ∑ j3 ∈ Finset.Icc 1 (4 - 1 : ℕ), 1 / ((j1 : ℝ) ^ 2 * (j2 : ℝ) ^ 2 * (j3 : ℝ) ^ 2)) -
          3 * (∑ j1 ∈ Finset.Icc 1 (4 - 1 : ℕ), ∑ j2 ∈ Finset.Icc 1 (4 - 1 : ℕ),
            1 / ((j1 : ℝ) ^ 4 * (j2 : ℝ) ^ 2)) +
          2 * (∑ j1 ∈ Finset.Icc 1 (4 - 1 : ℕ), 1 / ((j1 : ℝ) ^ 6))) ≠
      (quadEsymm 4 (4 - 4) : ℝ) := by
  have h := quadEsymm_sub_four_eq_triple_sum (v := 4) le_rfl
  have hq : (quadEsymm 4 (4 - 4) : ℝ) = 1 := by simp [quadEsymm_zero_right]
  rw [hq] at h ⊢
  intro heq
  have h1 : Real.Gamma (4 : ℝ) ^ 2 / 6 *
      ((∑ j1 ∈ Finset.Icc 1 (4 - 1 : ℕ), ∑ j2 ∈ Finset.Icc 1 (4 - 1 : ℕ),
          ∑ j3 ∈ Finset.Icc 1 (4 - 1 : ℕ), 1 / ((j1 : ℝ) ^ 2 * (j2 : ℝ) ^ 2 * (j3 : ℝ) ^ 2)) -
        3 * (∑ j1 ∈ Finset.Icc 1 (4 - 1 : ℕ), ∑ j2 ∈ Finset.Icc 1 (4 - 1 : ℕ),
          1 / ((j1 : ℝ) ^ 4 * (j2 : ℝ) ^ 2)) +
        2 * (∑ j1 ∈ Finset.Icc 1 (4 - 1 : ℕ), 1 / ((j1 : ℝ) ^ 6))) = 1 := h.symm
  linarith

end Papers.arxiv_1702_04090

end
