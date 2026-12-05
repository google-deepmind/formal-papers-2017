module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Attan, Donatien Gaparayi, A. Nourou
   Issa, "Another super-identity equivalent to the Hom-Malcev super-identity", arXiv:1708.03349v1
   (https://arxiv.org/abs/1708.03349). Copyright (c) 2017 Sylvain Attan, Donatien Gaparayi,
   A. Nourou Issa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1708_03349.Lemmas

/-!
# Main Theorem: Equivalence with the Alternative Hom-Malcev Super-Identity

Formalization of Theorem 1.1 (Eq. (3)), the Section 1 equivalence discussion (Eqs. (3)–(5)),
the full Section 3 proof (Eqs. (13)–(16)), the derivations `Eq. (5) → Eq. (4)` and
`Eq. (3) → Eq. (4)`, the sharp characterization
`Eq. (4) ∧ SatisfiesHomMalcevPairSymmetry ↔ Eq. (5)`, the untwisted and purely even
specializations from Section 1, and an explicit nontrivial `(1 | 1)`-dimensional witness for
Sylvain Attan, Donatien Gaparayi, and A. Nourou Issa,
*Another super-identity equivalent to the Hom-Malcev super-identity* (`arXiv:1708.03349v1`).

## Main declarations

- `Papers.arxiv_1708_03349.theorem1_1_forward_of_alt`: derivation of Eq. (3) from Lemma 2.8
  (Eq. (11)) and Eq. (13) (`main.tex` lines 339–350).
- `Papers.arxiv_1708_03349.converse_step_as1`, `Papers.arxiv_1708_03349.converse_step_as2`,
  `Papers.arxiv_1708_03349.converse_step_as3`, `Papers.arxiv_1708_03349.theorem1_1_converse_alt`:
  derivation of Eq. (5) from Eq. (3) via Eqs. (14)–(16) (`main.tex` lines 353–395).
- `Papers.arxiv_1708_03349.altIdentity_imp_homMalcevIdentity`,
  `Papers.arxiv_1708_03349.mainSuperIdentity_imp_homMalcevIdentity`: derivations
  `Eq. (5) → Eq. (4)` and `Eq. (3) → Eq. (4)`.
- `Papers.arxiv_1708_03349.SatisfiesHomMalcevPairSymmetry`,
  `Papers.arxiv_1708_03349.homMalcevIdentity_and_pairSymmetry_iff_altIdentity`: sharp
  characterization bridging Eq. (4) and Eq. (5).
- `Papers.arxiv_1708_03349.theorem1_1_equiv`: equivalence `Eq. (3) ↔ Eq. (5)` in any super
  anticommutative Hom-superalgebra over a characteristic-zero domain with torsion-free module
  (in particular over any field of characteristic zero).
- `Papers.arxiv_1708_03349.malcevSuperalgebra_superIdentity_iff`,
  `Papers.arxiv_1708_03349.homMalcevAlgebra_even_superIdentity_of_alt`: Section 1
  specializations to `α = id` and to even elements `M₀` (`main.tex` lines 93–102).
- `Papers.arxiv_1708_03349.affineWitness_satisfiesMainSuperIdentity`: instantiation of
  Theorem 1.1 on a concrete non-abelian `(1 | 1)`-dimensional Hom-Malcev superalgebra over `ℚ`
  with non-identity twist.

## Source correspondence

- `main.tex` (`arXiv:1708.03349v1`):
  - Theorem 1.1 (Eq. (3), lines 71–79) and the unnumbered "Moreover..." equivalence paragraph
    (Eqs. (4)–(5), lines 80–91): `theorem1_1_forward_of_alt`, `theorem1_1_converse_alt`,
    `theorem1_1_equiv`, `homMalcevIdentity_and_pairSymmetry_iff_altIdentity`.
  - Section 1 specializations, lines 93–102: `malcevSuperalgebra_superIdentity_iff`,
    `homMalcevAlgebra_even_superIdentity_of_alt`.
  - Section 3 proof steps (Eqs. (13)–(16)), lines 338–395: `converse_step_as1`,
    `converse_step_as2`, `converse_step_as3`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `Papers.arxiv_1708_03349.Counterexample` for the
counterexample showing that Definition 2.3 (Eq. (4)) alone does not imply Eq. (5) or Eq. (3)
claimed in Theorem 1.1 and the subsequent "Moreover..." paragraph (`main.tex` lines 71–91).
-/

@[expose] public section

namespace Papers.arxiv_1708_03349

open Superalgebra

universe u v

/-! ### Koszul Sign Helpers for Section 3 -/

private lemma ks_fwd_1 (l i j k : ZMod 2) :
    koszulSign i l * koszulSign i (l + j + k) = koszulSign i (j + k) := by
  revert l i j k; decide

private lemma ks_fwd_2 (l i j k : ZMod 2) :
    koszulSign l (i + j + k) * koszulSign (i + j + k) l = 1 := by
  revert l i j k; decide

private lemma ks_as1_1 (l i j k : ZMod 2) :
    koszulSign (l + i) (j + k) * koszulSign i (j + k) = koszulSign l (j + k) := by
  revert l i j k; decide

private lemma ks_as1_2 (l i j k : ZMod 2) :
    koszulSign (l + i) (j + k) * (koszulSign i (j + k) * koszulSign l (j + k)) = 1 := by
  revert l i j k; decide

private lemma ks_as1_3 (l i j k : ZMod 2) :
    koszulSign (l + i) (j + k) * (koszulSign (j + k) (i + l) * koszulSign (j + k) (l + i)) =
      koszulSign (j + k) (i + l) := by
  revert l i j k; decide

private lemma ks_cb_1 (l i j k : ZMod 2) :
    koszulSign (j + k) (i + l) * koszulSign (j + k) (l + i) = 1 := by
  revert l i j k; decide

private lemma ks_cb_2 (l i j k : ZMod 2) :
    koszulSign k (i + j) * koszulSign l (i + k) * koszulSign (k + i) (l + j) =
      koszulSign i (j + k) := by
  revert l i j k; decide

private lemma ks_cb_3 (l i j k : ZMod 2) :
    koszulSign k (i + j + l) * koszulSign k l = koszulSign k (i + j) := by
  revert l i j k; decide

section SharedMainHelpers
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [HomSuperalgebra R ℳ]

private lemma units_smul_mul_left' (u : ℤˣ) (x y : M) :
    HomSuperalgebra.mul ℳ (u • x) y = u • HomSuperalgebra.mul ℳ x y := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_mul_right' (u : ℤˣ) (x y : M) :
    HomSuperalgebra.mul ℳ x (u • y) = u • HomSuperalgebra.mul ℳ x y := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_homSuperJacobian_left' (u : ℤˣ) (i j k : ZMod 2) (x y z : M) :
    homSuperJacobian ℳ i j k (u • x) y z = u • homSuperJacobian ℳ i j k x y z := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [homSuperJacobian_neg_left]

private lemma units_smul_homSuperJacobian_right' (u : ℤˣ) (i j k : ZMod 2) (x y z : M) :
    homSuperJacobian ℳ i j k x y (u • z) = u • homSuperJacobian ℳ i j k x y z := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [homSuperJacobian_neg_right]

end SharedMainHelpers

/-! ### Section 3, Part 1: Forward Direction (Eq. (5) → Eq. (3)) -/

section ForwardDirection
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [HomSuperalgebra R ℳ]
variable [IsSuperAnticommutative R ℳ]

/-- First half of Theorem 1.1 (Eq. (3), `main.tex` lines 71–79 and 339–350): in any super
anticommutative Hom-superalgebra over a characteristic-zero domain `R` (with torsion-free
underlying module `M`) satisfying the alternative Hom-Malcev super-identity (Eq. (5)), the
super-identity Eq. (3) holds for all homogeneous elements `w, x, y, z`. -/
theorem theorem1_1_forward_of_alt [NoZeroDivisors R] [CharZero R] [Module.IsTorsionFree R M]
    (halt : SatisfiesHomMalcevAltIdentity ℳ) :
    SatisfiesMainSuperIdentity ℳ := by
  intro l i j k w x y z hw hx hy hz
  have hs7 := homSuperJacobian_mul_twist_eq_add_auxG ℳ l i j k w x y z
  have hs5 := lemma2_8_eq_s5 ℳ halt hw hx hy hz
  rw [hs5] at hs7
  rw [IsSuperAnticommutative.mul_skew (HomSuperalgebra.twist_twist_mem ℳ hx)
        (homSuperJacobian_mem ℳ hw hy hz),
      IsSuperAnticommutative.mul_skew (homSuperJacobian_mem ℳ hx hy hz)
        (HomSuperalgebra.twist_twist_mem ℳ hw)] at hs7
  simp only [smul_neg, smul_smul, ks_fwd_1, ks_fwd_2, one_smul] at hs7
  have hneg :
      -(homSuperJacobian ℳ (l + i) j k
          (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z)) =
        -(koszulSign i (j + k) •
            HomSuperalgebra.mul ℳ (homSuperJacobian ℳ l j k w y z)
              (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x))) +
          -(HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w))
              (homSuperJacobian ℳ i j k x y z)) +
          (2 : R) • (koszulSign (j + k) (i + l) •
            homSuperJacobian ℳ (j + k) l i
              (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ w)
              (HomSuperalgebra.twist ℳ x)) := by
    apply sub_eq_zero.mp
    have h0 := sub_eq_zero.mpr hs7
    calc _ - _ =
          homSuperJacobian ℳ (l + i) j k
              (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) -
            (-(koszulSign i (j + k) •
                HomSuperalgebra.mul ℳ (homSuperJacobian ℳ l j k w y z)
                  (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x))) +
              -(HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w))
                  (homSuperJacobian ℳ i j k x y z)) +
              (2 : R) • (homSuperJacobian ℳ (l + i) j k
                  (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y)
                  (HomSuperalgebra.twist ℳ z) +
                koszulSign (j + k) (l + i) •
                  homSuperJacobian ℳ (j + k) l i
                    (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ w)
                    (HomSuperalgebra.twist ℳ x))) := by
          rw [add_comm i l, smul_add, two_smul, two_smul]
          simp only [sub_eq_add_neg, neg_add, neg_neg]
          abel
      _ = 0 := h0
  have hpos := congrArg (- ·) hneg
  rw [neg_neg] at hpos
  rw [hpos]
  abel

end ForwardDirection

/-! ### Section 3, Part 2: Converse Direction (Eq. (3) → Eq. (5)) -/

section ConverseDirection
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [HomSuperalgebra R ℳ]
variable [IsSuperAnticommutative R ℳ]

/-- Eq. (14) (`main.tex` lines 354–358): cyclic-shift reformulation of Eq. (3) placing `w * x`
in the third argument of `J̃_M`. -/
theorem converse_step_as1 (hs1 : SatisfiesMainSuperIdentity ℳ)
    {l i j k : ZMod 2} {w x y z : M}
    (hw : w ∈ ℳ l) (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    homSuperJacobian ℳ j k (l + i)
        (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ w x) =
      koszulSign l (j + k) •
          HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w))
            (homSuperJacobian ℳ j k i y z x) +
        HomSuperalgebra.mul ℳ (homSuperJacobian ℳ j k l y z w)
          (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x)) -
        (2 : R) • (koszulSign (j + k) (i + l) •
          homSuperJacobian ℳ l i (j + k)
            (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ x)
            (HomSuperalgebra.mul ℳ y z)) := by
  have h := hs1 hw hx hy hz
  rw [homSuperJacobian_cycle_left ℳ (HomSuperalgebra.mul_mem_grading hw hx)
        (HomSuperalgebra.twist_mem_grading hy) (HomSuperalgebra.twist_mem_grading hz),
      homSuperJacobian_cycle_left ℳ hx hy hz,
      homSuperJacobian_cycle_left ℳ hw hy hz,
      homSuperJacobian_cycle_left ℳ (HomSuperalgebra.mul_mem_grading hy hz)
        (HomSuperalgebra.twist_mem_grading hw) (HomSuperalgebra.twist_mem_grading hx)] at h
  have h' := congrArg (fun v ↦ koszulSign (l + i) (j + k) • v) h
  simp only [smul_sub, smul_add, units_smul_mul_right', units_smul_mul_left',
    smul_comm (_ : ℤˣ) (2 : R), smul_smul, ks_as1_1, ks_as1_2, ks_as1_3,
    koszulSign_mul_self, one_smul] at h'
  exact h'

/-- Eq. (15) (`main.tex` lines 371–376): skew-symmetrized combination of Eq. (14) in `(w, l)`
and `(y, j)`. -/
theorem converse_step_as2 (hs1 : SatisfiesMainSuperIdentity ℳ)
    {l i j k : ZMod 2} {w x y z : M}
    (hw : w ∈ ℳ l) (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    homSuperJacobian ℳ j k (l + i)
        (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ w x) +
      (koszulSign j k * koszulSign l (j + k)) •
        homSuperJacobian ℳ l k (j + i)
          (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ y x) =
    -(koszulSign l i •
        HomSuperalgebra.mul ℳ (homSuperJacobian ℳ j k i y z x)
          (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w))) -
      (koszulSign j (k + l + i) * koszulSign k l) •
        HomSuperalgebra.mul ℳ (homSuperJacobian ℳ l k i w z x)
          (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y)) -
      (2 : R) • (koszulSign (j + k) (i + l) •
        (homSuperJacobian ℳ l i (j + k)
            (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.mul ℳ y z) +
          (koszulSign l i * koszulSign j (l + i)) •
            homSuperJacobian ℳ j i (l + k)
              (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ x)
              (HomSuperalgebra.mul ℳ w z))) := by
  have h1 := converse_step_as1 ℳ hs1 hw hx hy hz
  have h2 := converse_step_as1 ℳ hs1 hy hx hw hz
  have hsum := congrArg₂ (· + ·) h1
    (congrArg (fun v ↦ (koszulSign j k * koszulSign l (j + k)) • v) h2)
  rw [smul_sub, smul_add, smul_comm (_ : ℤˣ) (2 : R)] at hsum
  rw [IsSuperAnticommutative.mul_skew (HomSuperalgebra.twist_twist_mem ℳ hw)
        (homSuperJacobian_mem ℳ hy hz hx),
      IsSuperAnticommutative.mul_skew (HomSuperalgebra.twist_twist_mem ℳ hy)
        (homSuperJacobian_mem ℳ hw hz hx),
      homSuperJacobian_skew_outer ℳ hy hz hw,
      homSuperJacobian_skew_right ℳ hw hz hy] at hsum
  simp only [map_neg, LinearMap.neg_apply, units_smul_mul_left', smul_neg, smul_smul,
    neg_neg] at hsum
  have hk1 : koszulSign l (j + k) * koszulSign l (j + k + i) = koszulSign l i := by
    fin_cases l <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have hk2 : koszulSign j k * koszulSign l (j + k) *
      (koszulSign j (l + k) * koszulSign j (l + k + i)) =
      koszulSign j (k + l + i) * koszulSign k l := by
    fin_cases l <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have hk3 : koszulSign j (k + l) * koszulSign k l * koszulSign k j =
      koszulSign l (j + k) := by
    fin_cases l <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have hk3' : koszulSign j k * koszulSign l (j + k) * koszulSign k j =
      koszulSign l (j + k) := by
    fin_cases l <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have hk4 : koszulSign j k * koszulSign l (j + k) * koszulSign (l + k) (i + j) =
      koszulSign (j + k) (i + l) * (koszulSign l i * koszulSign j (l + i)) := by
    fin_cases l <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  rw [hk1, hk2, hk3, hk3', hk4] at hsum
  rw [hsum, smul_add, smul_add, smul_smul]
  simp only [sub_eq_add_neg, neg_add]
  abel

/-- Eq. (16) (`main.tex` lines 378–383): obtained from Eq. (15) by simultaneously swapping
`(y, j) ↔ (w, l)` and `(x, i) ↔ (z, k)`. -/
theorem converse_step_as3 (hs1 : SatisfiesMainSuperIdentity ℳ)
    {l i j k : ZMod 2} {w x y z : M}
    (hw : w ∈ ℳ l) (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    homSuperJacobian ℳ l i (j + k)
        (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.mul ℳ y z) +
      (koszulSign l i * koszulSign j (l + i)) •
        homSuperJacobian ℳ j i (l + k)
          (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.mul ℳ w z) =
    -(koszulSign j k •
        HomSuperalgebra.mul ℳ (homSuperJacobian ℳ l i k w x z)
          (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y))) -
      (koszulSign l (i + j + k) * koszulSign i j) •
        HomSuperalgebra.mul ℳ (homSuperJacobian ℳ j i k y x z)
          (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w)) -
      (2 : R) • (koszulSign (l + i) (k + j) •
        (homSuperJacobian ℳ j k (l + i)
            (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ w x) +
          (koszulSign j k * koszulSign l (j + k)) •
            homSuperJacobian ℳ l k (j + i)
              (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ z)
              (HomSuperalgebra.mul ℳ y x))) :=
  converse_step_as2 ℳ hs1 hy hz hw hx

/-- Converse direction of the Section 1 equivalence (`main.tex` lines 80–91 and 385–395): over
a characteristic-zero domain `R` with torsion-free module `M`, Eq. (3) implies the alternative
Hom-Malcev super-identity (Eq. (5)). -/
theorem theorem1_1_converse_alt [NoZeroDivisors R] [CharZero R] [Module.IsTorsionFree R M]
    (hs1 : SatisfiesMainSuperIdentity ℳ) :
    SatisfiesHomMalcevAltIdentity ℳ := by
  intro l i j k w x y z hw hx hy hz
  have has2 := converse_step_as2 ℳ hs1 hw hx hy hz
  have has3 := converse_step_as3 ℳ hs1 hw hx hy hz
  rw [has3] at has2
  simp only [smul_sub, smul_neg, smul_comm (_ : ℤˣ) (2 : R), smul_smul] at has2
  rw [homSuperJacobian_skew_left ℳ hw hx hz, homSuperJacobian_skew_left ℳ hy hx hz,
      homSuperJacobian_cycle_left ℳ hx hw hz, homSuperJacobian_cycle_left ℳ hx hy hz] at has2
  simp only [map_neg, LinearMap.neg_apply, units_smul_mul_left', smul_neg, smul_smul,
    neg_neg] at has2
  have hk1 : koszulSign (j + k) (i + l) *
      (koszulSign l (i + j + k) * koszulSign i j) *
      (koszulSign j i * koszulSign i (j + k)) = koszulSign l i := by
    fin_cases l <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have hk2 : koszulSign (j + k) (i + l) * koszulSign j k *
      (koszulSign l i * koszulSign i (l + k)) =
      koszulSign j (k + l + i) * koszulSign k l := by
    fin_cases l <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have hk3 : koszulSign (j + k) (i + l) * koszulSign (l + i) (k + j) = 1 := by
    fin_cases l <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  rw [hk1, hk2, hk3, one_smul] at has2
  have h22 : (2 : R) * (2 : R) = 4 := by ring
  rw [h22] at has2
  set L :=
    homSuperJacobian ℳ j k (l + i)
        (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ w x) +
      (koszulSign j k * koszulSign l (j + k)) •
        homSuperJacobian ℳ l k (j + i)
          (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ y x)
  set K :=
    koszulSign l i •
        HomSuperalgebra.mul ℳ (homSuperJacobian ℳ j k i y z x)
          (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w)) +
      (koszulSign j (k + l + i) * koszulSign k l) •
        HomSuperalgebra.mul ℳ (homSuperJacobian ℳ l k i w z x)
          (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y))
  have h3 : (3 : R) • L = (3 : R) • K := by
    apply sub_eq_zero.mp
    have h0 := sub_eq_zero.mpr has2
    dsimp only [L, K] at h0 ⊢
    rw [← neg_zero, ← h0, show (3 : R) = 1 + 1 + 1 by ring, show (4 : R) = 1 + 1 + 1 + 1 by ring,
      show (2 : R) = 1 + 1 by ring]
    simp only [add_smul, one_smul, sub_eq_add_neg, neg_add, neg_neg]
    abel
  exact smul_right_injective M (by exact_mod_cast (by decide : (3 : ℕ) ≠ 0) : (3 : R) ≠ 0) h3

end ConverseDirection

/-! ### Equivalence among Eq. (4), Eq. (5), and Eq. (3) (Section 1) -/

section FullEquivalence
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [HomSuperalgebra R ℳ]
variable [IsSuperAnticommutative R ℳ]

/-- Normalized cyclic form of the alternative Hom-Malcev super-identity (Eq. (5)) used in the
derivation of Eq. (4). -/
private lemma altIdentity_normalized (halt : SatisfiesHomMalcevAltIdentity ℳ)
    {l i j k : ZMod 2} {t x y z : M}
    (ht : t ∈ ℳ l) (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    koszulSign k (i + j) •
        homSuperJacobian ℳ l k (i + j)
          (HomSuperalgebra.twist ℳ t) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ x y) -
      koszulSign i (j + k) •
        homSuperJacobian ℳ (l + j) k i
          (HomSuperalgebra.mul ℳ t y) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.twist ℳ x) =
    koszulSign l (i + j + k) •
        HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x))
          (homSuperJacobian ℳ j k l y z t) +
      HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ t))
        (homSuperJacobian ℳ i j k x y z) := by
  have hc := congrArg (fun v ↦ koszulSign k (i + j) • v) (halt hx hy ht hz)
  rw [smul_add, smul_add] at hc
  rw [homSuperJacobian_skew_left ℳ (HomSuperalgebra.twist_mem_grading hx)
        (HomSuperalgebra.twist_mem_grading hz) (HomSuperalgebra.mul_mem_grading ht hy),
      homSuperJacobian_cycle_right ℳ (HomSuperalgebra.twist_mem_grading hz)
        (HomSuperalgebra.twist_mem_grading hx) (HomSuperalgebra.mul_mem_grading ht hy),
      homSuperJacobian_skew_right ℳ ht hz hy,
      homSuperJacobian_cycle_left ℳ ht hy hz,
      homSuperJacobian_skew_right ℳ hx hz hy] at hc
  simp only [map_neg, LinearMap.neg_apply, units_smul_mul_left', smul_neg, smul_smul] at hc
  rw [IsSuperAnticommutative.mul_skew (homSuperJacobian_mem ℳ hy hz ht)
        (HomSuperalgebra.twist_twist_mem ℳ hx),
      IsSuperAnticommutative.mul_skew (homSuperJacobian_mem ℳ hx hy hz)
        (HomSuperalgebra.twist_twist_mem ℳ ht)] at hc
  simp only [smul_neg, smul_smul, neg_neg] at hc
  have hk1 : koszulSign k (i + j) *
      (koszulSign l k * koszulSign i (l + k) * (koszulSign i k * koszulSign (l + j) (k + i))) =
      koszulSign i (j + k) := by
    fin_cases l <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have hk2 : koszulSign k (i + j) * (koszulSign i j * (koszulSign k j * koszulSign l (j + k))) *
      koszulSign (j + k + l) i = koszulSign l (i + j + k) := by
    fin_cases l <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have hk3 : koszulSign k (i + j) * (koszulSign l (k + i + j) * koszulSign k i * koszulSign k j) *
      koszulSign (i + j + k) l = 1 := by
    fin_cases l <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  rw [hk1, hk2, hk3, one_smul] at hc
  simpa only [sub_eq_add_neg] using hc

/-- Derivation of the Hom-Malcev super-identity (Eq. (4)) from the alternative Hom-Malcev
super-identity (Eq. (5)) over a characteristic-zero domain `R` with torsion-free module `M`. -/
theorem altIdentity_imp_homMalcevIdentity [NoZeroDivisors R] [CharZero R] [Module.IsTorsionFree R M]
    (halt : SatisfiesHomMalcevAltIdentity ℳ) :
    SatisfiesHomMalcevIdentity ℳ := by
  intro l i j k t x y z ht hx hy hz
  have hk1 : koszulSign i (j + k) * koszulSign j (k + i) = koszulSign k (i + j) := by
    fin_cases l <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have hk2 : koszulSign i (j + k) * (koszulSign l (j + k + i) * koszulSign i l) =
      koszulSign (j + k) (l + i) := by
    fin_cases l <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have hk3 : koszulSign k (i + j) * koszulSign j (k + i) = koszulSign i (j + k) := by
    fin_cases l <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have hk4 : koszulSign k (i + j) * koszulSign l (k + i + j) =
      koszulSign k (i + j + l) * koszulSign l (i + j) := by
    fin_cases l <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have hk5 : koszulSign l (i + j + k) * (koszulSign l (i + j + k) * koszulSign (i + j) k) =
      koszulSign k (i + j) := by
    fin_cases l <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have hk6 : koszulSign k (i + j + l) * koszulSign k l = koszulSign k (i + j) := by
    fin_cases l <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have hn1 := altIdentity_normalized ℳ halt ht hx hy hz
  have hn2 := congrArg (fun v ↦ koszulSign i (j + k) • v)
    (altIdentity_normalized ℳ halt ht hy hz hx)
  have hn3 := congrArg (fun v ↦ koszulSign k (i + j) • v)
    (altIdentity_normalized ℳ halt ht hz hx hy)
  have h25 := lemma2_5_part2 ℳ ht hx hy hz
  rw [homSuperJacobian_cycle_left ℳ (HomSuperalgebra.mul_mem_grading hy hz)
        (HomSuperalgebra.twist_mem_grading ht) (HomSuperalgebra.twist_mem_grading hx),
      homSuperJacobian_cycle_left ℳ (HomSuperalgebra.mul_mem_grading hz hx)
        (HomSuperalgebra.twist_mem_grading ht) (HomSuperalgebra.twist_mem_grading hy),
      homSuperJacobian_cycle_right ℳ (HomSuperalgebra.mul_mem_grading hx hy)
        (HomSuperalgebra.twist_mem_grading hz) (HomSuperalgebra.twist_mem_grading ht),
      homSuperJacobian_skew_right ℳ (HomSuperalgebra.twist_mem_grading ht)
        (HomSuperalgebra.mul_mem_grading hx hy) (HomSuperalgebra.twist_mem_grading hz),
      IsSuperAnticommutative.mul_skew hz ht, homSuperJacobian_neg_left,
      units_smul_homSuperJacobian_left'] at h25
  simp only [smul_neg, smul_smul, ks_cb_1, ks_cb_2, one_smul] at h25
  have hyzx : homSuperJacobian ℳ j k i y z x =
      koszulSign i (j + k) • homSuperJacobian ℳ i j k x y z := by
    rw [homSuperJacobian_cycle_left ℳ hx hy hz, smul_smul, koszulSign_mul_self, one_smul]
  have hzxy : homSuperJacobian ℳ k i j z x y =
      koszulSign k (i + j) • homSuperJacobian ℳ i j k x y z := by
    rw [homSuperJacobian_cycle_right ℳ hx hy hz, smul_smul, koszulSign_mul_self, one_smul]
  have hsum := congrArg₂ (· + ·) (congrArg₂ (· + ·) hn1 (congrArg₂ (· + ·) hn2 hn3)) h25.symm
  rw [hyzx, hzxy,
      homSuperJacobian_skew_right ℳ hz hx ht,
      homSuperJacobian_cycle_left ℳ ht hx hy] at hsum
  simp only [map_neg, units_smul_mul_right', smul_sub, smul_add, smul_neg,
    smul_smul, koszulSign_mul_self, one_smul] at hsum
  rw [hk1, hk2, hk3, hk4, hk5, hk6, add_comm k l] at hsum
  set J_t := HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ t))
    (homSuperJacobian ℳ i j k x y z)
  set R_b :=
    homSuperJacobian ℳ l i (j + k)
        (HomSuperalgebra.twist ℳ t) (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.mul ℳ y z) +
      koszulSign i (j + k) •
        homSuperJacobian ℳ l j (k + i)
          (HomSuperalgebra.twist ℳ t) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.mul ℳ z x) +
      koszulSign k (i + j) •
        homSuperJacobian ℳ l k (i + j)
          (HomSuperalgebra.twist ℳ t) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ x y)
  have h24 : (2 : R) • ((2 : R) • J_t) = (2 : R) • R_b := by
    apply sub_eq_zero.mp
    have h0 := sub_eq_zero.mpr hsum
    calc (2 : R) • ((2 : R) • J_t) - (2 : R) • R_b = -(
          (koszulSign k (i + j) •
              homSuperJacobian ℳ l k (i + j)
                (HomSuperalgebra.twist ℳ t) (HomSuperalgebra.twist ℳ z)
                (HomSuperalgebra.mul ℳ x y) -
            koszulSign i (j + k) •
              homSuperJacobian ℳ (l + j) k i
                (HomSuperalgebra.mul ℳ t y) (HomSuperalgebra.twist ℳ z)
                (HomSuperalgebra.twist ℳ x) +
            (homSuperJacobian ℳ l i (j + k)
                (HomSuperalgebra.twist ℳ t) (HomSuperalgebra.twist ℳ x)
                (HomSuperalgebra.mul ℳ y z) -
              koszulSign k (i + j) •
                homSuperJacobian ℳ (l + k) i j
                  (HomSuperalgebra.mul ℳ t z) (HomSuperalgebra.twist ℳ x)
                  (HomSuperalgebra.twist ℳ y) +
              (koszulSign i (j + k) •
                  homSuperJacobian ℳ l j (k + i)
                    (HomSuperalgebra.twist ℳ t) (HomSuperalgebra.twist ℳ y)
                    (HomSuperalgebra.mul ℳ z x) -
                homSuperJacobian ℳ (l + i) j k
                  (HomSuperalgebra.mul ℳ t x) (HomSuperalgebra.twist ℳ y)
                  (HomSuperalgebra.twist ℳ z))) +
            (homSuperJacobian ℳ (l + i) j k
                (HomSuperalgebra.mul ℳ t x) (HomSuperalgebra.twist ℳ y)
                (HomSuperalgebra.twist ℳ z) +
              homSuperJacobian ℳ l i (j + k)
                (HomSuperalgebra.twist ℳ t) (HomSuperalgebra.twist ℳ x)
                (HomSuperalgebra.mul ℳ y z) +
              koszulSign i (j + k) •
                homSuperJacobian ℳ (l + j) k i
                  (HomSuperalgebra.mul ℳ t y) (HomSuperalgebra.twist ℳ z)
                  (HomSuperalgebra.twist ℳ x) +
              koszulSign i (j + k) •
                homSuperJacobian ℳ l j (k + i)
                  (HomSuperalgebra.twist ℳ t) (HomSuperalgebra.twist ℳ y)
                  (HomSuperalgebra.mul ℳ z x) -
              -(koszulSign k (i + j) •
                homSuperJacobian ℳ (l + k) i j
                  (HomSuperalgebra.mul ℳ t z) (HomSuperalgebra.twist ℳ x)
                  (HomSuperalgebra.twist ℳ y)) -
              -(koszulSign k (i + j) •
                homSuperJacobian ℳ l k (i + j)
                  (HomSuperalgebra.twist ℳ t) (HomSuperalgebra.twist ℳ z)
                  (HomSuperalgebra.mul ℳ x y)))) -
          (koszulSign l (i + j + k) •
              HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x))
                (homSuperJacobian ℳ j k l y z t) +
            J_t +
            (-(koszulSign (j + k) (l + i) •
                HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y))
                  (homSuperJacobian ℳ k l i z t x)) +
              J_t +
              ((koszulSign k (i + j + l) * koszulSign l (i + j)) •
                  HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ z))
                    (homSuperJacobian ℳ i j l x y t) +
                J_t)) +
            (J_t -
              koszulSign l (i + j + k) •
                HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x))
                  (homSuperJacobian ℳ j k l y z t) +
              koszulSign (j + k) (l + i) •
                HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y))
                  (homSuperJacobian ℳ k l i z t x) -
              (koszulSign k (i + j + l) * koszulSign l (i + j)) •
                HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ z))
                  (homSuperJacobian ℳ i j l x y t)))) := by
          dsimp only [R_b]
          simp only [smul_add, two_smul]
          abel
      _ = 0 := by rw [h0, neg_zero]
  exact smul_right_injective M (two_ne_zero (α := R)) h24

private lemma ks_alt_b1 (l i j k : ZMod 2) :
    koszulSign k l * koszulSign j (l + k + i) =
      koszulSign j (k + l + i) * koszulSign k l := by
  revert l i j k; decide

private lemma ks_alt_b2 (l i j k : ZMod 2) :
    koszulSign j k * koszulSign l (j + k) * koszulSign l (k + j + i) * koszulSign k j =
      koszulSign l i := by
  revert l i j k; decide

private lemma ks_alt_b3 (l i j k : ZMod 2) :
    koszulSign j k * koszulSign l (j + k) * koszulSign k (j + i) * koszulSign l j =
      koszulSign k (l + i) := by
  revert l i j k; decide

private lemma ks_alt_b4 (l i j k : ZMod 2) :
    koszulSign j k * koszulSign l (j + k) * koszulSign i (j + k) * koszulSign k j =
      koszulSign (l + i) (j + k) := by
  revert l i j k; decide

/-- Four-variable pair-symmetry condition `L + B = 0` that bridges the Hom-Malcev super-identity
(Eq. (4)) to the alternative Hom-Malcev super-identity (Eq. (5)):
`J̃(αy, αz, wx) + (-1)^(jk + l(j+k)) • J̃(αw, αz, yx) +
(-1)^((l+i)(j+k)) • J̃(αw, αx, yz) + (-1)^(i(l+k) + kl) • J̃(αy, αx, wz) = 0`. -/
def SatisfiesHomMalcevPairSymmetry : Prop :=
  ∀ ⦃l i j k : ZMod 2⦄ ⦃w x y z : M⦄,
    w ∈ ℳ l → x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
      homSuperJacobian ℳ j k (l + i)
          (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ w x) +
        (koszulSign j k * koszulSign l (j + k)) •
          homSuperJacobian ℳ l k (j + i)
            (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ y x) +
        koszulSign (l + i) (j + k) •
          homSuperJacobian ℳ l i (j + k)
            (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.mul ℳ y z) +
        (koszulSign i (l + k) * koszulSign k l) •
          homSuperJacobian ℳ j i (l + k)
            (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ x)
            (HomSuperalgebra.mul ℳ w z) = 0

omit [IsSuperAnticommutative R ℳ] in
/-- Definitional unfolding of `SatisfiesHomMalcevPairSymmetry`. -/
theorem satisfiesHomMalcevPairSymmetry_def :
    SatisfiesHomMalcevPairSymmetry ℳ =
      ∀ ⦃l i j k : ZMod 2⦄ ⦃w x y z : M⦄,
        w ∈ ℳ l → x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
          homSuperJacobian ℳ j k (l + i)
              (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z)
              (HomSuperalgebra.mul ℳ w x) +
            (koszulSign j k * koszulSign l (j + k)) •
              homSuperJacobian ℳ l k (j + i)
                (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ z)
                (HomSuperalgebra.mul ℳ y x) +
            koszulSign (l + i) (j + k) •
              homSuperJacobian ℳ l i (j + k)
                (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ x)
                (HomSuperalgebra.mul ℳ y z) +
            (koszulSign i (l + k) * koszulSign k l) •
              homSuperJacobian ℳ j i (l + k)
                (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ x)
                (HomSuperalgebra.mul ℳ w z) = 0 := rfl

private lemma homMalcevIdentity_four_K_eq_two_L_sub_B (hb : SatisfiesHomMalcevIdentity ℳ)
    {l i j k : ZMod 2} {w x y z : M}
    (hw : w ∈ ℳ l) (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    (2 : R) • ((2 : R) • (koszulSign l i •
        HomSuperalgebra.mul ℳ (homSuperJacobian ℳ j k i y z x)
          (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w)) +
      (koszulSign j (k + l + i) * koszulSign k l) •
        HomSuperalgebra.mul ℳ (homSuperJacobian ℳ l k i w z x)
          (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y)))) =
    (2 : R) • ((homSuperJacobian ℳ j k (l + i)
          (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ w x) +
        (koszulSign j k * koszulSign l (j + k)) •
          homSuperJacobian ℳ l k (j + i)
            (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ y x)) -
      (koszulSign (l + i) (j + k) •
          homSuperJacobian ℳ l i (j + k)
            (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.mul ℳ y z) +
        (koszulSign i (l + k) * koszulSign k l) •
          homSuperJacobian ℳ j i (l + k)
            (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ x)
            (HomSuperalgebra.mul ℳ w z))) := by
  have hbw := congrArg (fun v ↦ (2 : R) • v) (hb hy hz hw hx)
  have hby := congrArg (fun v ↦ (2 : R) • ((koszulSign j k * koszulSign l (j + k)) • v))
    (hb hw hz hy hx)
  have hsum := congrArg₂ (· + ·) hbw hby
  rw [homSuperJacobian_skew_left ℳ hz hw hx, map_neg, units_smul_mul_right',
      IsSuperAnticommutative.mul_skew (HomSuperalgebra.twist_twist_mem ℳ hy)
        (homSuperJacobian_mem ℳ hw hz hx),
      homSuperJacobian_skew_left ℳ hz hy hx, map_neg, units_smul_mul_right',
      IsSuperAnticommutative.mul_skew (HomSuperalgebra.twist_twist_mem ℳ hw)
        (homSuperJacobian_mem ℳ hy hz hx),
      IsSuperAnticommutative.mul_skew hz hw, homSuperJacobian_neg_right,
        units_smul_homSuperJacobian_right',
      IsSuperAnticommutative.mul_skew hz hy, homSuperJacobian_neg_right,
        units_smul_homSuperJacobian_right',
      homSuperJacobian_skew_left ℳ (HomSuperalgebra.twist_mem_grading hw)
        (HomSuperalgebra.twist_mem_grading hy) (HomSuperalgebra.mul_mem_grading hx hz),
      add_comm k l, add_comm k j] at hsum
  rw [smul_comm (koszulSign j k * koszulSign l (j + k)) (2 : R)] at hsum
  simp only [smul_add, smul_neg, smul_smul, ← mul_assoc, neg_neg,
    ks_alt_b1, ks_alt_b2, ks_alt_b3, ks_alt_b4] at hsum
  apply sub_eq_zero.mp
  have h0 := sub_eq_zero.mpr hsum
  rw [← h0]
  simp only [smul_add, smul_sub, smul_smul]
  rw [show (2 : R) * (2 : R) = 4 by norm_num]
  abel

/-- Sharp characterization bridging Eq. (4) and Eq. (5): over a characteristic-zero domain `R`
with torsion-free module `M`, the alternative Hom-Malcev super-identity (Eq. (5)) holds if and
only if both the Hom-Malcev super-identity (Eq. (4)) and the four-variable pair-symmetry
condition `SatisfiesHomMalcevPairSymmetry` (`L + B = 0`) hold. -/
theorem homMalcevIdentity_and_pairSymmetry_iff_altIdentity [NoZeroDivisors R] [CharZero R]
    [Module.IsTorsionFree R M] :
    (SatisfiesHomMalcevIdentity ℳ ∧ SatisfiesHomMalcevPairSymmetry ℳ) ↔
      SatisfiesHomMalcevAltIdentity ℳ := by
  refine ⟨fun ⟨hb, hsymm⟩ l i j k w x y z hw hx hy hz ↦ ?_, fun halt ↦ ?_⟩
  · have h4K := homMalcevIdentity_four_K_eq_two_L_sub_B ℳ hb hw hx hy hz
    have hLB := hsymm hw hx hy hz
    set L :=
      homSuperJacobian ℳ j k (l + i)
          (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ w x) +
        (koszulSign j k * koszulSign l (j + k)) •
          homSuperJacobian ℳ l k (j + i)
            (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ y x)
    set B :=
      koszulSign (l + i) (j + k) •
          homSuperJacobian ℳ l i (j + k)
            (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.mul ℳ y z) +
        (koszulSign i (l + k) * koszulSign k l) •
          homSuperJacobian ℳ j i (l + k)
            (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.mul ℳ w z)
    set K :=
      koszulSign l i •
          HomSuperalgebra.mul ℳ (homSuperJacobian ℳ j k i y z x)
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w)) +
        (koszulSign j (k + l + i) * koszulSign k l) •
          HomSuperalgebra.mul ℳ (homSuperJacobian ℳ l k i w z x)
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y))
    have h4 : (2 : R) • ((2 : R) • L) = (2 : R) • ((2 : R) • K) := by
      apply sub_eq_zero.mp
      have h0 := sub_eq_zero.mpr h4K
      have hLB0 : (2 : R) • (L + B) = 0 := by
        have hadd : L + B = 0 := by simpa only [add_assoc] using hLB
        rw [hadd, smul_zero]
      calc (2 : R) • ((2 : R) • L) - (2 : R) • ((2 : R) • K) =
            (2 : R) • (L + B) -
              ((2 : R) • ((2 : R) • K) - (2 : R) • (L - B)) := by
            simp only [smul_add, smul_sub, two_smul]
            abel
        _ = 0 := by rw [hLB0, h0, sub_zero]
    exact smul_right_injective M (two_ne_zero (α := R))
      (smul_right_injective M (two_ne_zero (α := R)) h4)
  · have hb := altIdentity_imp_homMalcevIdentity ℳ halt
    refine ⟨hb, fun {l i j k w x y z} hw hx hy hz ↦ ?_⟩
    have h4K := homMalcevIdentity_four_K_eq_two_L_sub_B ℳ hb hw hx hy hz
    have hLK := halt hw hx hy hz
    set L :=
      homSuperJacobian ℳ j k (l + i)
          (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ w x) +
        (koszulSign j k * koszulSign l (j + k)) •
          homSuperJacobian ℳ l k (j + i)
            (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ y x)
    set B :=
      koszulSign (l + i) (j + k) •
          homSuperJacobian ℳ l i (j + k)
            (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.mul ℳ y z) +
        (koszulSign i (l + k) * koszulSign k l) •
          homSuperJacobian ℳ j i (l + k)
            (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.mul ℳ w z)
    have h2LB : (2 : R) • (L + B) = 0 := by
      apply sub_eq_zero.mp
      have h0 := sub_eq_zero.mpr h4K
      have hLK' : L =
          koszulSign l i •
              HomSuperalgebra.mul ℳ (homSuperJacobian ℳ j k i y z x)
                (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w)) +
            (koszulSign j (k + l + i) * koszulSign k l) •
              HomSuperalgebra.mul ℳ (homSuperJacobian ℳ l k i w z x)
                (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y)) := hLK
      rw [← hLK'] at h0
      calc (2 : R) • (L + B) - 0 =
            (2 : R) • ((2 : R) • L) - (2 : R) • (L - B) := by
            simp only [smul_add, smul_sub, two_smul, sub_zero]
            abel
        _ = 0 := h0
    have hLB : L + B = 0 :=
      smul_right_injective M (two_ne_zero (α := R)) (h2LB.trans (smul_zero (2 : R)).symm)
    simpa only [L, B, add_assoc] using hLB

/-- Any super anticommutative Hom-superalgebra satisfying the main super-identity (Eq. (3))
over a characteristic-zero domain `R` with torsion-free module `M` satisfies the Hom-Malcev
super-identity (Eq. (4)). -/
theorem mainSuperIdentity_imp_homMalcevIdentity [NoZeroDivisors R] [CharZero R]
    [Module.IsTorsionFree R M] (hs1 : SatisfiesMainSuperIdentity ℳ) :
    SatisfiesHomMalcevIdentity ℳ :=
  altIdentity_imp_homMalcevIdentity ℳ (theorem1_1_converse_alt ℳ hs1)

/-- **Theorem 1.1** (Eq. (3), `main.tex` lines 71–79) and the Section 1 equivalence (`main.tex`
lines 80–91, sharp form): in any super anticommutative multiplicative Hom-superalgebra
`(M = M₀ ⊕ M₁, ·, α)` over a characteristic-zero domain `R` with torsion-free module `M` (in
particular over any field `K` of characteristic zero), Eq. (3) holds if and only if the
alternative Hom-Malcev super-identity (Eq. (5)) holds (equivalently, Eq. (4) and
`SatisfiesHomMalcevPairSymmetry` both hold). -/
theorem theorem1_1_equiv [NoZeroDivisors R] [CharZero R] [Module.IsTorsionFree R M] :
    SatisfiesMainSuperIdentity ℳ ↔ SatisfiesHomMalcevAltIdentity ℳ :=
  ⟨theorem1_1_converse_alt ℳ, theorem1_1_forward_of_alt ℳ⟩

/-- Specialization of the Section 1 equivalence when `α = LinearMap.id` (`main.tex` lines 93–95):
in an untwisted super anticommutative superalgebra (`α = id`), the untwisted identity (Eq. (3)
with `α = id`) is equivalent to the untwisted alternative Malcev super-identity (Eq. (5) with
`α = id`), and implies the Malcev super-identity (Eq. (1)). -/
theorem malcevSuperalgebra_superIdentity_iff [NoZeroDivisors R] [CharZero R]
    [Module.IsTorsionFree R M] (hα : HomSuperalgebra.twist ℳ = LinearMap.id) :
    (∀ ⦃l i j k : ZMod 2⦄ ⦃w x y z : M⦄,
      w ∈ ℳ l → x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
        homSuperJacobian ℳ (l + i) j k (HomSuperalgebra.mul ℳ w x) y z =
          HomSuperalgebra.mul ℳ w (homSuperJacobian ℳ i j k x y z) +
            koszulSign i (j + k) • HomSuperalgebra.mul ℳ (homSuperJacobian ℳ l j k w y z) x -
            (2 : R) • (koszulSign (j + k) (i + l) •
              homSuperJacobian ℳ (j + k) l i (HomSuperalgebra.mul ℳ y z) w x)) ↔
      SatisfiesHomMalcevAltIdentity ℳ := by
  rw [← theorem1_1_equiv ℳ]
  simp only [satisfiesMainSuperIdentity_iff, hα, LinearMap.id_apply]

end FullEquivalence

/-! ### Section 1 Corollaries and Even-Sector Specialization (`main.tex` lines 93–102) -/

section HomMalcevCorollaries
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

/-- Direct corollary of Theorem 1.1: in any `HomMalcevSuperalgebra` over a characteristic-zero
domain `R` with torsion-free module `M` satisfying `SatisfiesHomMalcevAltIdentity` (Eq. (5)),
the super-identity Eq. (3) holds for all homogeneous elements `w, x, y, z`. -/
theorem homMalcevSuperalgebra_satisfiesMainSuperIdentity_of_alt [NoZeroDivisors R] [CharZero R]
    [Module.IsTorsionFree R M] [HomMalcevSuperalgebra R ℳ]
    (halt : SatisfiesHomMalcevAltIdentity ℳ) :
    SatisfiesMainSuperIdentity ℳ :=
  (theorem1_1_equiv ℳ).mpr halt

/-- Specialization of Theorem 1.1 to even elements `w, x, y, z ∈ ℳ 0` (`main.tex` lines 95–102):
on the even sector `M₀`, all Koszul signs trivialize to `1` and Eq. (3) holds whenever the
alternative Hom-Malcev super-identity (Eq. (5)) holds. -/
theorem homMalcevAlgebra_even_superIdentity_of_alt [NoZeroDivisors R] [CharZero R]
    [Module.IsTorsionFree R M] [HomMalcevSuperalgebra R ℳ]
    (halt : SatisfiesHomMalcevAltIdentity ℳ) {w x y z : M}
    (hw : w ∈ ℳ 0) (hx : x ∈ ℳ 0) (hy : y ∈ ℳ 0) (hz : z ∈ ℳ 0) :
    homSuperJacobian ℳ 0 0 0
        (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) =
      HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w))
          (homSuperJacobian ℳ 0 0 0 x y z) +
        HomSuperalgebra.mul ℳ (homSuperJacobian ℳ 0 0 0 w y z)
          (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x)) -
        (2 : R) • homSuperJacobian ℳ 0 0 0
          (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ x) := by
  have h := homMalcevSuperalgebra_satisfiesMainSuperIdentity_of_alt ℳ halt hw hx hy hz
  simpa only [zero_add, koszulSign_zero_left, koszulSign_zero_right, one_smul] using h

end HomMalcevCorollaries

/-! ### Concrete Intended-Domain Non-Vacuity Witness -/

/-- Instantiation of Theorem 1.1 on the non-abelian `(1 | 1)`-dimensional Hom-Malcev superalgebra
`affineHomSuperalgebra ℚ 2` (`ℚ × ℚ` with `prodGrading ℚ ℚ ℚ` and non-identity twist
`(a, b) ↦ (a, 2b)`). -/
theorem affineWitness_satisfiesMainSuperIdentity :
    @SatisfiesMainSuperIdentity ℚ (ℚ × ℚ) _ _ _ (prodGrading ℚ ℚ ℚ) _
      (affineHomSuperalgebra ℚ 2) := by
  let instHL : HomLieSuperalgebra ℚ (prodGrading ℚ ℚ ℚ) := affineHomLieSuperalgebra ℚ 2
  refine theorem1_1_forward_of_alt (prodGrading ℚ ℚ ℚ) fun {l i j k w x y z} hw hx hy hz ↦ ?_
  rw [HomLieSuperalgebra.hom_jacobi (HomSuperalgebra.twist_mem_grading hy)
        (HomSuperalgebra.twist_mem_grading hz) (HomSuperalgebra.mul_mem_grading hw hx),
      HomLieSuperalgebra.hom_jacobi (HomSuperalgebra.twist_mem_grading hw)
        (HomSuperalgebra.twist_mem_grading hz) (HomSuperalgebra.mul_mem_grading hy hx),
      HomLieSuperalgebra.hom_jacobi hy hz hx,
      HomLieSuperalgebra.hom_jacobi hw hz hx]
  simp

end Papers.arxiv_1708_03349
