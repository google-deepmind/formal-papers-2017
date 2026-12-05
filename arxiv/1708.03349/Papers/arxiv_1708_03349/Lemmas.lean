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

public import Papers.arxiv_1708_03349.Defs

/-!
# Instrumental Lemmas on Hom-Malcev Superalgebras

Formalization of Lemmas 2.5, 2.6, 2.7, and 2.8 from Section 2 of Sylvain Attan, Donatien
Gaparayi, and A. Nourou Issa, *Another super-identity equivalent to the Hom-Malcev
super-identity* (`arXiv:1708.03349v1`).

## Main declarations

- `Papers.arxiv_1708_03349.lemma2_5_part1`: super skew-symmetry of `homSuperJacobian` in all
  three variables (Lemma 2.5(i)).
- `Papers.arxiv_1708_03349.lemma2_5_part2`: four-term alternating `α²` identity in any super
  anticommutative Hom-superalgebra (Lemma 2.5(ii)).
- `Papers.arxiv_1708_03349.auxG_skew_12`, `Papers.arxiv_1708_03349.auxG_skew_34`,
  `Papers.arxiv_1708_03349.auxG_skew_23`, `Papers.arxiv_1708_03349.auxG_skew_13`,
  `Papers.arxiv_1708_03349.auxG_skew_14`: super skew-symmetry of `auxG` in its four variables
  (Lemma 2.6; the last three assume Eq. (5)).
- `Papers.arxiv_1708_03349.lemma2_7_eq_s3`, `Papers.arxiv_1708_03349.lemma2_7_eq_s4`:
  vanishing of the four-term cyclic sum (Eq. (9)) and expansion identity for `2 • auxG`
  (Eq. (10)) under Eq. (5) (Lemma 2.7).
- `Papers.arxiv_1708_03349.lemma2_8_eq_s6`, `Papers.arxiv_1708_03349.lemma2_8_eq_s5`:
  three-fold combination identity (Eq. (12)) and expression `G = 2 [...]` (Eq. (11)) under
  Eq. (5) (Lemma 2.8).

## Source correspondence

- `main.tex` (`arXiv:1708.03349v1`):
  - Lemma 2.5, lines 150–190: `lemma2_5_part1`, `lemma2_5_part2`.
  - Lemma 2.6, lines 197–227: `auxG_skew_12`, `auxG_skew_34`, `auxG_skew_23`,
    `auxG_skew_13`, `auxG_skew_14`.
  - Lemma 2.7 (Eqs. (9)–(10)), lines 230–271: `lemma2_7_eq_s3`, `lemma2_7_eq_s4`.
  - Lemma 2.8 (Eqs. (11)–(12)), lines 274–333: `lemma2_8_eq_s6`, `lemma2_8_eq_s5`.

## Formalization notes

While Lemma 2.5 and the first two displayed identities of Lemma 2.6 (`auxG_skew_12`,
`auxG_skew_34`) hold in any super anticommutative Hom-superalgebra, the remaining three
identities of Lemma 2.6 (`auxG_skew_23`, `auxG_skew_13`, `auxG_skew_14`), Lemma 2.7
(`lemma2_7_eq_s3`, `lemma2_7_eq_s4`), and Lemma 2.8 (`lemma2_8_eq_s6`, `lemma2_8_eq_s5`) do
not follow from Definition 2.3 (Eq. (4)) alone (see `Papers.arxiv_1708_03349.Counterexample`)
and are formalized under Eq. (5) (`Superalgebra.SatisfiesHomMalcevAltIdentity`), which the
paper's own proofs invoke starting at `main.tex` line 226. See `README.md`
(`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1708_03349

open Superalgebra

universe u v

/-! ### Koszul Sign Helpers on `ZMod 2` -/

private lemma ks_1 (l i j k : ZMod 2) :
    koszulSign k (i + j + l) * koszulSign k (l + i + j) = 1 := by revert l i j k; decide

private lemma ks_2 (l i j k : ZMod 2) :
    koszulSign (j + k) (l + i) * koszulSign k (l + i) * koszulSign j (l + i + k) =
      koszulSign k (l + i + j) * koszulSign k (l + i) := by revert l i j k; decide

private lemma ks_3 (l i j k : ZMod 2) :
    koszulSign i (j + k) * koszulSign l (j + k + i) =
      koszulSign (j + k) (i + l) * koszulSign i (j + k + l) * koszulSign i (j + k) := by
  revert l i j k; decide

private lemma ks_4 (l i j k : ZMod 2) :
    koszulSign l (i + j + k) * koszulSign i (j + k + l) =
      koszulSign (j + k) (i + l) := by revert l i j k; decide

private lemma ks_5 (l i j k : ZMod 2) :
    koszulSign l (i + j + k) * koszulSign l (j + k) * koszulSign i (l + j + k) =
      koszulSign i (j + k) := by revert l i j k; decide

private lemma ks_6 (l i j k : ZMod 2) :
    koszulSign k (i + j + l) * koszulSign j (l + i) * koszulSign k (j + l + i) *
        koszulSign j l =
      koszulSign i (j + k) * koszulSign i (l + j + k) * koszulSign i (l + j) := by
  revert l i j k; decide

private lemma ks_7 (l i j k : ZMod 2) :
    koszulSign k (i + j) * koszulSign l (k + i + j) =
      koszulSign k (i + j) * koszulSign l (i + k) * koszulSign j (k + i + l) *
        koszulSign j (k + i) := by revert l i j k; decide

private lemma ks_8 (l i j k : ZMod 2) :
    koszulSign (j + k) (l + i) * koszulSign i (k + l) * koszulSign j (i + k + l) *
        koszulSign i k =
      koszulSign k (i + j) * koszulSign l (i + k) := by revert l i j k; decide

private lemma ks_9 (l i j k : ZMod 2) :
    koszulSign (j + k) (l + i) * koszulSign j (k + l + i) =
      koszulSign k (i + j + l) := by revert l i j k; decide

private lemma ks_10 (l i j k : ZMod 2) :
    koszulSign l (i + j + k) * koszulSign j (k + l) * koszulSign i (k + l + j) =
      koszulSign k (i + j + l) * koszulSign j (k + l + i) * koszulSign j (k + l) := by
  revert l i j k; decide

private lemma ks_12 (l i j k : ZMod 2) :
    koszulSign k (i + j + l) * koszulSign l (i + j) * koszulSign k (i + j + l) =
      koszulSign l (i + j + k) * koszulSign l (i + j + k) * koszulSign l (i + j) := by
  revert l i j k; decide

private lemma ks_mid1 (l i j k : ZMod 2) :
    koszulSign (l + i) (j + k) * koszulSign (j + k) (l + i) =
      koszulSign (j + k) (i + l) * koszulSign (j + k) (l + i) := by revert l i j k; decide

private lemma ks_mid2 (l i j k : ZMod 2) :
    koszulSign i (j + k) * koszulSign (l + j) (k + i) * koszulSign (k + i) (l + j) =
      koszulSign k (i + j) * koszulSign l (i + k) * koszulSign (k + i) (l + j) := by
  revert l i j k; decide

private lemma ks_mid3 (l i j k : ZMod 2) :
    koszulSign k (i + j + l) * koszulSign (k + l) (i + j) * koszulSign (i + j) (k + l) =
      koszulSign l (i + j + k) * koszulSign (i + j) (k + l) := by revert l i j k; decide

private lemma ks_g12_1 (l i j k : ZMod 2) :
    koszulSign l (i + j + k) * koszulSign (i + j + k) l = 1 := by
  revert l i j k; decide

private lemma ks_g12_2 (l i j k : ZMod 2) :
    koszulSign i l * koszulSign i (l + j + k) * koszulSign (l + j + k) i = koszulSign i l := by
  revert l i j k; decide

private lemma ks_g23_a (l i j k : ZMod 2) :
    koszulSign (l + i) (j + k) =
      koszulSign (j + k) (l + i) * koszulSign l i * koszulSign l i := by
  revert l i j k; decide

private lemma ks_g23_b (l i j k : ZMod 2) :
    koszulSign i j * koszulSign (l + j) (i + k) =
      koszulSign (j + k) (l + i) * koszulSign l i *
        (koszulSign j (l + i + k) * koszulSign k i) := by
  revert l i j k; decide

private lemma ks_g23_c (l i j k : ZMod 2) :
    koszulSign i l * (koszulSign l (j + k) * koszulSign i (j + k + l)) =
      koszulSign (j + k) (l + i) * koszulSign l i * koszulSign i l := by
  revert l i j k; decide

private lemma ks_g23_d (l i j k : ZMod 2) :
    koszulSign i j * koszulSign j l * (koszulSign l (i + k) * koszulSign j (i + k + l)) =
      koszulSign (j + k) (l + i) * koszulSign l i *
        (koszulSign j (k + i + l) * koszulSign k i) := by
  revert l i j k; decide

private lemma ks_g13 (l i j k : ZMod 2) :
    koszulSign i l * (koszulSign l j * koszulSign j i) =
      koszulSign l (i + j) * koszulSign i j := by
  revert l i j k; decide

private lemma ks_g14 (l i j k : ZMod 2) :
    koszulSign l (i + j) * koszulSign i j *
        (koszulSign l k * (koszulSign j (i + k) * koszulSign i k)) =
      koszulSign l (i + j + k) * koszulSign k (i + j) := by
  revert l i j k; decide

private lemma ks_s3_1 (l i j k : ZMod 2) :
    koszulSign l (i + j + k) *
        (koszulSign i (j + k + l) * koszulSign l (j + k) * (koszulSign k i * koszulSign j i)) =
      1 := by
  revert l i j k; decide

private lemma ks_s3_3 (l i j k : ZMod 2) :
    koszulSign k (i + j + l) *
        (koszulSign k (l + i + j) * koszulSign j (l + i) * (koszulSign i k * koszulSign l k)) =
      koszulSign (j + k) (i + l) := by
  revert l i j k; decide

private lemma ks_s6_6 (l i j k : ZMod 2) :
    koszulSign (j + k) (i + l) = koszulSign (j + k) (l + i) := by
  revert l i j k; decide

section SharedHelpers
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [HomSuperalgebra R ℳ]

private lemma units_smul_mul_left (u : ℤˣ) (x y : M) :
    HomSuperalgebra.mul ℳ (u • x) y = u • HomSuperalgebra.mul ℳ x y := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_mul_right (u : ℤˣ) (x y : M) :
    HomSuperalgebra.mul ℳ x (u • y) = u • HomSuperalgebra.mul ℳ x y := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_homSuperJacobian_left (u : ℤˣ) (i j k : ZMod 2) (x y z : M) :
    homSuperJacobian ℳ i j k (u • x) y z = u • homSuperJacobian ℳ i j k x y z := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [homSuperJacobian_neg_left]

private lemma units_smul_homSuperJacobian_right (u : ℤˣ) (i j k : ZMod 2) (x y z : M) :
    homSuperJacobian ℳ i j k x y (u • z) = u • homSuperJacobian ℳ i j k x y z := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [homSuperJacobian_neg_right]

private def quadProd (a b c d : M) : M :=
  HomSuperalgebra.mul ℳ
    (HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ a b) (HomSuperalgebra.twist ℳ c))
    (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ d))

end SharedHelpers

/-! ### Lemma 2.5: Super Skew-Symmetry and Alternating `α²` Identity -/

section Lemma2_5
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [HomSuperalgebra R ℳ]
variable [IsSuperAnticommutative R ℳ]

/-- Lemma 2.5(i) (`main.tex` lines 152–154): in any super anticommutative Hom-superalgebra,
`J̃_A(x, y, z)` is super skew-symmetric in its three variables. -/
theorem lemma2_5_part1 {i j k : ZMod 2} {x y z : M}
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    homSuperJacobian ℳ i j k x y z = -(koszulSign i j • homSuperJacobian ℳ j i k y x z) ∧
      homSuperJacobian ℳ i j k x y z = -(koszulSign j k • homSuperJacobian ℳ i k j x z y) ∧
      homSuperJacobian ℳ i j k x y z =
        -((koszulSign i (j + k) * koszulSign j k) • homSuperJacobian ℳ k j i z y x) :=
  ⟨homSuperJacobian_skew_left ℳ hx hy hz,
   homSuperJacobian_skew_right ℳ hx hy hz,
   homSuperJacobian_skew_outer ℳ hx hy hz⟩

private lemma twistSq_mul_nested {p q r s : ZMod 2} {a b c d : M}
    (ha : a ∈ ℳ p) (hb : b ∈ ℳ q) (hc : c ∈ ℳ r) (hd : d ∈ ℳ s) :
    HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ a))
        (HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ b c) (HomSuperalgebra.twist ℳ d)) =
      -(koszulSign p (q + r + s) • quadProd ℳ b c d a) :=
  IsSuperAnticommutative.mul_skew (HomSuperalgebra.twist_twist_mem ℳ ha)
    (HomSuperalgebra.mul_mem_grading (HomSuperalgebra.mul_mem_grading hb hc)
      (HomSuperalgebra.twist_mem_grading hd))

private lemma twist_mul_pair_twistSq {p q s : ZMod 2} {a b c d : M}
    (ha : a ∈ ℳ p) (hb : b ∈ ℳ q) (hd : d ∈ ℳ s) :
    HomSuperalgebra.mul ℳ
        (HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ d) (HomSuperalgebra.mul ℳ a b))
        (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ c)) =
      -(koszulSign s (p + q) • quadProd ℳ a b d c) := by
  rw [IsSuperAnticommutative.mul_skew (HomSuperalgebra.twist_mem_grading hd)
    (HomSuperalgebra.mul_mem_grading ha hb), map_neg, LinearMap.neg_apply,
    units_smul_mul_left]
  rfl

private lemma quadProd_swap_inner {p q : ZMod 2} {a b c d : M}
    (ha : a ∈ ℳ p) (hb : b ∈ ℳ q) :
    quadProd ℳ a b c d = -(koszulSign p q • quadProd ℳ b a c d) := by
  simp only [quadProd]
  rw [IsSuperAnticommutative.mul_skew ha hb, map_neg, LinearMap.neg_apply,
    units_smul_mul_left, map_neg, LinearMap.neg_apply, units_smul_mul_left]

/-- Lemma 2.5(ii) (`main.tex` lines 156–164): the four-term alternating `α²` identity in
any super anticommutative Hom-superalgebra. -/
theorem lemma2_5_part2 {l i j k : ZMod 2} {w x y z : M}
    (hw : w ∈ ℳ l) (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w))
        (homSuperJacobian ℳ i j k x y z) -
      koszulSign l (i + j + k) •
        HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x))
          (homSuperJacobian ℳ j k l y z w) +
      koszulSign (j + k) (l + i) •
        HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y))
          (homSuperJacobian ℳ k l i z w x) -
      koszulSign k (i + j + l) •
        HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ z))
          (homSuperJacobian ℳ l i j w x y) =
    homSuperJacobian ℳ (l + i) j k
        (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) +
      koszulSign (j + k) (i + l) •
        homSuperJacobian ℳ (j + k) l i
          (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ x) +
      koszulSign i (j + k) •
        homSuperJacobian ℳ (l + j) k i
          (HomSuperalgebra.mul ℳ w y) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.twist ℳ x) +
      (koszulSign k (i + j) * koszulSign l (i + k)) •
        homSuperJacobian ℳ (k + i) l j
          (HomSuperalgebra.mul ℳ z x) (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ y) -
      koszulSign k (i + j + l) •
        homSuperJacobian ℳ (k + l) i j
          (HomSuperalgebra.mul ℳ z w) (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.twist ℳ y) -
      koszulSign l (i + j + k) •
        homSuperJacobian ℳ (i + j) k l
          (HomSuperalgebra.mul ℳ x y) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.twist ℳ w) := by
  simp only [homSuperJacobian_apply, map_add, units_smul_mul_right, smul_add, smul_smul]
  rw [twistSq_mul_nested ℳ hw hx hy hz, twistSq_mul_nested ℳ hw hy hz hx,
    twistSq_mul_nested ℳ hw hz hx hy, twistSq_mul_nested ℳ hx hy hz hw,
    twistSq_mul_nested ℳ hx hz hw hy, twistSq_mul_nested ℳ hx hw hy hz,
    twistSq_mul_nested ℳ hy hz hw hx, twistSq_mul_nested ℳ hy hw hx hz,
    twistSq_mul_nested ℳ hy hx hz hw, twistSq_mul_nested ℳ hz hw hx hy,
    twistSq_mul_nested ℳ hz hx hy hw, twistSq_mul_nested ℳ hz hy hw hx]
  rw [twist_mul_pair_twistSq ℳ hw hx hz, twist_mul_pair_twistSq ℳ hy hz hx,
    twist_mul_pair_twistSq ℳ hw hy hx, twist_mul_pair_twistSq ℳ hz hx hy,
    twist_mul_pair_twistSq ℳ hz hw hy, twist_mul_pair_twistSq ℳ hx hy hw]
  simp only [smul_neg, smul_smul]
  rw [quadProd_swap_inner ℳ hx hz, quadProd_swap_inner ℳ hy hw]
  simp only [quadProd, smul_neg, smul_smul, ks_1, ks_2, ks_3, ks_4, ks_5, ks_6, ks_7, ks_8, ks_9,
    ks_10, ks_12, one_smul]
  have hm1 :
      koszulSign (l + i) (j + k) •
          HomSuperalgebra.mul ℳ
            (HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z))
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.mul ℳ w x)) +
        (koszulSign (j + k) (i + l) * koszulSign (j + k) (l + i)) •
          HomSuperalgebra.mul ℳ
            (HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ x))
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.mul ℳ y z)) = 0 := by
    rw [IsSuperAnticommutative.mul_skew
        (HomSuperalgebra.mul_mem_grading (HomSuperalgebra.twist_mem_grading hy)
          (HomSuperalgebra.twist_mem_grading hz))
        (HomSuperalgebra.twist_mem_grading (HomSuperalgebra.mul_mem_grading hw hx)),
      HomSuperalgebra.map_mul, HomSuperalgebra.map_mul, smul_neg, smul_smul, ks_mid1]
    exact neg_add_cancel _
  have hm2 :
      (koszulSign i (j + k) * koszulSign (l + j) (k + i)) •
          HomSuperalgebra.mul ℳ
            (HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.twist ℳ x))
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.mul ℳ w y)) +
        (koszulSign k (i + j) * koszulSign l (i + k) * koszulSign (k + i) (l + j)) •
          HomSuperalgebra.mul ℳ
            (HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ y))
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.mul ℳ z x)) = 0 := by
    rw [IsSuperAnticommutative.mul_skew
        (HomSuperalgebra.mul_mem_grading (HomSuperalgebra.twist_mem_grading hz)
          (HomSuperalgebra.twist_mem_grading hx))
        (HomSuperalgebra.twist_mem_grading (HomSuperalgebra.mul_mem_grading hw hy)),
      HomSuperalgebra.map_mul, HomSuperalgebra.map_mul, smul_neg, smul_smul, ks_mid2]
    exact neg_add_cancel _
  have hm3 :
      (koszulSign k (i + j + l) * koszulSign (k + l) (i + j)) •
          HomSuperalgebra.mul ℳ
            (HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.twist ℳ y))
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.mul ℳ z w)) +
        (koszulSign l (i + j + k) * koszulSign (i + j) (k + l)) •
          HomSuperalgebra.mul ℳ
            (HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.twist ℳ w))
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.mul ℳ x y)) = 0 := by
    rw [IsSuperAnticommutative.mul_skew
        (HomSuperalgebra.mul_mem_grading (HomSuperalgebra.twist_mem_grading hx)
          (HomSuperalgebra.twist_mem_grading hy))
        (HomSuperalgebra.twist_mem_grading (HomSuperalgebra.mul_mem_grading hz hw)),
      HomSuperalgebra.map_mul, HomSuperalgebra.map_mul, smul_neg, smul_smul, ks_mid3]
    exact neg_add_cancel _
  apply sub_eq_zero.mp
  calc _ - _ =
        -((koszulSign (l + i) (j + k) •
              HomSuperalgebra.mul ℳ
                (HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z))
                (HomSuperalgebra.twist ℳ (HomSuperalgebra.mul ℳ w x)) +
            (koszulSign (j + k) (i + l) * koszulSign (j + k) (l + i)) •
              HomSuperalgebra.mul ℳ
                (HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ x))
                (HomSuperalgebra.twist ℳ (HomSuperalgebra.mul ℳ y z))) +
          ((koszulSign i (j + k) * koszulSign (l + j) (k + i)) •
              HomSuperalgebra.mul ℳ
                (HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.twist ℳ x))
                (HomSuperalgebra.twist ℳ (HomSuperalgebra.mul ℳ w y)) +
            (koszulSign k (i + j) * koszulSign l (i + k) * koszulSign (k + i) (l + j)) •
              HomSuperalgebra.mul ℳ
                (HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ y))
                (HomSuperalgebra.twist ℳ (HomSuperalgebra.mul ℳ z x)))) +
          ((koszulSign k (i + j + l) * koszulSign (k + l) (i + j)) •
              HomSuperalgebra.mul ℳ
                (HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.twist ℳ y))
                (HomSuperalgebra.twist ℳ (HomSuperalgebra.mul ℳ z w)) +
            (koszulSign l (i + j + k) * koszulSign (i + j) (k + l)) •
              HomSuperalgebra.mul ℳ
                (HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.twist ℳ w))
                (HomSuperalgebra.twist ℳ (HomSuperalgebra.mul ℳ x y))) := by abel
    _ = 0 := by rw [hm1, hm2, hm3]; simp

end Lemma2_5

/-! ### Lemma 2.6: Super Skew-Symmetry of `auxG` in Four Variables -/

section Lemma2_6
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [HomSuperalgebra R ℳ]
variable [IsSuperAnticommutative R ℳ]

/-- Lemma 2.6, first displayed identity (`main.tex` line 201):
`G(w, x, y, z) = -((-1)^(i*l) • G(x, w, y, z))`. -/
theorem auxG_skew_12 {l i j k : ZMod 2} {w x y z : M}
    (hw : w ∈ ℳ l) (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    auxG ℳ l i j k w x y z = -(koszulSign i l • auxG ℳ i l j k x w y z) := by
  rw [auxG_apply, auxG_apply,
    IsSuperAnticommutative.mul_skew hw hx, homSuperJacobian_neg_left,
    units_smul_homSuperJacobian_left, koszulSign_comm l i,
    IsSuperAnticommutative.mul_skew (homSuperJacobian_mem ℳ hx hy hz)
      (HomSuperalgebra.twist_twist_mem ℳ hw),
    IsSuperAnticommutative.mul_skew (homSuperJacobian_mem ℳ hw hy hz)
      (HomSuperalgebra.twist_twist_mem ℳ hx)]
  simp only [smul_sub, smul_neg, smul_smul, ks_g12_1, koszulSign_mul_self, one_smul, add_comm l i]
  abel

/-- Lemma 2.6, second displayed identity (`main.tex` line 202):
`G(w, x, y, z) = -((-1)^(j*k) • G(w, x, z, y))`. -/
theorem auxG_skew_34 {l i j k : ZMod 2} {w x y z : M}
    (hw : w ∈ ℳ l) (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    auxG ℳ l i j k w x y z = -(koszulSign j k • auxG ℳ l i k j w x z y) := by
  rw [auxG_apply, auxG_apply,
    homSuperJacobian_skew_right ℳ (HomSuperalgebra.mul_mem_grading hw hx)
      (HomSuperalgebra.twist_mem_grading hy) (HomSuperalgebra.twist_mem_grading hz),
    homSuperJacobian_skew_right ℳ hw hy hz,
    homSuperJacobian_skew_right ℳ hx hy hz,
    map_neg, units_smul_mul_right, map_neg, LinearMap.neg_apply, units_smul_mul_left]
  simp only [smul_sub, smul_neg, smul_smul, mul_comm (koszulSign j k)]
  abel

private lemma ks_g23_cancel (l i j k : ZMod 2) :
    koszulSign i j * koszulSign l (j + i + k) * koszulSign j i =
      koszulSign l (i + j + k) := by
  revert l i j k; decide

private lemma ks_g23_hwx (l i j k : ZMod 2) :
    koszulSign (j + k) (l + i) * koszulSign l i * koszulSign l i * koszulSign l i =
      koszulSign (j + k) (l + i) * koszulSign l i := by
  revert l i j k; decide

private lemma ks_g23_hwy (l i j k : ZMod 2) :
    koszulSign (j + k) (l + i) * koszulSign l i *
        (koszulSign j (l + i + k) * koszulSign k i) * koszulSign l j =
      koszulSign (j + k) (l + i) * koszulSign l i *
        (koszulSign j k * koszulSign i (j + k)) := by
  revert l i j k; decide

/-- Lemma 2.6, third displayed identity (`main.tex` line 203):
`G(w, x, y, z) = -((-1)^(i*j) • G(w, y, x, z))` under the alternative Hom-Malcev super-identity
(Eq. (5)). -/
theorem auxG_skew_23 (halt : SatisfiesHomMalcevAltIdentity ℳ)
    {l i j k : ZMod 2} {w x y z : M}
    (hw : w ∈ ℳ l) (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    auxG ℳ l i j k w x y z = -(koszulSign i j • auxG ℳ l j i k w y x z) := by
  apply eq_neg_of_add_eq_zero_left
  rw [auxG_apply, auxG_apply, smul_sub, smul_sub, smul_smul, smul_smul]
  -- Cancel the two `J̃ * α²(w)` terms
  have hcancel :
      -(koszulSign l (i + j + k) •
          HomSuperalgebra.mul ℳ (homSuperJacobian ℳ i j k x y z)
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w))) +
        -((koszulSign i j * koszulSign l (j + i + k)) •
          HomSuperalgebra.mul ℳ (homSuperJacobian ℳ j i k y x z)
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w))) = 0 := by
    rw [homSuperJacobian_skew_left ℳ hy hx hz, map_neg, LinearMap.neg_apply,
      units_smul_mul_left, smul_neg, smul_smul, neg_neg, ks_g23_cancel]
    exact neg_add_cancel _
  -- Rewrite the remaining 4 terms into the alternative Hom-Malcev super-identity on `(x, w, y, z)`
  rw [homSuperJacobian_cycle_left ℳ (HomSuperalgebra.mul_mem_grading hw hx)
        (HomSuperalgebra.twist_mem_grading hy) (HomSuperalgebra.twist_mem_grading hz),
    homSuperJacobian_cycle_left ℳ (HomSuperalgebra.mul_mem_grading hw hy)
        (HomSuperalgebra.twist_mem_grading hx) (HomSuperalgebra.twist_mem_grading hz),
    homSuperJacobian_cycle_left ℳ hw hy hz,
    homSuperJacobian_cycle_left ℳ hw hx hz,
    units_smul_mul_right, units_smul_mul_right,
    IsSuperAnticommutative.mul_skew (HomSuperalgebra.twist_twist_mem ℳ hx)
      (homSuperJacobian_mem ℳ hy hz hw),
    IsSuperAnticommutative.mul_skew (HomSuperalgebra.twist_twist_mem ℳ hy)
      (homSuperJacobian_mem ℳ hx hz hw)]
  simp only [smul_neg, smul_smul]
  rw [ks_g23_a l i j k, ks_g23_b l i j k, ks_g23_c l i j k, ks_g23_d l i j k]
  simp only [sub_neg_eq_add]
  have hc := halt hx hw hy hz
  have hc0 :
      homSuperJacobian ℳ j k (i + l)
          (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ x w) +
        (koszulSign j k * koszulSign i (j + k)) •
          homSuperJacobian ℳ i k (j + l)
            (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ y w) -
        (koszulSign i l •
            HomSuperalgebra.mul ℳ (homSuperJacobian ℳ j k l y z w)
              (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x)) +
          (koszulSign j (k + i + l) * koszulSign k i) •
            HomSuperalgebra.mul ℳ (homSuperJacobian ℳ i k l x z w)
              (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y))) = 0 := sub_eq_zero.mpr hc
  have hscaled := congrArg (fun v ↦ (koszulSign (j + k) (l + i) * koszulSign l i) • v) hc0
  rw [smul_zero, smul_sub, smul_add, smul_add, smul_smul, smul_smul, smul_smul] at hscaled
  have hcombine :
      (koszulSign (j + k) (l + i) * koszulSign l i * koszulSign l i) •
          homSuperJacobian ℳ j k (l + i)
            (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ w x) +
        (koszulSign (j + k) (l + i) * koszulSign l i * koszulSign i l) •
          HomSuperalgebra.mul ℳ (homSuperJacobian ℳ j k l y z w)
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x)) -
        koszulSign l (i + j + k) •
          HomSuperalgebra.mul ℳ (homSuperJacobian ℳ i j k x y z)
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w)) +
      ((koszulSign (j + k) (l + i) * koszulSign l i *
          (koszulSign j (l + i + k) * koszulSign k i)) •
          homSuperJacobian ℳ i k (l + j)
            (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ w y) +
        (koszulSign (j + k) (l + i) * koszulSign l i *
          (koszulSign j (k + i + l) * koszulSign k i)) •
          HomSuperalgebra.mul ℳ (homSuperJacobian ℳ i k l x z w)
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y)) -
        (koszulSign i j * koszulSign l (j + i + k)) •
          HomSuperalgebra.mul ℳ (homSuperJacobian ℳ j i k y x z)
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w))) =
      -((koszulSign (j + k) (l + i) * koszulSign l i) •
          homSuperJacobian ℳ j k (i + l)
            (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ x w) +
        (koszulSign (j + k) (l + i) * koszulSign l i *
          (koszulSign j k * koszulSign i (j + k))) •
          homSuperJacobian ℳ i k (j + l)
            (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ y w) -
        ((koszulSign (j + k) (l + i) * koszulSign l i * koszulSign i l) •
            HomSuperalgebra.mul ℳ (homSuperJacobian ℳ j k l y z w)
              (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x)) +
          (koszulSign (j + k) (l + i) * koszulSign l i *
            (koszulSign j (k + i + l) * koszulSign k i)) •
            HomSuperalgebra.mul ℳ (homSuperJacobian ℳ i k l x z w)
              (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y)))) +
      (-(koszulSign l (i + j + k) •
          HomSuperalgebra.mul ℳ (homSuperJacobian ℳ i j k x y z)
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w))) +
        -((koszulSign i j * koszulSign l (j + i + k)) •
          HomSuperalgebra.mul ℳ (homSuperJacobian ℳ j i k y x z)
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w)))) := by
    rw [IsSuperAnticommutative.mul_skew hw hx, IsSuperAnticommutative.mul_skew hw hy,
      homSuperJacobian_neg_right, homSuperJacobian_neg_right,
      units_smul_homSuperJacobian_right, units_smul_homSuperJacobian_right]
    simp only [smul_neg, smul_smul, ks_g23_hwx, ks_g23_hwy, add_comm i l, add_comm j l]
    abel
  rw [hcombine, hscaled, neg_zero, hcancel, zero_add]

/-- Lemma 2.6, fourth displayed identity (`main.tex` line 204):
`G(w, x, y, z) = -(((-1)^(l*(i+j) + i*j)) • G(y, x, w, z))` under Eq. (5). -/
theorem auxG_skew_13 (halt : SatisfiesHomMalcevAltIdentity ℳ)
    {l i j k : ZMod 2} {w x y z : M}
    (hw : w ∈ ℳ l) (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    auxG ℳ l i j k w x y z =
      -((koszulSign l (i + j) * koszulSign i j) • auxG ℳ j i l k y x w z) := by
  rw [auxG_skew_12 ℳ hw hx hy hz, auxG_skew_23 ℳ halt hx hw hy hz, auxG_skew_12 ℳ hx hy hw hz]
  simp only [smul_neg, neg_neg, smul_smul]
  rw [ks_g13 l i j k]

/-- Lemma 2.6, fifth displayed identity (`main.tex` line 205):
`G(w, x, y, z) = -(((-1)^(l*(i+j+k) + k*(i+j))) • G(z, x, y, w))` under Eq. (5). -/
theorem auxG_skew_14 (halt : SatisfiesHomMalcevAltIdentity ℳ)
    {l i j k : ZMod 2} {w x y z : M}
    (hw : w ∈ ℳ l) (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    auxG ℳ l i j k w x y z =
      -((koszulSign l (i + j + k) * koszulSign k (i + j)) • auxG ℳ k i j l z x y w) := by
  rw [auxG_skew_13 ℳ halt hw hx hy hz, auxG_skew_34 ℳ hy hx hw hz,
    auxG_skew_13 ℳ halt hy hx hz hw]
  simp only [smul_neg, neg_neg, smul_smul]
  rw [ks_g14 l i j k]

end Lemma2_6

/-! ### Lemma 2.7: Four-Term Cyclic Sum and `2 • G` Expansion -/

private lemma ks_s3_ht1 (l i j k : ZMod 2) :
    koszulSign l (i + j + k) * (koszulSign k (i + j) * koszulSign (k + i + j) l) =
      koszulSign k (i + j + l) * koszulSign l k := by
  revert l i j k; decide

private lemma ks_s3_ht2 (l i j k : ZMod 2) :
    koszulSign i l * (koszulSign l (j + k) * koszulSign i (j + k + l)) =
      koszulSign l (i + j + k) * koszulSign i (j + k + l) := by
  revert l i j k; decide

private lemma ks_s3_ht3 (l i j k : ZMod 2) :
    koszulSign l (i + j + k) * koszulSign j i *
        (koszulSign i (k + l) * koszulSign j (k + l + i)) =
      koszulSign (j + k) (i + l) * koszulSign j (k + l + i) := by
  revert l i j k; decide

private lemma ks_s3_ht4 (l i j k : ZMod 2) :
    koszulSign (j + k) (i + l) * koszulSign k j *
        (koszulSign j (l + i) * koszulSign k (l + i + j)) =
      koszulSign k (i + j + l) * koszulSign k (l + i + j) := by
  revert l i j k; decide

section Lemma2_7
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [HomSuperalgebra R ℳ]
variable [IsSuperAnticommutative R ℳ]

/-- Lemma 2.7, Eq. (9) (`main.tex` lines 233–235), under Eq. (5):
`J̃_M(w * x, α(y), α(z)) + (-1)^(l*(i+j+k)) • J̃_M(x * y, α(z), α(w)) +
(-1)^((j+k)*(i+l)) • J̃_M(y * z, α(w), α(x)) + (-1)^(k*(i+j+l)) • J̃_M(z * w, α(x), α(y)) = 0`. -/
theorem lemma2_7_eq_s3 (halt : SatisfiesHomMalcevAltIdentity ℳ)
    {l i j k : ZMod 2} {w x y z : M}
    (hw : w ∈ ℳ l) (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    cyclicJacobiSumG ℳ l i j k w x y z = 0 := by
  rw [cyclicJacobiSumG_apply,
    homSuperJacobian_mul_twist_eq_add_auxG ℳ l i j k w x y z,
    homSuperJacobian_mul_twist_eq_add_auxG ℳ i j k l x y z w,
    homSuperJacobian_mul_twist_eq_add_auxG ℳ j k l i y z w x,
    homSuperJacobian_mul_twist_eq_add_auxG ℳ k l i j z w x y]
  -- Cancel the 4 `auxG` terms in 2 pairs via cyclic permutation `(1 4) ∘ (3 4) ∘ (2 3)`
  have hg1 : auxG ℳ l i j k w x y z +
      koszulSign l (i + j + k) • auxG ℳ i j k l x y z w = 0 := by
    rw [auxG_skew_14 ℳ halt (l := i) (i := j) (j := k) (k := l) hx hy hz hw,
      auxG_skew_34 ℳ hw hy hz hx, auxG_skew_23 ℳ halt hw hy hx hz]
    simp only [smul_neg, neg_neg, smul_smul, ks_s3_1, one_smul]
    exact add_neg_cancel (auxG ℳ l i j k w x y z)
  have hg2 : koszulSign (j + k) (i + l) • auxG ℳ j k l i y z w x +
      koszulSign k (i + j + l) • auxG ℳ k l i j z w x y = 0 := by
    rw [auxG_skew_14 ℳ halt (l := k) (i := l) (j := i) (k := j) hz hw hx hy,
      auxG_skew_34 ℳ hy hw hx hz, auxG_skew_23 ℳ halt hy hw hz hx]
    simp only [smul_neg, neg_neg, smul_smul, ks_s3_3]
    exact add_neg_cancel (koszulSign (j + k) (i + l) • auxG ℳ j k l i y z w x)
  -- Cancel the 8 `α² * J̃` / `J̃ * α²` terms in 4 skew-symmetric pairs
  have ht1 :
      koszulSign l (i + j + k) •
          HomSuperalgebra.mul ℳ (homSuperJacobian ℳ i j k x y z)
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w)) +
        (koszulSign k (i + j + l) * koszulSign l k) •
          HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w))
            (homSuperJacobian ℳ k i j z x y) = 0 := by
    rw [homSuperJacobian_cycle_right ℳ hx hy hz, units_smul_mul_left,
      IsSuperAnticommutative.mul_skew (homSuperJacobian_mem ℳ hz hx hy)
        (HomSuperalgebra.twist_twist_mem ℳ hw)]
    simp only [smul_neg, smul_smul, ks_s3_ht1]
    exact neg_add_cancel _
  have ht2 :
      koszulSign i l •
          HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x))
            (homSuperJacobian ℳ l j k w y z) +
        (koszulSign l (i + j + k) * koszulSign i (j + k + l)) •
          HomSuperalgebra.mul ℳ (homSuperJacobian ℳ j k l y z w)
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x)) = 0 := by
    rw [homSuperJacobian_cycle_left ℳ hw hy hz, units_smul_mul_right,
      IsSuperAnticommutative.mul_skew (HomSuperalgebra.twist_twist_mem ℳ hx)
        (homSuperJacobian_mem ℳ hy hz hw)]
    simp only [smul_neg, smul_smul, ks_s3_ht2]
    exact neg_add_cancel _
  have ht3 :
      (koszulSign l (i + j + k) * koszulSign j i) •
          HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y))
            (homSuperJacobian ℳ i k l x z w) +
        (koszulSign (j + k) (i + l) * koszulSign j (k + l + i)) •
          HomSuperalgebra.mul ℳ (homSuperJacobian ℳ k l i z w x)
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y)) = 0 := by
    rw [homSuperJacobian_cycle_left ℳ hx hz hw, units_smul_mul_right,
      IsSuperAnticommutative.mul_skew (HomSuperalgebra.twist_twist_mem ℳ hy)
        (homSuperJacobian_mem ℳ hz hw hx)]
    simp only [smul_neg, smul_smul, ks_s3_ht3]
    exact neg_add_cancel _
  have ht4 :
      (koszulSign (j + k) (i + l) * koszulSign k j) •
          HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ z))
            (homSuperJacobian ℳ j l i y w x) +
        (koszulSign k (i + j + l) * koszulSign k (l + i + j)) •
          HomSuperalgebra.mul ℳ (homSuperJacobian ℳ l i j w x y)
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ z)) = 0 := by
    rw [homSuperJacobian_cycle_left ℳ hy hw hx, units_smul_mul_right,
      IsSuperAnticommutative.mul_skew (HomSuperalgebra.twist_twist_mem ℳ hz)
        (homSuperJacobian_mem ℳ hw hx hy)]
    simp only [smul_neg, smul_smul, ks_s3_ht4]
    exact neg_add_cancel _
  simp only [smul_add, smul_smul]
  have hsum := congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) hg1 hg2) (congrArg₂ (· + ·) ht1 ht2))
    (congrArg₂ (· + ·) ht3 ht4)
  simp only [add_zero] at hsum
  calc _ = (auxG ℳ l i j k w x y z + koszulSign l (i + j + k) • auxG ℳ i j k l x y z w) +
        (koszulSign (j + k) (i + l) • auxG ℳ j k l i y z w x +
          koszulSign k (i + j + l) • auxG ℳ k l i j z w x y) +
        ((koszulSign l (i + j + k) •
              HomSuperalgebra.mul ℳ (homSuperJacobian ℳ i j k x y z)
                (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w)) +
            (koszulSign k (i + j + l) * koszulSign l k) •
              HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w))
                (homSuperJacobian ℳ k i j z x y)) +
          (koszulSign i l •
              HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x))
                (homSuperJacobian ℳ l j k w y z) +
            (koszulSign l (i + j + k) * koszulSign i (j + k + l)) •
              HomSuperalgebra.mul ℳ (homSuperJacobian ℳ j k l y z w)
                (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x)))) +
        (((koszulSign l (i + j + k) * koszulSign j i) •
              HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y))
                (homSuperJacobian ℳ i k l x z w) +
            (koszulSign (j + k) (i + l) * koszulSign j (k + l + i)) •
              HomSuperalgebra.mul ℳ (homSuperJacobian ℳ k l i z w x)
                (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y))) +
          ((koszulSign (j + k) (i + l) * koszulSign k j) •
              HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ z))
                (homSuperJacobian ℳ j l i y w x) +
            (koszulSign k (i + j + l) * koszulSign k (l + i + j)) •
              HomSuperalgebra.mul ℳ (homSuperJacobian ℳ l i j w x y)
                (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ z)))) := by abel
    _ = 0 := hsum

private lemma ks_s4_hg (l i j k : ZMod 2) :
    koszulSign (i + l) (j + k) *
        (koszulSign j (k + l) * koszulSign k l *
          (koszulSign k j * (koszulSign k i * koszulSign j i))) = 1 := by
  revert l i j k; decide

private lemma ks_s4_hy (l i j k : ZMod 2) :
    koszulSign (i + l) (j + k) * koszulSign j (k + l + i) * koszulSign (k + l + i) j =
      koszulSign (j + k) (i + l) := by
  revert l i j k; decide

private lemma ks_s4_hz (l i j k : ZMod 2) :
    koszulSign (i + l) (j + k) * koszulSign k j * koszulSign j (l + i) =
      koszulSign k (i + j + l) := by
  revert l i j k; decide

/-- Lemma 2.7, Eq. (10) (`main.tex` lines 236–238), under Eq. (5):
`2 • G(w, x, y, z) - α²(w) * J̃_M(x, y, z) + (-1)^(i*l) • (α²(x) * J̃_M(w, y, z)) -
(-1)^((j+k)*(i+l)) • (α²(y) * J̃_M(z, w, x)) + (-1)^(k*(i+j+l)) • (α²(z) * J̃_M(w, x, y)) =
J̃_M(w * x, α(y), α(z)) + (-1)^((i+l)*(j+k)) • J̃_M(y * z, α(w), α(x))`. -/
theorem lemma2_7_eq_s4 (halt : SatisfiesHomMalcevAltIdentity ℳ)
    {l i j k : ZMod 2} {w x y z : M}
    (hw : w ∈ ℳ l) (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    (2 : R) • auxG ℳ l i j k w x y z -
      HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w))
        (homSuperJacobian ℳ i j k x y z) +
      koszulSign i l •
        HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x))
          (homSuperJacobian ℳ l j k w y z) -
      koszulSign (j + k) (i + l) •
        HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y))
          (homSuperJacobian ℳ k l i z w x) +
      koszulSign k (i + j + l) •
        HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ z))
          (homSuperJacobian ℳ l i j w x y) =
    homSuperJacobian ℳ (l + i) j k
        (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) +
      koszulSign (i + l) (j + k) •
        homSuperJacobian ℳ (j + k) l i
          (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ x) := by
  rw [homSuperJacobian_mul_twist_eq_add_auxG ℳ l i j k w x y z,
    homSuperJacobian_mul_twist_eq_add_auxG ℳ j k l i y z w x]
  -- Swap `(y, z, w, x)` to `(w, x, y, z)` in `auxG` via 4 adjacent transpositions
  have hg : koszulSign (i + l) (j + k) • auxG ℳ j k l i y z w x = auxG ℳ l i j k w x y z := by
    rw [auxG_skew_13 ℳ halt hy hz hw hx, auxG_skew_23 ℳ halt hw hz hy hx,
      auxG_skew_34 ℳ hw hy hz hx, auxG_skew_23 ℳ halt hw hy hx hz]
    simp only [smul_neg, neg_neg, smul_smul, ks_s4_hg, one_smul]
  -- Rewrite `J̃ * α²` terms into `α² * J̃` via super anticommutativity
  have hw_term :
      koszulSign l (i + j + k) •
          HomSuperalgebra.mul ℳ (homSuperJacobian ℳ i j k x y z)
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w)) =
        -(HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w))
            (homSuperJacobian ℳ i j k x y z)) := by
    rw [IsSuperAnticommutative.mul_skew (homSuperJacobian_mem ℳ hx hy hz)
      (HomSuperalgebra.twist_twist_mem ℳ hw), smul_neg, smul_smul, koszulSign_comm (i + j + k) l,
      koszulSign_mul_self, one_smul]
  have hy_term :
      (koszulSign (i + l) (j + k) * koszulSign j (k + l + i)) •
          HomSuperalgebra.mul ℳ (homSuperJacobian ℳ k l i z w x)
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y)) =
        -(koszulSign (j + k) (i + l) •
          HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y))
            (homSuperJacobian ℳ k l i z w x)) := by
    rw [IsSuperAnticommutative.mul_skew (homSuperJacobian_mem ℳ hz hw hx)
      (HomSuperalgebra.twist_twist_mem ℳ hy), smul_neg, smul_smul, ks_s4_hy]
  have hz_term :
      (koszulSign (i + l) (j + k) * koszulSign k j) •
          HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ z))
            (homSuperJacobian ℳ j l i y w x) =
        koszulSign k (i + j + l) •
          HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ z))
            (homSuperJacobian ℳ l i j w x y) := by
    rw [homSuperJacobian_cycle_left ℳ hy hw hx, units_smul_mul_right, smul_smul, ks_s4_hz]
  rw [smul_add, smul_add, smul_smul, smul_smul, hg, hw_term, hy_term, hz_term, two_smul]
  abel

end Lemma2_7

/-! ### Lemma 2.8: Formula for `G(w, x, y, z)` -/

private lemma ks_s5_cancel (l i j k : ZMod 2) :
    koszulSign i l * koszulSign l (j + k) = koszulSign l (i + j + k) := by
  revert l i j k; decide

private lemma ks_s6_term6 (l i j k : ZMod 2) :
    koszulSign i l * koszulSign i (l + j + k) = koszulSign i (j + k) := by
  revert l i j k; decide

private lemma ks_s6_term7 (l i j k : ZMod 2) :
    koszulSign i l * koszulSign (j + k) (l + i) * koszulSign i l =
      koszulSign (j + k) (l + i) := by
  revert l i j k; decide

private lemma ks_s6_term8 (l i j k : ZMod 2) :
    koszulSign i l * koszulSign k (l + j + i) =
      koszulSign k (i + j) * koszulSign l (i + k) := by
  revert l i j k; decide

section Lemma2_8
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [HomSuperalgebra R ℳ]
variable [IsSuperAnticommutative R ℳ]

/-- Intermediate identity Eq. (12) (`main.tex` lines 311–315) in the proof of Lemma 2.8, under
Eq. (5):
`α²(w) * J̃_M(x, y, z) - (-1)^(l*(i+j+k)) • (α²(x) * J̃_M(y, z, w)) +
(-1)^((j+k)*(l+i)) • (α²(y) * J̃_M(z, w, x)) - (-1)^(k*(i+j+l)) • (α²(z) * J̃_M(w, x, y)) =
3 • (J̃_M(w * x, α(y), α(z)) + (-1)^((j+k)*(l+i)) • J̃_M(y * z, α(w), α(x)))`. -/
theorem lemma2_8_eq_s6 (halt : SatisfiesHomMalcevAltIdentity ℳ)
    {l i j k : ZMod 2} {w x y z : M}
    (hw : w ∈ ℳ l) (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w))
        (homSuperJacobian ℳ i j k x y z) -
      koszulSign l (i + j + k) •
        HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x))
          (homSuperJacobian ℳ j k l y z w) +
      koszulSign (j + k) (l + i) •
        HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y))
          (homSuperJacobian ℳ k l i z w x) -
      koszulSign k (i + j + l) •
        HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ z))
          (homSuperJacobian ℳ l i j w x y) =
    (3 : R) • (homSuperJacobian ℳ (l + i) j k
        (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) +
      koszulSign (j + k) (l + i) •
        homSuperJacobian ℳ (j + k) l i
          (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ x)) := by
  have h1 := lemma2_5_part2 ℳ hw hx hy hz
  have hg1 := lemma2_7_eq_s3 ℳ halt hw hx hy hz
  have hg2 := lemma2_7_eq_s3 ℳ halt hx hw hy hz
  have h0 : cyclicJacobiSumG ℳ l i j k w x y z -
      koszulSign i l • cyclicJacobiSumG ℳ i l j k x w y z = 0 := by
    rw [hg1, hg2, smul_zero, sub_self]
  rw [h1]
  rw [← add_zero (homSuperJacobian ℳ (l + i) j k
        (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) +
      koszulSign (j + k) (i + l) •
        homSuperJacobian ℳ (j + k) l i
          (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ x) +
      koszulSign i (j + k) •
        homSuperJacobian ℳ (l + j) k i
          (HomSuperalgebra.mul ℳ w y) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.twist ℳ x) +
      (koszulSign k (i + j) * koszulSign l (i + k)) •
        homSuperJacobian ℳ (k + i) l j
          (HomSuperalgebra.mul ℳ z x) (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ y) -
      koszulSign k (i + j + l) •
        homSuperJacobian ℳ (k + l) i j
          (HomSuperalgebra.mul ℳ z w) (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.twist ℳ y) -
      koszulSign l (i + j + k) •
        homSuperJacobian ℳ (i + j) k l
          (HomSuperalgebra.mul ℳ x y) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.twist ℳ w)),
    ← h0]
  simp only [cyclicJacobiSumG_apply, smul_add, smul_smul]
  have hx1 : homSuperJacobian ℳ (i + l) j k
      (HomSuperalgebra.mul ℳ x w) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) =
      -(koszulSign i l • homSuperJacobian ℳ (l + i) j k
        (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z)) := by
    rw [IsSuperAnticommutative.mul_skew hx hw, homSuperJacobian_neg_left,
      units_smul_homSuperJacobian_left, add_comm i l]
  have hx3 : homSuperJacobian ℳ (j + k) i l
      (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.twist ℳ w) =
      -(koszulSign i l • homSuperJacobian ℳ (j + k) l i
        (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ x)) :=
    homSuperJacobian_skew_right ℳ (HomSuperalgebra.mul_mem_grading hy hz)
      (HomSuperalgebra.twist_mem_grading hx) (HomSuperalgebra.twist_mem_grading hw)
  rw [hx1, hx3]
  simp only [smul_neg, smul_smul, koszulSign_mul_self, one_smul, ks_s6_term6, ks_s6_term7,
    ks_s6_term8, ks_s6_6]
  rw [show (3 : R) = 1 + 1 + 1 by norm_num]
  simp only [add_smul, one_smul]
  abel

/-- Lemma 2.8, Eq. (11) (`main.tex` line 277): in any super anticommutative Hom-superalgebra
over a characteristic-zero domain `R` with torsion-free module `M` satisfying Eq. (5)
(`SatisfiesHomMalcevAltIdentity`),
`G(w, x, y, z) = 2 • (J̃_M(w * x, α(y), α(z)) + (-1)^((j+k)*(l+i)) • J̃_M(y * z, α(w), α(x)))`. -/
theorem lemma2_8_eq_s5 [NoZeroDivisors R] [CharZero R] [Module.IsTorsionFree R M]
    (halt : SatisfiesHomMalcevAltIdentity ℳ)
    {l i j k : ZMod 2} {w x y z : M}
    (hw : w ∈ ℳ l) (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    auxG ℳ l i j k w x y z =
      (2 : R) • (homSuperJacobian ℳ (l + i) j k
          (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) +
        koszulSign (j + k) (l + i) •
          homSuperJacobian ℳ (j + k) l i
            (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ w)
            (HomSuperalgebra.twist ℳ x)) := by
  have hs4 := lemma2_7_eq_s4 ℳ halt hw hx hy hz
  have hs6 := lemma2_8_eq_s6 ℳ halt hw hx hy hz
  have hsum := congrArg₂ (· + ·) hs4 hs6
  have hcancel :
      (2 : R) • auxG ℳ l i j k w x y z -
        HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w))
          (homSuperJacobian ℳ i j k x y z) +
        koszulSign i l •
          HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x))
            (homSuperJacobian ℳ l j k w y z) -
        koszulSign (j + k) (i + l) •
          HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y))
            (homSuperJacobian ℳ k l i z w x) +
        koszulSign k (i + j + l) •
          HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ z))
            (homSuperJacobian ℳ l i j w x y) +
      (HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w))
          (homSuperJacobian ℳ i j k x y z) -
        koszulSign l (i + j + k) •
          HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x))
            (homSuperJacobian ℳ j k l y z w) +
        koszulSign (j + k) (l + i) •
          HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y))
            (homSuperJacobian ℳ k l i z w x) -
        koszulSign k (i + j + l) •
          HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ z))
            (homSuperJacobian ℳ l i j w x y)) =
      (2 : R) • auxG ℳ l i j k w x y z := by
    rw [homSuperJacobian_cycle_left ℳ hw hy hz, units_smul_mul_right, smul_smul,
      ks_s5_cancel, ks_s6_6]
    abel
  rw [hcancel] at hsum
  have hrhs :
      homSuperJacobian ℳ (l + i) j k
          (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) +
        koszulSign (i + l) (j + k) •
          homSuperJacobian ℳ (j + k) l i
            (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ x) +
      (3 : R) • (homSuperJacobian ℳ (l + i) j k
          (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) +
        koszulSign (j + k) (l + i) •
          homSuperJacobian ℳ (j + k) l i
            (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ x)) =
      (2 : R) • ((2 : R) • (homSuperJacobian ℳ (l + i) j k
          (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) +
        koszulSign (j + k) (l + i) •
          homSuperJacobian ℳ (j + k) l i
            (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ w)
            (HomSuperalgebra.twist ℳ x))) := by
    rw [koszulSign_comm (i + l) (j + k), add_comm i l]
    set X := homSuperJacobian ℳ (l + i) j k
        (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) +
      koszulSign (j + k) (l + i) •
        homSuperJacobian ℳ (j + k) l i
          (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ x)
    have h3 : (3 : R) • X = X + X + X := by
      rw [show (3 : R) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    rw [h3, two_smul, two_smul]
    abel
  rw [hrhs] at hsum
  exact smul_right_injective M (two_ne_zero (α := R)) hsum

end Lemma2_8

end Papers.arxiv_1708_03349
