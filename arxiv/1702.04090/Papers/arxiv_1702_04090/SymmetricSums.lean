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

public import PaperLib.NumberTheory.LSeries.LerchZeta
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Papers.arxiv_1702_04090.Defs

import PaperLib.Combinatorics.Enumerative.BellPolynomial
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Quadratic Symmetric Sums and Shifted Hurwitz Zeta Partition Identities

This module formalizes Section 4 (Part A: Eqs. (28)–(35)) of Victor Kowalenko, *Generalized
Cosecant Numbers and the Hurwitz Zeta Function* (`arXiv:1702.04090`, submitted 2017-02-14, updated
2018-08-09), connecting generalized cosecant numbers $c_{2v, i}$ to quadratic elementary symmetric
polynomials $s(v, n)$, shifted Hurwitz zeta tail values $\zeta(2r) - \zeta(2r, v)$, Newton's
recurrence for reciprocal sums, and the general partition-multiplicity expansion, under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_1702_04090.hurwitzZetaShift`: non-periodic Hurwitz zeta function
  $\zeta(s, a) = \sum_{n=0}^{\infty} (n + a)^{-s}$ via `lerchZeta 0 a s`, together with
  `riemannZeta_sub_hurwitzZetaShift_nat`.
- `Papers.arxiv_1702_04090.quadEsymm`: $n$-th elementary symmetric polynomial $s(v, n)$ in
  $\{1^2, 2^2, \dots, (v-1)^2\}$, recurrence `quadEsymm_succ_succ`, ordered-tuple identity
  `quadEsymm_eq_sum_strictMono`, central identity `genCosecant_two_mul_eq_quadEsymm` (and Gamma
  versions `genCosecant_two_mul_eq_real_gamma_quadEsymm`,
  `genCosecant_two_mul_eq_complex_gamma_quadEsymm`), and low-$n$ formulas `quadEsymm_one`,
  `quadEsymm_two`.
- `Papers.arxiv_1702_04090.invSqEsymm`, `Papers.arxiv_1702_04090.invEvenPowSum`: reciprocal
  square symmetric sums $s(v, v - 1 - m)/(v - 1)!^2$, Newton recurrence
  `mul_invSqEsymm_eq_sum`, general partition expansion `quadEsymm_sub_eq_sum_partitionMult`,
  repaired complementary-index formulas `quadEsymm_sub_one`, `quadEsymm_sub_two`, and compiling
  counterexamples for literal printed discrepancies in Eq. (29), Eq. (35), and the partition prose.

## Source correspondence

Compiled manuscript `main.tex` (Section 4, lines 535–604):

- Hurwitz zeta shift: `hurwitzZetaShift`, `hurwitzZetaShift_def`,
  `hasSum_hurwitzZetaShift_of_one_lt_re`, `hurwitzZetaShift_one`, `hurwitzZetaShift_add_one`,
  `riemannZeta_sub_hurwitzZetaShift_nat`.
- Section 4, Eqs. (28)–(30): `quadEsymm`, `quadEsymm_def`, `quadEsymm_zero_right`,
  `quadEsymm_eq_zero_of_le`, `quadEsymm_one_left_succ`, `quadEsymm_succ_succ`,
  `quadEsymm_eq_mvPolynomial_esymm`, `quadEsymm_eq_sum_strictMono`,
  `sum_strictMono_lt_sub_one_ne_quadEsymm`, `genCosecant_two_mul_eq_quadEsymm`,
  `genCosecant_two_mul_eq_real_gamma_quadEsymm`,
  `genCosecant_two_mul_eq_complex_gamma_quadEsymm`, `quadEsymm_one`, `quadEsymm_two`.
- Section 4, Eqs. (31)–(35) and partition expansion: `invSqEsymm`, `invSqEsymm_def`,
  `invEvenPowSum`, `invEvenPowSum_def`, `invEvenPowSum_eq_zeta_sub`,
  `quadEsymm_sub_eq_mvPolynomial_esymm`, `mul_invSqEsymm_eq_sum`,
  `quadEsymm_sub_eq_prod_mul_sum_strictMono`, `quadEsymm_sub_eq_gamma_sum_injective`,
  `quadEsymm_sub_ne_nested_prod_eq14b`, `quadEsymm_sub_eq_sum_partitionMult`,
  `quadEsymm_sub_ne_paper_prose_partition`, `quadEsymm_sub_four_ne_paper_prose_partition`,
  `quadEsymm_sub_one`, `quadEsymm_sub_two`.

## Formalization notes

- In Section 4, Eq. (29) (line 543 of `main.tex`), the upper summation limit is printed as
  `i_n < v - 1` rather than `i_n \le v - 1` (`quadEsymm_eq_sum_strictMono`,
  `sum_strictMono_lt_sub_one_ne_quadEsymm`).
- In Section 4, Eq. (35) (lines 590–592 of `main.tex`), the middle expression places
  $\prod_{k=1}^{\ell-1} 1/j_k^2$ inside $\prod_{i=1}^{v-1}$ instead of outside
  (`quadEsymm_sub_eq_prod_mul_sum_strictMono`, `quadEsymm_sub_ne_nested_prod_eq14b`).
- In Section 4, lines 600–603 of `main.tex`, the prose expanding the distinct-index sum inside
  Eq. (35)'s outer factor $\Gamma(v)^2 / (\ell - 1)!$ states sign $(-1)^{N_k + 1}$
  (rather than $(-1)^{\ell - 1 - N_k}$) and numerator $N_k!$ (rather than $(\ell - 1)!$, which
  cancels the outer $1/(\ell - 1)!$) (`quadEsymm_sub_eq_sum_partitionMult`,
  `quadEsymm_sub_ne_paper_prose_partition`, `quadEsymm_sub_four_ne_paper_prose_partition`).
-/

@[expose] public section

namespace Papers.arxiv_1702_04090

/-! ### 1. Non-Periodic Hurwitz Zeta Shift -/

/-- Non-periodic Hurwitz zeta function $\zeta(s, a) = \sum_{n=0}^{\infty} (n + a)^{-s}$ defined via
`lerchZeta 0 a s` (equal to `0` for `a ≤ 0`). -/
noncomputable def hurwitzZetaShift (s : ℂ) (a : ℝ) : ℂ :=
  lerchZeta 0 a s

/-- Definitional unfolding of `hurwitzZetaShift`. -/
theorem hurwitzZetaShift_def (s : ℂ) (a : ℝ) :
    hurwitzZetaShift s a = lerchZeta 0 a s := rfl

/-- Dirichlet series representation of `hurwitzZetaShift s a` for `0 < a` and `1 < s.re`. -/
theorem hasSum_hurwitzZetaShift_of_one_lt_re {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ 1 / ((n + a : ℝ) : ℂ) ^ s) (hurwitzZetaShift s a) := by
  simpa [hurwitzZetaShift_def] using hasSum_lerchZeta_of_one_lt_re 0 ha hs

/-- Specialization `hurwitzZetaShift s 1 = riemannZeta s`. -/
@[simp]
theorem hurwitzZetaShift_one (s : ℂ) : hurwitzZetaShift s 1 = riemannZeta s := by
  rw [hurwitzZetaShift_def, lerchZeta_zero_one_eq_riemannZeta]

/-- Unit shift identity `hurwitzZetaShift s (a + 1) = hurwitzZetaShift s a - a ^ (-s)` for
`0 < a`. -/
theorem hurwitzZetaShift_add_one {a : ℝ} (ha : 0 < a) (s : ℂ) :
    hurwitzZetaShift s (a + 1) = hurwitzZetaShift s a - (a : ℂ) ^ (-s) := by
  rw [hurwitzZetaShift_def, hurwitzZetaShift_def]
  exact lerchZeta_beta_add_one_of_int ⟨0, by simp⟩ ha s

/-- Finite difference between `riemannZeta s` and `hurwitzZetaShift s v` for integers `1 ≤ v`:
$\zeta(s) - \zeta(s, v) = \sum_{k=1}^{v - 1} k^{-s}$. -/
theorem riemannZeta_sub_hurwitzZetaShift_nat {v : ℕ} (hv : 1 ≤ v) (s : ℂ) :
    riemannZeta s - hurwitzZetaShift s (v : ℝ) =
      ∑ k ∈ Finset.Icc 1 (v - 1), 1 / (k : ℂ) ^ s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hv
  clear hv
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    have hpos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr hm1
    have hshift := hurwitzZetaShift_add_one hpos s
    rw [show (((m + 1 : ℕ) : ℝ) + 1) = ((m + 1 + 1 : ℕ) : ℝ) by push_cast; ring] at hshift
    rw [Nat.add_sub_cancel, Finset.sum_Icc_succ_top hm1]
    have hih := ih
    rw [Nat.add_sub_cancel] at hih
    calc
      riemannZeta s - hurwitzZetaShift s ((m + 1 + 1 : ℕ) : ℝ)
          = (riemannZeta s - hurwitzZetaShift s ((m + 1 : ℕ) : ℝ)) +
              (((m + 1 : ℕ) : ℝ) : ℂ) ^ (-s) := by rw [hshift]; ring
      _ = (∑ k ∈ Finset.Icc 1 m, 1 / (k : ℂ) ^ s) + 1 / ((m + 1 : ℕ) : ℂ) ^ s := by
            rw [hih, Complex.ofReal_natCast, one_div, Complex.cpow_neg]

/-! ### 2. Quadratic Elementary Symmetric Polynomials and Eqs. (28)–(30) -/

/-- The $n$-th elementary symmetric polynomial $s(v, n)$ in the squared integers
$\{1^2, 2^2, \dots, (v - 1)^2\}$. -/
def quadEsymm (v n : ℕ) : ℕ :=
  ∑ A ∈ (Finset.Icc 1 (v - 1)).powersetCard n, ∏ i ∈ A, i ^ 2

/-- Definitional unfolding of `quadEsymm`. -/
theorem quadEsymm_def (v n : ℕ) :
    quadEsymm v n = ∑ A ∈ (Finset.Icc 1 (v - 1)).powersetCard n, ∏ i ∈ A, i ^ 2 := rfl

/-- Zeroth quadratic elementary symmetric polynomial $s(v, 0) = 1$. -/
@[simp]
theorem quadEsymm_zero_right (v : ℕ) : quadEsymm v 0 = 1 := by
  simp [quadEsymm_def]

/-- Vanishing of $s(v, n)$ when $1 \le v \le n$. -/
theorem quadEsymm_eq_zero_of_le {v n : ℕ} (hv : 1 ≤ v) (hvn : v ≤ n) :
    quadEsymm v n = 0 := by
  rw [quadEsymm_def, Finset.powersetCard_eq_empty.mpr]
  · simp
  · rw [Nat.card_Icc]; omega

/-- Vanishing of $s(1, n + 1) = 0$. -/
@[simp]
theorem quadEsymm_one_left_succ (n : ℕ) : quadEsymm 1 (n + 1) = 0 :=
  quadEsymm_eq_zero_of_le le_rfl (Nat.le_add_left 1 n)

/-- Pascal-type recurrence for `quadEsymm` when $1 \le v$:
$s(v + 1, n + 1) = s(v, n + 1) + v^2 s(v, n)$. -/
theorem quadEsymm_succ_succ {v : ℕ} (hv : 1 ≤ v) (n : ℕ) :
    quadEsymm (v + 1) (n + 1) = quadEsymm v (n + 1) + v ^ 2 * quadEsymm v n := by
  rw [quadEsymm_def, quadEsymm_def, quadEsymm_def, Nat.add_sub_cancel]
  have hIcc : Finset.Icc 1 v = insert v (Finset.Icc 1 (v - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hv_not : v ∉ Finset.Icc 1 (v - 1) := by
    rw [Finset.mem_Icc]; omega
  rw [hIcc, Finset.powersetCard_succ_insert hv_not, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hvA : v ∉ A := fun hmem ↦
        hv_not ((Finset.mem_powersetCard.mp hA).1 hmem)
      rw [Finset.prod_insert hvA]
    · intro A hA B hB hab
      have hvA : v ∉ A := fun hmem ↦ hv_not ((Finset.mem_powersetCard.mp hA).1 hmem)
      have hvB : v ∉ B := fun hmem ↦ hv_not ((Finset.mem_powersetCard.mp hB).1 hmem)
      ext x
      have hx := Finset.ext_iff.mp hab x
      simp only [Finset.mem_insert] at hx
      constructor
      · intro hxA
        rcases hx.mp (Or.inr hxA) with rfl | hxB
        · exact absurd hxA hvA
        · exact hxB
      · intro hxB
        rcases hx.mpr (Or.inr hxB) with rfl | hxA
        · exact absurd hxB hvB
        · exact hxA
  · rw [Finset.disjoint_left]
    intro A hA1 hA2
    rw [Finset.mem_image] at hA2
    rcases hA2 with ⟨B, _, rfl⟩
    exact hv_not ((Finset.mem_powersetCard.mp hA1).1 (Finset.mem_insert_self v B))

private def finSuccEmb (n : ℕ) : Fin n ↪ ℕ :=
  ⟨fun j ↦ j.1 + 1, fun a b h ↦ by ext; exact Nat.succ.inj h⟩

private lemma finSuccEmb_map_univ (n : ℕ) :
    Finset.univ.map (finSuccEmb n) = Finset.Icc 1 n := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Icc, finSuccEmb]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨Nat.succ_pos j.1, j.2⟩
  · rintro ⟨hx1, hxn⟩; refine ⟨⟨x - 1, by omega⟩, ?_⟩
    change (x - 1) + 1 = x; omega

private lemma eval_esymm_fin_eq_sum_Icc {R : Type*} [CommSemiring R]
    (v k : ℕ) (f : ℕ → R) :
    MvPolynomial.eval (fun j : Fin (v - 1) ↦ f (j.1 + 1))
        (MvPolynomial.esymm (Fin (v - 1)) R k) =
      ∑ A ∈ (Finset.Icc 1 (v - 1)).powersetCard k, ∏ j ∈ A, f j := by
  rw [MvPolynomial.esymm, map_sum]
  simp_rw [map_prod, MvPolynomial.eval_X]
  rw [← finSuccEmb_map_univ (v - 1), Finset.powersetCard_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change ∏ j ∈ s, f (j.1 + 1) = ∏ j ∈ s.map (finSuccEmb (v - 1)), f j
  rw [Finset.prod_map]
  rfl

/-- Characterization of `quadEsymm v n` via `MvPolynomial.esymm`. -/
theorem quadEsymm_eq_mvPolynomial_esymm (v n : ℕ) :
    quadEsymm v n =
      MvPolynomial.eval (fun j : Fin (v - 1) ↦ (j.1 + 1) ^ 2)
        (MvPolynomial.esymm (Fin (v - 1)) ℕ n) := by
  rw [quadEsymm_def, eval_esymm_fin_eq_sum_Icc v n (fun j ↦ j ^ 2)]

/-- Ordered-tuple characterization of $s(v, n)$ with upper bound $\le v - 1$. -/
theorem quadEsymm_eq_sum_strictMono (v n : ℕ) :
    quadEsymm v n =
      ∑ f ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 (v - 1)).filter StrictMono,
        ∏ r : Fin n, (f r) ^ 2 := by
  rw [quadEsymm_def]
  let S := (Finset.Icc 1 (v - 1)).powersetCard n
  let T := (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 (v - 1)).filter StrictMono
  refine Finset.sum_bij (s := S) (t := T)
      (fun A hA ↦ A.orderEmbOfFin (Finset.mem_powersetCard.mp hA).2)
      ?_ ?_ ?_ ?_
  · intro A hA
    have hcard : A.card = n := (Finset.mem_powersetCard.mp hA).2
    have hsub : A ⊆ Finset.Icc 1 (v - 1) := (Finset.mem_powersetCard.mp hA).1
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun r ↦ hsub (Finset.orderEmbOfFin_mem A hcard r),
      (A.orderEmbOfFin hcard).strictMono⟩
  · intro A hA B hB hab
    have hA_card := (Finset.mem_powersetCard.mp hA).2
    have hB_card := (Finset.mem_powersetCard.mp hB).2
    have hmap : Finset.image (A.orderEmbOfFin hA_card) Finset.univ =
        Finset.image (B.orderEmbOfFin hB_card) Finset.univ :=
      congrArg (fun f : Fin n → ℕ ↦ Finset.image f Finset.univ) hab
    simpa only [Finset.image_orderEmbOfFin_univ] using hmap
  · intro f hf
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hf
    let A := Finset.image f Finset.univ
    have hcard : A.card = n := by
      rw [Finset.card_image_of_injective _ hf.2.injective, Finset.card_fin]
    have hA : A ∈ S := Finset.mem_powersetCard.mpr
      ⟨Finset.image_subset_iff.mpr fun r _ ↦ hf.1 r, hcard⟩
    refine ⟨A, hA, ?_⟩
    symm
    exact Finset.orderEmbOfFin_unique hcard
      (fun r ↦ Finset.mem_image_of_mem f (Finset.mem_univ r)) hf.2
  · intro A hA
    have hcard := (Finset.mem_powersetCard.mp hA).2
    have hbij : (Finset.univ.map (A.orderEmbOfFin hcard).toEmbedding : Finset ℕ) = A :=
      Finset.map_orderEmbOfFin_univ A hcard
    conv_lhs => rw [← hbij, Finset.prod_map]
    rfl

/-- Counterexample witnessing that the strict upper bound `< v - 1` disagrees with `quadEsymm v n`
at `v = 3, n = 1`. -/
theorem sum_strictMono_lt_sub_one_ne_quadEsymm :
    ∑ f ∈ (Fintype.piFinset fun _ : Fin 1 ↦ (Finset.Icc 1 2).filter (· < 2)).filter StrictMono,
        ∏ r : Fin 1, (f r) ^ 2 ≠ quadEsymm 3 1 := by
  have h1 : (Finset.Icc 1 2).filter (· < 2) = {1} := by decide
  have h2 : ((Fintype.piFinset fun _ : Fin 1 ↦ ({1} : Finset ℕ)).filter StrictMono) =
      {fun _ : Fin 1 ↦ 1} := by
    ext f
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨hf, _⟩; ext r; exact hf r
    · rintro rfl; exact ⟨fun _ ↦ rfl, fun _ _ h ↦ absurd h (by omega)⟩
  rw [h1, h2, Finset.sum_singleton]
  have hq : quadEsymm 3 1 = 5 := by decide
  rw [hq]
  norm_num

private lemma genCosecant_two_mul_eq_quadEsymm_rat {v i : ℕ} (hi : i < v) :
    genCosecant (2 * (v : ℚ)) i =
      (2 : ℚ) ^ (2 * i) *
        ((((2 * v - 2 * i - 1).factorial : ℚ) / ((2 * v - 1).factorial : ℚ))) *
        (quadEsymm v i : ℚ) := by
  induction v generalizing i with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ v ih =>
    rcases eq_or_ne v 0 with rfl | hv0
    · obtain rfl : i = 0 := by omega
      simp [genCosecant_zero_right]
    · have hv1 : 1 ≤ v := Nat.pos_of_ne_zero hv0
      cases i with
      | zero =>
        simp only [Nat.mul_zero, pow_zero, one_mul, Nat.sub_zero, quadEsymm_zero_right,
          Nat.cast_one, mul_one, genCosecant_zero_right]
        have hfac : ((2 * (v + 1) - 1).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [div_self hfac]
      | succ k =>
        have hk : k < v := by omega
        have hrec := genCosecant_add_two_recurrence (2 * (v : ℚ)) k
        have h2v : (2 : ℚ) * ((v + 1 : ℕ) : ℚ) = 2 * (v : ℚ) + 2 := by push_cast; ring
        have hcoeff_pos : (2 * (v : ℚ)) * (2 * (v : ℚ) + 1) ≠ 0 := by positivity
        have ih_k := ih hk
        have hterm1 : (2 * (k : ℚ) + 2 - 2 * (v : ℚ)) * (2 * (k : ℚ) + 1 - 2 * (v : ℚ)) *
              genCosecant (2 * (v : ℚ)) (k + 1) =
            (2 * (k : ℚ) + 2 - 2 * (v : ℚ)) * (2 * (k : ℚ) + 1 - 2 * (v : ℚ)) *
              ((2 : ℚ) ^ (2 * (k + 1)) *
                ((((2 * v - 2 * (k + 1) - 1).factorial : ℚ) /
                  ((2 * v - 1).factorial : ℚ))) *
                (quadEsymm v (k + 1) : ℚ)) := by
          rcases Nat.eq_or_lt_of_le hk with heq | hlt
          · have hkv : k + 1 = v := by omega
            have h0 : 2 * (k : ℚ) + 2 - 2 * (v : ℚ) = 0 := by
              rw [← hkv]; push_cast; ring
            rw [hkv, quadEsymm_eq_zero_of_le hv1 le_rfl, Nat.cast_zero, mul_zero, h0, zero_mul,
              zero_mul, zero_mul]
          · rw [ih hlt]
        rw [h2v]
        apply mul_left_cancel₀ hcoeff_pos
        rw [hrec, hterm1, ih_k, quadEsymm_succ_succ hv1 k]
        have hfac1 : ((2 * (v + 1) - 1).factorial : ℚ) =
            (2 * (v : ℚ) + 1) * (2 * (v : ℚ)) * ((2 * v - 1).factorial : ℚ) := by
          have h1 : 2 * (v + 1) - 1 = (2 * v - 1 + 1) + 1 := by omega
          rw [h1, Nat.factorial_succ, Nat.factorial_succ]
          have ha : 2 * v - 1 + 1 + 1 = 2 * v + 1 := by omega
          have hb : 2 * v - 1 + 1 = 2 * v := by omega
          rw [ha, hb]
          push_cast; ring
        have hidx : 2 * (v + 1) - 2 * (k + 1) - 1 = 2 * v - 2 * k - 1 := by omega
        have hnz1 : (2 * (v : ℚ) + 1) * (2 * (v : ℚ)) ≠ 0 := by positivity
        have hnz2 : ((2 * v - 1).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hidx, hfac1]
        rcases Nat.eq_or_lt_of_le (show k + 1 ≤ v by omega) with hkv | hlt
        · have h0 : 2 * (k : ℚ) + 2 - 2 * (v : ℚ) = 0 := by
            rw [← hkv]; push_cast; ring
          have hq0 : quadEsymm v (k + 1) = 0 := by
            rw [hkv]; exact quadEsymm_eq_zero_of_le hv1 le_rfl
          rw [h0, zero_mul, zero_mul, zero_add, hq0]
          push_cast
          field_simp
          ring
        · have hfac2 : ((2 * v - 2 * k - 1).factorial : ℚ) =
              (2 * (v : ℚ) - 2 * (k : ℚ) - 1) * (2 * (v : ℚ) - 2 * (k : ℚ) - 2) *
                ((2 * v - 2 * (k + 1) - 1).factorial : ℚ) := by
            have h1 : 2 * v - 2 * k - 1 = (2 * v - 2 * (k + 1) - 1 + 1) + 1 := by omega
            rw [h1, Nat.factorial_succ, Nat.factorial_succ]
            have ha : 2 * v - 2 * (k + 1) - 1 + 1 + 1 = 2 * v - 2 * k - 1 := by omega
            have hb : 2 * v - 2 * (k + 1) - 1 + 1 = 2 * v - 2 * k - 2 := by omega
            rw [ha, hb]
            have hca : ((2 * v - 2 * k - 1 : ℕ) : ℚ) = 2 * (v : ℚ) - 2 * (k : ℚ) - 1 := by
              have hle1 : 2 * k + 1 ≤ 2 * v := by omega
              rw [show 2 * v - 2 * k - 1 = 2 * v - (2 * k + 1) by omega, Nat.cast_sub hle1]
              push_cast; ring
            have hcb : ((2 * v - 2 * k - 2 : ℕ) : ℚ) = 2 * (v : ℚ) - 2 * (k : ℚ) - 2 := by
              have hle2 : 2 * k + 2 ≤ 2 * v := by omega
              rw [show 2 * v - 2 * k - 2 = 2 * v - (2 * k + 2) by omega, Nat.cast_sub hle2]
              push_cast; ring
            push_cast
            rw [hca, hcb]; ring
          rw [hfac2]
          push_cast
          field_simp
          ring

/-- Central identity relating generalized cosecant numbers $c_{2v, i}$ ($i < v$) to quadratic
elementary symmetric polynomials $s(v, i)$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem genCosecant_two_mul_eq_quadEsymm {R : Type*} [CommRing R] [Algebra ℚ R] {v i : ℕ}
    (hi : i < v) :
    genCosecant (2 * (v : R)) i =
      (2 : R) ^ (2 * i) *
        algebraMap ℚ R
          ((((2 * v - 2 * i - 1).factorial : ℚ) / ((2 * v - 1).factorial : ℚ))) *
        (quadEsymm v i : R) := by
  have hrat := congrArg (algebraMap ℚ R) (genCosecant_two_mul_eq_quadEsymm_rat hi)
  have hmap : algebraMap ℚ R (genCosecant (2 * (v : ℚ)) i) = genCosecant (2 * (v : R)) i := by
    rw [map_genCosecant, map_mul, map_ofNat, map_natCast]
  rw [hmap] at hrat
  simpa only [map_mul, map_pow, map_ofNat, map_natCast] using hrat

/-- Real Gamma form of the central identity:
$c_{2v, i} = 2^{2i} \frac{\Gamma(2v - 2i)}{\Gamma(2v)} s(v, i)$ for $i < v$. -/
theorem genCosecant_two_mul_eq_real_gamma_quadEsymm {v i : ℕ} (hi : i < v) :
    genCosecant (2 * (v : ℝ)) i =
      (2 : ℝ) ^ (2 * i) * (Real.Gamma (2 * (v : ℝ) - 2 * (i : ℝ)) / Real.Gamma (2 * (v : ℝ))) *
        (quadEsymm v i : ℝ) := by
  rw [genCosecant_two_mul_eq_quadEsymm hi]
  congr 2
  have h1 : 2 * (v : ℝ) - 2 * (i : ℝ) = ((2 * v - 2 * i - 1 : ℕ) : ℝ) + 1 := by
    have hle : 2 * i ≤ 2 * v := by omega
    rw [show 2 * v - 2 * i - 1 = 2 * v - (2 * i + 1) by omega]
    have hle1 : 2 * i + 1 ≤ 2 * v := by omega
    rw [Nat.cast_sub hle1]; push_cast; ring
  have h2 : 2 * (v : ℝ) = ((2 * v - 1 : ℕ) : ℝ) + 1 := by
    have hpos : 1 ≤ 2 * v := by omega
    rw [Nat.cast_sub hpos]; push_cast; ring
  rw [h1, h2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast]

/-- Complex Gamma form of the central identity:
$c_{2v, i} = 2^{2i} \frac{\Gamma(2v - 2i)}{\Gamma(2v)} s(v, i)$ for $i < v$. -/
theorem genCosecant_two_mul_eq_complex_gamma_quadEsymm {v i : ℕ} (hi : i < v) :
    genCosecant (2 * (v : ℂ)) i =
      (2 : ℂ) ^ (2 * i) *
        (Complex.Gamma (2 * (v : ℂ) - 2 * (i : ℂ)) / Complex.Gamma (2 * (v : ℂ))) *
        (quadEsymm v i : ℂ) := by
  rw [genCosecant_two_mul_eq_quadEsymm hi]
  congr 2
  have h1 : 2 * (v : ℂ) - 2 * (i : ℂ) = ((2 * v - 2 * i - 1 : ℕ) : ℂ) + 1 := by
    have hle1 : 2 * i + 1 ≤ 2 * v := by omega
    rw [show 2 * v - 2 * i - 1 = 2 * v - (2 * i + 1) by omega, Nat.cast_sub hle1]
    push_cast; ring
  have h2 : 2 * (v : ℂ) = ((2 * v - 1 : ℕ) : ℂ) + 1 := by
    have hpos : 1 ≤ 2 * v := by omega
    rw [Nat.cast_sub hpos]; push_cast; ring
  rw [h1, h2, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast]

/-- Closed form for $s(v, 1) = (v - 1) v (2 v - 1) / 6$ for $1 \le v$. -/
theorem quadEsymm_one {v : ℕ} (hv : 1 ≤ v) :
    (quadEsymm v 1 : ℚ) = ((v : ℚ) - 1) * v * (2 * v - 1) / 6 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hv
  clear hv
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    rw [quadEsymm_succ_succ hm1 0, quadEsymm_zero_right]
    push_cast
    rw [ih]
    push_cast
    ring

/-- Closed form for $s(v, 2) = \frac{5v + 1}{4 \cdot 6!} (2v - 4)_5$ for $1 \le v$. -/
theorem quadEsymm_two {v : ℕ} (hv : 1 ≤ v) :
    (quadEsymm v 2 : ℚ) =
      ((5 * (v : ℚ) + 1) / (4 * (Nat.factorial 6 : ℚ))) *
        (ascPochhammer ℚ 5).eval (2 * (v : ℚ) - 4) := by
  have hpoch : ∀ x : ℚ, (ascPochhammer ℚ 5).eval x =
      x * (x + 1) * (x + 2) * (x + 3) * (x + 4) := fun x ↦ by
    simp only [ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one, one_mul]
    ring
  rw [hpoch]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hv
  clear hv
  induction m with
  | zero =>
    rw [zero_add, quadEsymm_eq_zero_of_le le_rfl (by decide)]
    norm_num [Nat.factorial]
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    rw [quadEsymm_succ_succ hm1 1]
    push_cast
    rw [ih, quadEsymm_one hm1]
    norm_num [Nat.factorial]
    ring

/-! ### 3. Complementary-Index Formulas and Newton Identities -/

/-- Scaled complementary quadratic symmetric sum
$\mathrm{invSqEsymm}(v, m) = s(v, v - 1 - m) / (v - 1)!^2$. -/
noncomputable def invSqEsymm (v m : ℕ) : ℚ :=
  (quadEsymm v (v - 1 - m) : ℚ) / (((v - 1).factorial : ℚ) ^ 2)

/-- Definitional unfolding of `invSqEsymm`. -/
theorem invSqEsymm_def (v m : ℕ) :
    invSqEsymm v m = (quadEsymm v (v - 1 - m) : ℚ) / (((v - 1).factorial : ℚ) ^ 2) := rfl

/-- Finite even reciprocal power sum $\sum_{j=1}^{v - 1} j^{-2r}$. -/
def invEvenPowSum (v r : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc 1 (v - 1), 1 / (j : ℚ) ^ (2 * r)

/-- Definitional unfolding of `invEvenPowSum`. -/
theorem invEvenPowSum_def (v r : ℕ) :
    invEvenPowSum v r = ∑ j ∈ Finset.Icc 1 (v - 1), 1 / (j : ℚ) ^ (2 * r) := rfl

/-- Identification of `(invEvenPowSum v r : ℂ)` with
`riemannZeta (2 * r) - hurwitzZetaShift (2 * r) v` for `1 ≤ v`. -/
theorem invEvenPowSum_eq_zeta_sub {v : ℕ} (hv : 1 ≤ v) (r : ℕ) :
    (invEvenPowSum v r : ℂ) =
      riemannZeta (2 * (r : ℂ)) - hurwitzZetaShift (2 * (r : ℂ)) (v : ℝ) := by
  rw [riemannZeta_sub_hurwitzZetaShift_nat hv, invEvenPowSum_def]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hr : (2 * (r : ℂ)) = ((2 * r : ℕ) : ℂ) := by push_cast; ring
  rw [hr, Complex.cpow_natCast]

private lemma prod_Icc_eq_factorial (k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, i = k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), ih, Nat.factorial_succ]
    ring

private lemma prod_Icc_sq_eq_factorial_sq (k : ℕ) :
    (∏ i ∈ Finset.Icc 1 k, (i : ℚ) ^ 2) = ((k.factorial : ℚ) ^ 2) := by
  rw [Finset.prod_pow, ← Nat.cast_prod, prod_Icc_eq_factorial]

/-- Complementary-index formula expressing $s(v, v - \ell)$ in terms of `MvPolynomial.esymm`
evaluated at $1 / j^2$ ($1 \le \ell \le v$). -/
theorem quadEsymm_sub_eq_mvPolynomial_esymm {v ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓv : ℓ ≤ v) :
    (quadEsymm v (v - ℓ) : ℚ) =
      ((v - 1).factorial : ℚ) ^ 2 *
        MvPolynomial.eval (fun j : Fin (v - 1) ↦ 1 / ((j.1 + 1 : ℚ) ^ 2))
          (MvPolynomial.esymm (Fin (v - 1)) ℚ (ℓ - 1)) := by
  have hes := eval_esymm_fin_eq_sum_Icc (R := ℚ) v (ℓ - 1) (fun j ↦ 1 / ((j : ℚ) ^ 2))
  have hfun : (fun j : Fin (v - 1) ↦ 1 / (((j.1 + 1 : ℕ) : ℚ) ^ 2)) =
      (fun j : Fin (v - 1) ↦ 1 / ((j.1 + 1 : ℚ) ^ 2)) := by
    ext j; push_cast; rfl
  rw [hfun] at hes
  rw [quadEsymm_def, hes, Finset.mul_sum, Nat.cast_sum]
  have hcardIcc : (Finset.Icc 1 (v - 1)).card = v - 1 := by simp [Nat.card_Icc]
  refine Finset.sum_bij (s := (Finset.Icc 1 (v - 1)).powersetCard (v - ℓ))
      (t := (Finset.Icc 1 (v - 1)).powersetCard (ℓ - 1))
      (fun A _ ↦ Finset.Icc 1 (v - 1) \ A)
      ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hA
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff_of_subset hsub, hcardIcc, hcard]
    omega
  · intro A hA B hB hab
    have hAsub := (Finset.mem_powersetCard.mp hA).1
    have hBsub := (Finset.mem_powersetCard.mp hB).1
    rw [← Finset.sdiff_sdiff_eq_self hAsub, ← Finset.sdiff_sdiff_eq_self hBsub, hab]
  · intro B hB
    obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.mp hB
    refine ⟨Finset.Icc 1 (v - 1) \ B, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩, ?_⟩
    · rw [Finset.card_sdiff_of_subset hBsub, hcardIcc, hBcard]
      omega
    · exact Finset.sdiff_sdiff_eq_self hBsub
  · intro A hA
    have hAsub := (Finset.mem_powersetCard.mp hA).1
    rw [Nat.cast_prod]
    have hsplit : (∏ i ∈ Finset.Icc 1 (v - 1), (i : ℚ) ^ 2) =
        (∏ i ∈ A, (i : ℚ) ^ 2) * (∏ j ∈ Finset.Icc 1 (v - 1) \ A, (j : ℚ) ^ 2) := by
      rw [← Finset.prod_sdiff hAsub, mul_comm]
    have hnz : (∏ j ∈ Finset.Icc 1 (v - 1) \ A, (j : ℚ) ^ 2) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      have hjIcc : j ∈ Finset.Icc 1 (v - 1) := (Finset.mem_sdiff.mp hj).1
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjIcc).1
      exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
    rw [← prod_Icc_sq_eq_factorial_sq, hsplit]
    have hprod_inv : (∏ j ∈ Finset.Icc 1 (v - 1) \ A, (1 / (j : ℚ) ^ 2)) =
        (∏ j ∈ Finset.Icc 1 (v - 1) \ A, (j : ℚ) ^ 2)⁻¹ := by
      simp_rw [one_div, Finset.prod_inv_distrib]
    rw [hprod_inv, mul_assoc, mul_inv_cancel₀ hnz, mul_one]
    simp_rw [Nat.cast_pow]

/-- Newton's identity for the scaled reciprocal-square elementary symmetric sums `invSqEsymm v m`
and power sums `invEvenPowSum v j` ($m \le v - 1$). -/
theorem mul_invSqEsymm_eq_sum {v m : ℕ} (hv : 1 ≤ v) (hm : m ≤ v - 1) :
    (m : ℚ) * invSqEsymm v m =
      ∑ j ∈ Finset.Icc 1 m, (-1 : ℚ) ^ (j - 1) * invSqEsymm v (m - j) * invEvenPowSum v j := by
  have hinv : ∀ k ≤ v - 1, invSqEsymm v k =
      MvPolynomial.eval (fun j : Fin (v - 1) ↦ 1 / ((j.1 + 1 : ℚ) ^ 2))
        (MvPolynomial.esymm (Fin (v - 1)) ℚ k) := fun k hk ↦ by
    rw [invSqEsymm_def]
    have hq := quadEsymm_sub_eq_mvPolynomial_esymm (v := v) (ℓ := k + 1)
      (Nat.succ_pos k) (by omega)
    have hsub : v - (k + 1) = v - 1 - k := by omega
    rw [hsub, Nat.add_sub_cancel] at hq
    rw [hq]
    have hfac : ((v - 1).factorial : ℚ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    field_simp
  have hpsum : ∀ r : ℕ, 1 ≤ r →
      MvPolynomial.eval (fun j : Fin (v - 1) ↦ 1 / ((j.1 + 1 : ℚ) ^ 2))
          (MvPolynomial.psum (Fin (v - 1)) ℚ r) =
        invEvenPowSum v r := fun r _ ↦ by
    rw [MvPolynomial.psum, map_sum, invEvenPowSum_def]
    simp_rw [map_pow, MvPolynomial.eval_X, one_div, ← inv_pow, ← pow_mul, mul_comm 2 r]
    let e : Fin (v - 1) ≃ Finset.Icc 1 (v - 1) :=
      { toFun := fun j ↦ ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos j.1, j.2⟩⟩
        invFun := fun x ↦ ⟨x.1 - 1, by have hx := Finset.mem_Icc.mp x.2; omega⟩
        left_inv := fun j ↦ by ext; simp
        right_inv := fun x ↦ by ext; have hx := Finset.mem_Icc.mp x.2; dsimp; omega }
    rw [← Finset.sum_coe_sort (Finset.Icc 1 (v - 1))]
    exact Fintype.sum_equiv e _ _ fun j ↦ by simp [e]
  rw [hinv m hm]
  have hnew := congrArg (MvPolynomial.eval (fun j : Fin (v - 1) ↦ 1 / ((j.1 + 1 : ℚ) ^ 2)))
    (MvPolynomial.mul_esymm_eq_sum (Fin (v - 1)) ℚ m)
  rw [map_mul, map_natCast, map_mul, map_pow, map_neg, map_one, map_sum] at hnew
  rw [hnew, Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hite :
      (∑ x ∈ Finset.range (m + 1),
          if x < m then
            MvPolynomial.eval (fun j : Fin (v - 1) ↦ 1 / ((j.1 + 1 : ℚ) ^ 2))
              ((-1) ^ x * MvPolynomial.esymm (Fin (v - 1)) ℚ x *
                MvPolynomial.psum (Fin (v - 1)) ℚ (m - x))
          else 0) =
        ∑ x ∈ Finset.range m,
          MvPolynomial.eval (fun j : Fin (v - 1) ↦ 1 / ((j.1 + 1 : ℚ) ^ 2))
            ((-1) ^ x * MvPolynomial.esymm (Fin (v - 1)) ℚ x *
              MvPolynomial.psum (Fin (v - 1)) ℚ (m - x)) := by
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl m), add_zero]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [ite_eq_left (Finset.mem_range.mp hx)]
  rw [hite, Finset.mul_sum]
  refine Finset.sum_bij (s := Finset.range m) (t := Finset.Icc 1 m) (fun a _ ↦ m - a)
      ?_ ?_ ?_ ?_
  · intro a ha; rw [Finset.mem_range] at ha; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb; omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨m - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro a ha
    rw [Finset.mem_range] at ha
    have hma : 1 ≤ m - a := by omega
    have ha_le : a ≤ v - 1 := by omega
    rw [map_mul, map_mul, map_pow, map_neg, map_one, hpsum (m - a) hma,
      ← hinv a ha_le, show m - (m - a) = a by omega]
    have hsign : (-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ a = (-1 : ℚ) ^ (m - a - 1) := by
      have hexp : m + 1 + a = (m - a - 1) + 2 * (a + 1) := by omega
      rw [← pow_add, hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    calc
      (-1 : ℚ) ^ (m + 1) * ((-1 : ℚ) ^ a * invSqEsymm v a * invEvenPowSum v (m - a))
          = ((-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ a) * invSqEsymm v a * invEvenPowSum v (m - a) := by
            ring
      _ = (-1 : ℚ) ^ (m - a - 1) * invSqEsymm v a * invEvenPowSum v (m - a) := by rw [hsign]

/-- Adjusted first equality of Eq. (35):
$s(v, v - \ell) = (v - 1)!^2 \sum_{1 \le j_1 < \dots < j_{\ell-1} \le v-1}
  \prod_{k=1}^{\ell-1} \frac{1}{j_k^2}$. -/
theorem quadEsymm_sub_eq_prod_mul_sum_strictMono {v ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓv : ℓ ≤ v) :
    (quadEsymm v (v - ℓ) : ℚ) =
      (∏ i ∈ Finset.Icc 1 (v - 1), (i : ℚ) ^ 2) *
        ∑ f ∈ (Fintype.piFinset fun _ : Fin (ℓ - 1) ↦ Finset.Icc 1 (v - 1)).filter StrictMono,
          ∏ k : Fin (ℓ - 1), 1 / ((f k : ℚ) ^ 2) := by
  have h1 := quadEsymm_sub_eq_mvPolynomial_esymm hℓ1 hℓv
  have hes := eval_esymm_fin_eq_sum_Icc (R := ℚ) v (ℓ - 1) (fun j ↦ 1 / ((j : ℚ) ^ 2))
  have hfun : (fun j : Fin (v - 1) ↦ 1 / (((j.1 + 1 : ℕ) : ℚ) ^ 2)) =
      (fun j : Fin (v - 1) ↦ 1 / ((j.1 + 1 : ℚ) ^ 2)) := by
    ext j; push_cast; rfl
  rw [hfun] at hes
  rw [h1, prod_Icc_sq_eq_factorial_sq, hes]
  congr 1
  let S := (Finset.Icc 1 (v - 1)).powersetCard (ℓ - 1)
  let T := (Fintype.piFinset fun _ : Fin (ℓ - 1) ↦ Finset.Icc 1 (v - 1)).filter StrictMono
  refine Finset.sum_bij (s := S) (t := T)
      (fun A hA ↦ A.orderEmbOfFin (Finset.mem_powersetCard.mp hA).2)
      ?_ ?_ ?_ ?_
  · intro A hA
    have hcard : A.card = ℓ - 1 := (Finset.mem_powersetCard.mp hA).2
    have hsub : A ⊆ Finset.Icc 1 (v - 1) := (Finset.mem_powersetCard.mp hA).1
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun r ↦ hsub (Finset.orderEmbOfFin_mem A hcard r),
      (A.orderEmbOfFin hcard).strictMono⟩
  · intro A hA B hB hab
    have hA_card := (Finset.mem_powersetCard.mp hA).2
    have hB_card := (Finset.mem_powersetCard.mp hB).2
    have hmap' : Finset.image (A.orderEmbOfFin hA_card) Finset.univ =
        Finset.image (B.orderEmbOfFin hB_card) Finset.univ :=
      congrArg (fun f : Fin (ℓ - 1) → ℕ ↦ Finset.image f Finset.univ) hab
    simpa only [Finset.image_orderEmbOfFin_univ] using hmap'
  · intro f hf
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hf
    let A := Finset.image f Finset.univ
    have hcard : A.card = ℓ - 1 := by
      rw [Finset.card_image_of_injective _ hf.2.injective, Finset.card_fin]
    have hA : A ∈ S := Finset.mem_powersetCard.mpr
      ⟨Finset.image_subset_iff.mpr fun r _ ↦ hf.1 r, hcard⟩
    refine ⟨A, hA, ?_⟩
    symm
    exact Finset.orderEmbOfFin_unique hcard
      (fun r ↦ Finset.mem_image_of_mem f (Finset.mem_univ r)) hf.2
  · intro A hA
    have hcard := (Finset.mem_powersetCard.mp hA).2
    have hbij : (Finset.univ.map (A.orderEmbOfFin hcard).toEmbedding : Finset ℕ) = A :=
      Finset.map_orderEmbOfFin_univ A hcard
    conv_lhs => rw [← hbij, Finset.prod_map]
    rfl

private lemma existsUnique_orderEmbOfFin {n : ℕ} (g : Fin n → ℕ) (hg : Function.Injective g)
    (x : Fin n) :
    ∃! y : Fin n,
      (Finset.image g Finset.univ).orderEmbOfFin
          (by rw [Finset.card_image_of_injective _ hg, Finset.card_fin]) y = g x := by
  let A := Finset.image g Finset.univ
  have hcard : A.card = n := by rw [Finset.card_image_of_injective _ hg, Finset.card_fin]
  let f0 := A.orderEmbOfFin hcard
  have hxA : g x ∈ A := Finset.mem_image_of_mem g (Finset.mem_univ x)
  have hmem : g x ∈ Set.range f0 := by rw [Finset.range_orderEmbOfFin A hcard]; exact hxA
  rcases hmem with ⟨y, hy⟩
  exact ⟨y, hy, fun y' hy' ↦ f0.injective (hy'.trans hy.symm)⟩

private noncomputable def permOfInjFin {n : ℕ} (g : Fin n → ℕ) (hg : Function.Injective g) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun x ↦ Classical.choose (existsUnique_orderEmbOfFin g hg x)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab ↦ ?_, rfl⟩
    have ha := (Classical.choose_spec (existsUnique_orderEmbOfFin g hg a)).1
    have hb := (Classical.choose_spec (existsUnique_orderEmbOfFin g hg b)).1
    change Classical.choose (existsUnique_orderEmbOfFin g hg a) =
      Classical.choose (existsUnique_orderEmbOfFin g hg b) at hab
    rw [hab] at ha
    exact hg (ha.symm.trans hb))

private lemma orderEmbOfFin_permOfInjFin {n : ℕ} (g : Fin n → ℕ) (hg : Function.Injective g)
    (x : Fin n) :
    (Finset.image g Finset.univ).orderEmbOfFin
        (by rw [Finset.card_image_of_injective _ hg, Finset.card_fin])
        (permOfInjFin g hg x) = g x := by
  dsimp only [permOfInjFin]
  rw [Equiv.ofBijective_apply]
  exact (Classical.choose_spec (existsUnique_orderEmbOfFin g hg x)).1

/-- Adjusted second equality of Eq. (35) over pairwise-distinct tuples:
$s(v, v - \ell) = \frac{\Gamma(v)^2}{(\ell - 1)!}
  \sum_{\substack{j_1, \dots, j_{\ell-1} = 1 \\ \mathrm{pairwise\ distinct}}}^{v - 1}
  \prod_{k=1}^{\ell-1} \frac{1}{j_k^2}$. -/
theorem quadEsymm_sub_eq_gamma_sum_injective {v ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓv : ℓ ≤ v) :
    (quadEsymm v (v - ℓ) : ℝ) =
      (Real.Gamma (v : ℝ) ^ 2 / ((ℓ - 1).factorial : ℝ)) *
        ∑ f ∈ (Fintype.piFinset fun _ : Fin (ℓ - 1) ↦ Finset.Icc 1 (v - 1)).filter
            Function.Injective,
          ∏ k : Fin (ℓ - 1), 1 / ((f k : ℝ) ^ 2) := by
  have hrat := quadEsymm_sub_eq_prod_mul_sum_strictMono hℓ1 hℓv
  rw [prod_Icc_sq_eq_factorial_sq] at hrat
  have hreal := congrArg ((↑) : ℚ → ℝ) hrat
  have hvpos : (v : ℝ) = ((v - 1 : ℕ) : ℝ) + 1 := by
    have hv1 : 1 ≤ v := hℓ1.trans hℓv
    rw [Nat.cast_sub hv1]; push_cast; ring
  have hreal' : (quadEsymm v (v - ℓ) : ℝ) =
      Real.Gamma (v : ℝ) ^ 2 *
        ∑ f ∈ (Fintype.piFinset fun _ : Fin (ℓ - 1) ↦ Finset.Icc 1 (v - 1)).filter StrictMono,
          ∏ k : Fin (ℓ - 1), 1 / ((f k : ℝ) ^ 2) := by
    rw [hvpos, Real.Gamma_nat_eq_factorial]
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_sum, Rat.cast_prod,
      Rat.cast_div, Rat.cast_one] using hreal
  rw [hreal', div_mul_eq_mul_div, mul_div_assoc]
  congr 1
  have hfact_ne : ((ℓ - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff hfact_ne, mul_comm]
  let T_mono := (Fintype.piFinset fun _ : Fin (ℓ - 1) ↦ Finset.Icc 1 (v - 1)).filter StrictMono
  let T_inj :=
    (Fintype.piFinset fun _ : Fin (ℓ - 1) ↦ Finset.Icc 1 (v - 1)).filter Function.Injective
  let w : (Fin (ℓ - 1) → ℕ) → ℝ := fun f ↦ ∏ k : Fin (ℓ - 1), 1 / ((f k : ℝ) ^ 2)
  have hcard_perm : (Finset.univ : Finset (Equiv.Perm (Fin (ℓ - 1)))).card = (ℓ - 1).factorial :=
    by simp [Fintype.card_perm]
  have hsum_perm :
      ((ℓ - 1).factorial : ℝ) * ∑ f ∈ T_mono, w f =
        ∑ p ∈ (T_mono ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (ℓ - 1))))),
          w (p.1 ∘ p.2) := by
    rw [← hcard_perm, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_product]
    simp_rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    symm
    calc
      ∑ σ : Equiv.Perm (Fin (ℓ - 1)), w (f ∘ σ)
          = ∑ _ : Equiv.Perm (Fin (ℓ - 1)), w f := by
              refine Finset.sum_congr rfl fun σ _ ↦ ?_
              simp only [w, Function.comp_apply]
              exact Equiv.prod_comp σ fun k ↦ 1 / ((f k : ℝ) ^ 2)
      _ = ((Finset.univ : Finset (Equiv.Perm (Fin (ℓ - 1)))).card : ℝ) * w f := by
            rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_perm]
  classical
  symm
  let Φ : (f : Fin (ℓ - 1) → ℕ) → f ∈ T_inj →
      (Fin (ℓ - 1) → ℕ) × Equiv.Perm (Fin (ℓ - 1)) := fun g hg ↦
    ( ⇑((Finset.image g Finset.univ).orderEmbOfFin
        (by rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hg).2, Finset.card_fin])),
      permOfInjFin g (Finset.mem_filter.mp hg).2 )
  refine Finset.sum_bij (s := T_inj)
      (t := T_mono ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (ℓ - 1)))))
      Φ ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_product, Finset.mem_univ, and_true, T_mono, Φ]
    have hg' := Finset.mem_filter.mp hg
    rw [Fintype.mem_piFinset] at hg'
    let A := Finset.image g Finset.univ
    have hcardA : A.card = ℓ - 1 := by
      rw [Finset.card_image_of_injective _ hg'.2, Finset.card_fin]
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun k ↦ ?_, (A.orderEmbOfFin hcardA).strictMono⟩
    have hmem := Finset.orderEmbOfFin_mem A hcardA k
    exact (Finset.mem_image.mp hmem).elim fun r ⟨_, hr⟩ ↦ hr ▸ hg'.1 r
  · intro g1 hg1 g2 hg2 hpair
    have hfst := congrArg Prod.fst hpair
    have hsnd := congrArg Prod.snd hpair
    ext x
    rw [← orderEmbOfFin_permOfInjFin g1 (Finset.mem_filter.mp hg1).2 x,
      ← orderEmbOfFin_permOfInjFin g2 (Finset.mem_filter.mp hg2).2 x]
    have h1 : ∀ y, (Φ g1 hg1).1 y = (Φ g2 hg2).1 y := fun y ↦ congrFun hfst y
    have h2 : (Φ g1 hg1).2 x = (Φ g2 hg2).2 x :=
      congrArg (fun (σ : Equiv.Perm (Fin (ℓ - 1))) ↦ σ x) hsnd
    change (Φ g1 hg1).1 ((Φ g1 hg1).2 x) = (Φ g2 hg2).1 ((Φ g2 hg2).2 x)
    rw [h2, h1]
  · rintro ⟨f, σ⟩ hp
    rw [Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset] at hp
    let g := f ∘ σ
    have hginj : Function.Injective g := hp.1.2.injective.comp σ.injective
    have hgmem : g ∈ T_inj := Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun k ↦ hp.1.1 (σ k), hginj⟩
    refine ⟨g, hgmem, ?_⟩
    have hA : Finset.image g Finset.univ = Finset.image f Finset.univ := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, g, Function.comp_apply]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨σ k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨σ.symm k, by simpa using hk⟩⟩
    have hf_eq : ⇑((Finset.image g Finset.univ).orderEmbOfFin
        (by rw [Finset.card_image_of_injective _ hginj, Finset.card_fin])) = f := by
      symm
      exact Finset.orderEmbOfFin_unique
        (by rw [Finset.card_image_of_injective _ hginj, Finset.card_fin])
        (fun r ↦ by rw [hA]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r))
        hp.1.2
    refine Prod.ext hf_eq ?_
    ext x
    have hval := orderEmbOfFin_permOfInjFin g hginj x
    change (Φ g hgmem).1 ((Φ g hgmem).2 x) = f (σ x) at hval
    dsimp only [Φ] at hval
    rw [hf_eq] at hval
    exact Fin.ext_iff.mp (hp.1.2.injective hval)
  · intro g hg
    dsimp only [w, Function.comp_apply, Φ]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [orderEmbOfFin_permOfInjFin g (Finset.mem_filter.mp hg).2 k]

/-- Counterexample witnessing the nested-product discrepancy in Eq. (35) at
`v = 4, ℓ = 3`: the literal nested double product equals `397 / 18 ≠ 14 = quadEsymm 4 1`. -/
theorem quadEsymm_sub_ne_nested_prod_eq14b :
    (∑ f ∈ (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (1 : ℕ) 3).filter StrictMono,
        ∏ i ∈ Finset.Icc (1 : ℕ) 3, ∏ k : Fin 2, ((i : ℚ) ^ 2 / (f k : ℚ) ^ 2)) ≠
      (quadEsymm 4 1 : ℚ) := by
  let g12 : Fin 2 → ℕ := ![1, 2]
  let g13 : Fin 2 → ℕ := ![1, 3]
  let g23 : Fin 2 → ℕ := ![2, 3]
  have hset : (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (1 : ℕ) 3).filter StrictMono =
      {g12, g13, g23} := by
    ext f
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hf, hm⟩
      have h0 := hf 0
      have h1 := hf 1
      have h01 : f 0 < f 1 := hm (by decide : (0 : Fin 2) < 1)
      rcases h0 with ⟨h0a, h0b⟩
      rcases h1 with ⟨h1a, h1b⟩
      interval_cases h0v : f 0 <;> interval_cases h1v : f 1 <;> try omega
      · left; ext i; fin_cases i <;> assumption
      · right; left; ext i; fin_cases i <;> assumption
      · right; right; ext i; fin_cases i <;> assumption
    · rintro (rfl | rfl | rfl)
      · refine ⟨fun i ↦ by fin_cases i <;> decide, ?_⟩
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [g12]
      · refine ⟨fun i ↦ by fin_cases i <;> decide, ?_⟩
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [g13]
      · refine ⟨fun i ↦ by fin_cases i <;> decide, ?_⟩
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [g23]
  have hval :
      (∑ f ∈ (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (1 : ℕ) 3).filter StrictMono,
          ∏ i ∈ Finset.Icc (1 : ℕ) 3, ∏ k : Fin 2, ((i : ℚ) ^ 2 / (f k : ℚ) ^ 2)) =
        397 / 18 := by
    rw [hset]
    rw [Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact absurd (congrFun h 1) (by decide)
      · exact absurd (congrFun h 0) (by decide))]
    rw [Finset.sum_insert (by
      simp only [Finset.mem_singleton]
      intro h; exact absurd (congrFun h 0) (by decide))]
    rw [Finset.sum_singleton]
    have hp12 : (∏ i ∈ Finset.Icc (1 : ℕ) 3, ∏ k : Fin 2, ((i : ℚ) ^ 2 / (g12 k : ℚ) ^ 2)) =
        81 / 4 := by
      norm_num [Fin.prod_univ_two, Finset.prod_Icc_succ_top, g12]
    have hp13 : (∏ i ∈ Finset.Icc (1 : ℕ) 3, ∏ k : Fin 2, ((i : ℚ) ^ 2 / (g13 k : ℚ) ^ 2)) =
        16 / 9 := by
      norm_num [Fin.prod_univ_two, Finset.prod_Icc_succ_top, g13]
    have hp23 : (∏ i ∈ Finset.Icc (1 : ℕ) 3, ∏ k : Fin 2, ((i : ℚ) ^ 2 / (g23 k : ℚ) ^ 2)) =
        1 / 36 := by
      norm_num [Fin.prod_univ_two, Finset.prod_Icc_succ_top, g23]
    rw [hp12, hp13, hp23]
    norm_num
  have hq : (quadEsymm 4 1 : ℚ) = 14 := by decide
  rw [hval, hq]
  norm_num

private lemma log_one_add_C_mul_X (c : ℚ) :
    (PowerSeries.log ℚ).subst (PowerSeries.C c * PowerSeries.X) =
      PowerSeries.mk fun r : ℕ ↦
        if r = 0 then 0 else (-1 : ℚ) ^ (r + 1) * c ^ r / (r : ℚ) := by
  ext r
  rw [PowerSeries.coeff_subst_eq_sum_range _ (by simp) r, PowerSeries.coeff_mk]
  simp only [mul_pow, ← map_pow PowerSeries.C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  cases r with
  | zero => simp
  | succ n =>
    rw [Finset.sum_eq_single (n + 1)]
    · simp [div_eq_mul_inv]; ring
    · intro k _ hne
      rw [ite_eq_right hne.symm, mul_zero, smul_zero]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self (n + 1))) hmem

private lemma subst_exp_add_of_constantCoeff_zero (f g : PowerSeries ℚ)
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    (PowerSeries.exp ℚ).subst (f + g) =
      (PowerSeries.exp ℚ).subst f * (PowerSeries.exp ℚ).subst g := by
  have hfg0 : PowerSeries.constantCoeff (f + g) = 0 := by simp [hf, hg]
  have hfg : PowerSeries.HasSubst (f + g) := PowerSeries.HasSubst.of_constantCoeff_zero' hfg0
  have hf' : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf
  have hg' : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  let expFG := (PowerSeries.exp ℚ).subst (f + g)
  let expF := (PowerSeries.exp ℚ).subst f
  let expG := (PowerSeries.exp ℚ).subst g
  have hderiv_lhs : PowerSeries.derivative expFG = expFG * PowerSeries.derivative (f + g) := by
    dsimp [expFG]
    rw [PowerSeries.derivative_subst hfg, PowerSeries.derivative_exp]
  have hconst_subst : ∀ h : PowerSeries ℚ, PowerSeries.constantCoeff h = 0 →
      PowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst h) = 1 := fun h hh ↦ by
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hh,
      PowerSeries.constantCoeff_exp, map_one]
  have hinv_F : IsUnit expF := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hconst_subst f hf]; exact isUnit_one
  have hinv_G : IsUnit expG := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hconst_subst g hg]; exact isUnit_one
  obtain ⟨u, hu⟩ := hinv_F
  obtain ⟨v, hv⟩ := hinv_G
  have hdu : PowerSeries.derivative (u⁻¹ : (PowerSeries ℚ)ˣ).1 =
      -(u⁻¹ : (PowerSeries ℚ)ˣ).1 * PowerSeries.derivative f := by
    have hmul : (u : PowerSeries ℚ) * (u⁻¹ : (PowerSeries ℚ)ˣ).1 = 1 := Units.mul_inv u
    have hd := congrArg PowerSeries.derivative hmul
    rw [Derivation.leibniz, PowerSeries.derivative_one, hu] at hd
    have hdF : PowerSeries.derivative expF = expF * PowerSeries.derivative f := by
      dsimp [expF]; rw [PowerSeries.derivative_subst hf', PowerSeries.derivative_exp]
    rw [hdF, ← hu] at hd
    simp only [smul_eq_mul] at hd
    have h1 : (u : PowerSeries ℚ) * (PowerSeries.derivative (u⁻¹ : (PowerSeries ℚ)ˣ).1 +
        (u⁻¹ : (PowerSeries ℚ)ˣ).1 * PowerSeries.derivative f) = 0 := by
      linear_combination hd
    have h2 := congrArg (fun x ↦ (u⁻¹ : (PowerSeries ℚ)ˣ).1 * x) h1
    simp only [mul_zero] at h2
    rw [← mul_assoc] at h2
    have hinvmul : (u⁻¹ : (PowerSeries ℚ)ˣ).1 * (u : PowerSeries ℚ) = 1 := Units.inv_mul u
    rw [hinvmul, one_mul] at h2
    linear_combination h2
  have hdv : PowerSeries.derivative (v⁻¹ : (PowerSeries ℚ)ˣ).1 =
      -(v⁻¹ : (PowerSeries ℚ)ˣ).1 * PowerSeries.derivative g := by
    have hmul : (v : PowerSeries ℚ) * (v⁻¹ : (PowerSeries ℚ)ˣ).1 = 1 := Units.mul_inv v
    have hd := congrArg PowerSeries.derivative hmul
    rw [Derivation.leibniz, PowerSeries.derivative_one, hv] at hd
    have hdG : PowerSeries.derivative expG = expG * PowerSeries.derivative g := by
      dsimp [expG]; rw [PowerSeries.derivative_subst hg', PowerSeries.derivative_exp]
    rw [hdG, ← hv] at hd
    simp only [smul_eq_mul] at hd
    have h1 : (v : PowerSeries ℚ) * (PowerSeries.derivative (v⁻¹ : (PowerSeries ℚ)ˣ).1 +
        (v⁻¹ : (PowerSeries ℚ)ˣ).1 * PowerSeries.derivative g) = 0 := by
      linear_combination hd
    have h2 := congrArg (fun x ↦ (v⁻¹ : (PowerSeries ℚ)ˣ).1 * x) h1
    simp only [mul_zero] at h2
    rw [← mul_assoc] at h2
    have hinvmul : (v⁻¹ : (PowerSeries ℚ)ˣ).1 * (v : PowerSeries ℚ) = 1 := Units.inv_mul v
    rw [hinvmul, one_mul] at h2
    linear_combination h2
  have hquot : PowerSeries.derivative
      (expFG * ((u⁻¹ : (PowerSeries ℚ)ˣ).1 * (v⁻¹ : (PowerSeries ℚ)ˣ).1)) = 0 := by
    rw [Derivation.leibniz, Derivation.leibniz, hderiv_lhs, hdu, hdv, map_add]
    simp only [smul_eq_mul]
    ring
  have hconst_q : PowerSeries.constantCoeff
      (expFG * ((u⁻¹ : (PowerSeries ℚ)ˣ).1 * (v⁻¹ : (PowerSeries ℚ)ˣ).1)) = 1 := by
    rw [map_mul, map_mul]
    have hcefg : PowerSeries.constantCoeff expFG = 1 := hconst_subst (f + g) hfg0
    have hcu : PowerSeries.constantCoeff (u⁻¹ : (PowerSeries ℚ)ˣ).1 = 1 := by
      have h1 := congrArg PowerSeries.constantCoeff (Units.mul_inv u)
      rw [map_mul, map_one, hu, hconst_subst f hf, one_mul] at h1; exact h1
    have hcv : PowerSeries.constantCoeff (v⁻¹ : (PowerSeries ℚ)ˣ).1 = 1 := by
      have h1 := congrArg PowerSeries.constantCoeff (Units.mul_inv v)
      rw [map_mul, map_one, hv, hconst_subst g hg, one_mul] at h1; exact h1
    rw [hcefg, hcu, hcv, mul_one, mul_one]
  have hq_one : expFG * ((u⁻¹ : (PowerSeries ℚ)ˣ).1 * (v⁻¹ : (PowerSeries ℚ)ˣ).1) = 1 := by
    refine PowerSeries.derivative.ext ?_ ?_
    · rw [hquot, PowerSeries.derivative_one]
    · rw [hconst_q, map_one]
  calc
    expFG = expFG * ((u⁻¹ : (PowerSeries ℚ)ˣ).1 * (u : PowerSeries ℚ)) *
        ((v⁻¹ : (PowerSeries ℚ)ˣ).1 * (v : PowerSeries ℚ)) := by
      rw [Units.inv_mul, Units.inv_mul, mul_one, mul_one]
    _ = expFG * ((u⁻¹ : (PowerSeries ℚ)ˣ).1 * (v⁻¹ : (PowerSeries ℚ)ˣ).1) * expF * expG := by
      rw [hu, hv]; ring
    _ = expF * expG := by rw [hq_one, one_mul]

private lemma subst_exp_sum_log_one_add_C_mul_X {ι : Type*} (s : Finset ι) (c : ι → ℚ) :
    (PowerSeries.exp ℚ).subst
        (∑ j ∈ s, (PowerSeries.log ℚ).subst (PowerSeries.C (c j) * PowerSeries.X)) =
      ∏ j ∈ s, (1 + PowerSeries.C (c j) * PowerSeries.X) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    ext n
    rw [PowerSeries.coeff_subst_eq_sum_range _ (by simp) n, PowerSeries.coeff_one]
    cases n with
    | zero => simp
    | succ n =>
      rw [ite_eq_right (Nat.succ_ne_zero n)]
      exact Finset.sum_eq_zero fun k _ ↦ by
        cases k with
        | zero => simp [PowerSeries.coeff_one]
        | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hca : PowerSeries.constantCoeff
        ((PowerSeries.log ℚ).subst (PowerSeries.C (c a) * PowerSeries.X)) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, log_one_add_C_mul_X,
        PowerSeries.coeff_mk]
      simp
    have hcs : PowerSeries.constantCoeff
        (∑ j ∈ s, (PowerSeries.log ℚ).subst (PowerSeries.C (c j) * PowerSeries.X)) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, log_one_add_C_mul_X,
          PowerSeries.coeff_mk]
        simp
    have ha_exp :
        (PowerSeries.exp ℚ).subst
            ((PowerSeries.log ℚ).subst (PowerSeries.C (c a) * PowerSeries.X)) =
          1 + PowerSeries.C (c a) * PowerSeries.X := by
      have hsub : PowerSeries.HasSubst (PowerSeries.C (c a) * PowerSeries.X) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
      have hcomp := PowerSeries.subst_comp_subst_apply (R := ℚ) (S := ℚ) (T := ℚ)
        PowerSeries.HasSubst.log hsub (PowerSeries.exp ℚ)
      rw [← hcomp, PowerSeries.subst_exp_log ℚ, PowerSeries.subst_add hsub, PowerSeries.subst_one,
        PowerSeries.subst_X hsub]
    rw [subst_exp_add_of_constantCoeff_zero _ _ hca hcs, ha_exp, ih]

private lemma coeff_prod_one_add_C_mul_X {ι : Type*} (s : Finset ι) (c : ι → ℚ) (k : ℕ) :
    PowerSeries.coeff k (∏ j ∈ s, (1 + PowerSeries.C (c j) * PowerSeries.X)) =
      ∑ A ∈ s.powersetCard k, ∏ j ∈ A, c j := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty]
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]
      simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, add_mul, one_mul, mul_assoc, ← mul_assoc (PowerSeries.C (c a)),
      mul_comm (PowerSeries.C (c a) * PowerSeries.X), map_add, ih k]
    cases k with
    | zero =>
      simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty]
      have hmul : (∏ x ∈ s, (1 + PowerSeries.C (c x) * PowerSeries.X)) *
          (PowerSeries.C (c a) * PowerSeries.X) =
          PowerSeries.X * (PowerSeries.C (c a) *
            ∏ x ∈ s, (1 + PowerSeries.C (c x) * PowerSeries.X)) := by ring
      rw [hmul, PowerSeries.coeff_zero_X_mul, add_zero]
    | succ k =>
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union (by
        rw [Finset.disjoint_left]
        intro A hA1 hA2
        rw [Finset.mem_image] at hA2
        rcases hA2 with ⟨B, _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp hA1).1 (Finset.mem_insert_self a B))),
        Finset.sum_image (fun A hA B hB hab ↦ by
          have haA : a ∉ A := fun hmem ↦ ha ((Finset.mem_powersetCard.mp hA).1 hmem)
          have haB : a ∉ B := fun hmem ↦ ha ((Finset.mem_powersetCard.mp hB).1 hmem)
          ext x
          have hx := Finset.ext_iff.mp hab x
          simp only [Finset.mem_insert] at hx
          exact ⟨fun hxA ↦ (hx.mp (Or.inr hxA)).elim (fun h ↦ absurd (h ▸ hxA) haA) id,
            fun hxB ↦ (hx.mpr (Or.inr hxB)).elim (fun h ↦ absurd (h ▸ hxB) haB) id⟩)]
      congr 1
      have hmul : (∏ j ∈ s, (1 + PowerSeries.C (c j) * PowerSeries.X)) *
          (PowerSeries.C (c a) * PowerSeries.X) =
          PowerSeries.C (c a) * (PowerSeries.X *
            ∏ j ∈ s, (1 + PowerSeries.C (c j) * PowerSeries.X)) := by
        ring
      rw [hmul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, ih k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have haA : a ∉ A := fun hmem ↦ ha ((Finset.mem_powersetCard.mp hA).1 hmem)
      rw [Finset.prod_insert haA]

private lemma coeff_subst_exp_eq_sum_partitionMult (g : PowerSeries ℚ)
    (hg : PowerSeries.constantCoeff g = 0) (k : ℕ) :
    PowerSeries.coeff k ((PowerSeries.exp ℚ).subst g) =
      ∑ m ∈ partitionMultFinset k,
        ∏ r : Fin k, (PowerSeries.coeff (r.1 + 1) g) ^ m r / ((m r).factorial : ℚ) := by
  rw [PowerSeries.coeff_subst_eq_sum_range _ hg k]
  have hpow_coeff : ∀ N : ℕ, PowerSeries.coeff k (g ^ N) =
      ∑ m ∈ (Finset.piAntidiag Finset.univ N).filter (fun m : Fin k → ℕ ↦
          ∑ i : Fin k, (i.1 + 1) * m i = k),
        (Nat.multinomial Finset.univ m : ℚ) *
          ∏ i : Fin k, (PowerSeries.coeff (i.1 + 1) g) ^ m i := by
    intro N
    rw [PowerSeries.coeff_pow_of_constantCoeff_eq_zero hg k N,
      ← Polynomial.coeff_pow_sum_Icc_of_le (fun i ↦ PowerSeries.coeff i g) le_rfl N]
    have hsum_icc : ∑ j ∈ Finset.Icc 1 k,
        Polynomial.C (PowerSeries.coeff j g) * Polynomial.X ^ j =
        ∑ i : Fin k, Polynomial.C (PowerSeries.coeff (i.1 + 1) g) * Polynomial.X ^ (i.1 + 1) := by
      rw [← Finset.sum_coe_sort (Finset.Icc 1 k)]
      let e : Fin k ≃ Finset.Icc 1 k :=
        { toFun := fun i ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos i.1, i.2⟩⟩
          invFun := fun x ↦ ⟨x.1 - 1, by have hx := Finset.mem_Icc.mp x.2; omega⟩
          left_inv := fun i ↦ by ext; simp
          right_inv := fun x ↦ by ext; have hx := Finset.mem_Icc.mp x.2; dsimp; omega }
      exact (Fintype.sum_equiv e _ _ fun i ↦ rfl).symm
    rw [hsum_icc, Finset.sum_pow_eq_sum_piAntidiag, Polynomial.finsetSum_coeff, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hprod :
        ∏ i : Fin k, (Polynomial.C (PowerSeries.coeff (i.1 + 1) g) *
            Polynomial.X ^ (i.1 + 1)) ^ m i =
          Polynomial.C (∏ i : Fin k, (PowerSeries.coeff (i.1 + 1) g) ^ m i) *
            Polynomial.X ^ (∑ i : Fin k, (i.1 + 1) * m i) := by
      simp_rw [mul_pow, ← map_pow Polynomial.C, ← pow_mul, Finset.prod_mul_distrib,
        ← map_prod Polynomial.C, Finset.prod_pow_eq_pow_sum]
    rw [hprod, ← Polynomial.C_eq_natCast, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    by_cases hsum : ∑ i : Fin k, (i.1 + 1) * m i = k
    · simp [hsum]
    · simp [hsum, Ne.symm hsum]
  have hmaps : ∀ m ∈ partitionMultFinset k, partitionLength m ∈ Finset.range (k + 1) := fun m hm ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (partitionLength_le_of_mem hm))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  rw [PowerSeries.coeff_exp, smul_eq_mul, hpow_coeff N, Finset.mul_sum]
  have hset :
      (Finset.piAntidiag Finset.univ N).filter
          (fun m : Fin k → ℕ ↦ ∑ i : Fin k, (i.1 + 1) * m i = k) =
        (partitionMultFinset k).filter (fun m ↦ partitionLength m = N) := by
    ext m
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_piAntidiag,
      mem_partitionMultFinset_iff_sum, partitionLength_def]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨⟨h1, fun _ _ ↦ Finset.mem_univ _⟩, h2⟩⟩
  rw [hset]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hlen : partitionLength m = N := (Finset.mem_filter.mp hm).2
  have hspec : (∏ i : Fin k, ((m i).factorial : ℚ)) * (Nat.multinomial Finset.univ m : ℚ) =
      ((partitionLength m).factorial : ℚ) := mod_cast Nat.multinomial_spec Finset.univ m
  have hmult : (Nat.multinomial Finset.univ m : ℚ) / (N.factorial : ℚ) =
      ∏ i : Fin k, 1 / ((m i).factorial : ℚ) := by
    have hprod_ne : (∏ i : Fin k, ((m i).factorial : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m i))
    have hlen_ne : ((partitionLength m).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (partitionLength m))
    rw [← hlen, div_eq_iff hlen_ne, ← hspec]
    calc
      (Nat.multinomial Finset.univ m : ℚ) =
          (∏ i : Fin k, (1 / ((m i).factorial : ℚ))) * (∏ i : Fin k, ((m i).factorial : ℚ)) *
            (Nat.multinomial Finset.univ m : ℚ) := by
              rw [← Finset.prod_mul_distrib]
              have h1 : (∏ i : Fin k, 1 / ((m i).factorial : ℚ) * ((m i).factorial : ℚ)) = 1 :=
                Finset.prod_eq_one fun i _ ↦ one_div_mul_cancel
                  (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m i)))
              rw [h1, one_mul]
      _ = _ := by ring
  rw [Algebra.algebraMap_self_apply]
  calc
    (1 / (N.factorial : ℚ)) * ((Nat.multinomial Finset.univ m : ℚ) *
        ∏ i : Fin k, PowerSeries.coeff (i.1 + 1) g ^ m i)
        = ((Nat.multinomial Finset.univ m : ℚ) / (N.factorial : ℚ)) *
            ∏ i : Fin k, PowerSeries.coeff (i.1 + 1) g ^ m i := by ring
    _ = (∏ i : Fin k, 1 / ((m i).factorial : ℚ)) *
          ∏ i : Fin k, PowerSeries.coeff (i.1 + 1) g ^ m i := by rw [hmult]
    _ = ∏ r : Fin k, PowerSeries.coeff (r.1 + 1) g ^ m r / ((m r).factorial : ℚ) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r _ ↦ by ring

/-- Repaired partition-multiplicity expansion for $s(v, v - \ell)$ ($1 \le \ell \le v$):
$$s(v, v - \ell) = (v - 1)!^2 \sum_{m \vdash \ell - 1} (-1)^{\ell - 1 - N_m}
  \prod_{r=1}^{\ell - 1} \frac{1}{r^{m_r} m_r!}
  \Bigl(\sum_{j=1}^{v - 1} j^{-2r}\Bigr)^{m_r}.$$ -/
theorem quadEsymm_sub_eq_sum_partitionMult {v ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓv : ℓ ≤ v) :
    (quadEsymm v (v - ℓ) : ℚ) =
      (((v - 1).factorial : ℚ) ^ 2) *
        ∑ m ∈ partitionMultFinset (ℓ - 1),
          (-1 : ℚ) ^ (ℓ - 1 - partitionLength m) *
            ∏ r : Fin (ℓ - 1),
              (invEvenPowSum v (r.1 + 1)) ^ m r /
                (((r.1 + 1 : ℚ) ^ m r) * ((m r).factorial : ℚ)) := by
  let s := Finset.Icc 1 (v - 1)
  let c : ℕ → ℚ := fun j ↦ 1 / (j : ℚ) ^ 2
  let L : PowerSeries ℚ := ∑ j ∈ s, (PowerSeries.log ℚ).subst (PowerSeries.C (c j) * PowerSeries.X)
  have hL0 : PowerSeries.constantCoeff L = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, log_one_add_C_mul_X,
        PowerSeries.coeff_mk]
      simp
  have hcoeffL : ∀ r : ℕ, 1 ≤ r →
      PowerSeries.coeff r L = (-1 : ℚ) ^ (r + 1) * invEvenPowSum v r / (r : ℚ) := fun r hr ↦ by
    simp only [L, map_sum, log_one_add_C_mul_X, PowerSeries.coeff_mk,
      ite_eq_right (by omega : r ≠ 0), invEvenPowSum_def]
    simp_rw [c, one_div, ← inv_pow, ← pow_mul, mul_comm 2 r, div_eq_mul_inv, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hsub_esymm :
      PowerSeries.coeff (ℓ - 1) ((PowerSeries.exp ℚ).subst L) =
        ∑ A ∈ s.powersetCard (ℓ - 1), ∏ j ∈ A, c j := by
    rw [subst_exp_sum_log_one_add_C_mul_X, coeff_prod_one_add_C_mul_X]
  have hesymm_lhs :
      (quadEsymm v (v - ℓ) : ℚ) =
        (((v - 1).factorial : ℚ) ^ 2) * ∑ A ∈ s.powersetCard (ℓ - 1), ∏ j ∈ A, c j := by
    have hes := eval_esymm_fin_eq_sum_Icc (R := ℚ) v (ℓ - 1) c
    have hfun : (fun j : Fin (v - 1) ↦ c (j.1 + 1)) =
        (fun j : Fin (v - 1) ↦ 1 / ((j.1 + 1 : ℚ) ^ 2)) := by
      ext j; simp only [c]; push_cast; rfl
    rw [quadEsymm_sub_eq_mvPolynomial_esymm hℓ1 hℓv, ← hfun, hes]
  rw [hesymm_lhs, ← hsub_esymm, coeff_subst_exp_eq_sum_partitionMult L hL0 (ℓ - 1)]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hk_sum : ∑ r : Fin (ℓ - 1), (r.1 + 1) * m r = ℓ - 1 := mem_partitionMultFinset_iff_sum.mp hm
  have hsign :
      (∏ r : Fin (ℓ - 1), ((-1 : ℚ) ^ (r.1 + 1 + 1)) ^ m r) =
        (-1 : ℚ) ^ (ℓ - 1 - partitionLength m) := by
    simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum]
    have hexp : ∑ r : Fin (ℓ - 1), (r.1 + 1 + 1) * m r =
        (ℓ - 1 - partitionLength m) + 2 * partitionLength m := by
      have hlen : partitionLength m ≤ ℓ - 1 := partitionLength_le_of_mem hm
      have hsum2 : ∑ r : Fin (ℓ - 1), (r.1 + 1 + 1) * m r = ℓ - 1 + partitionLength m := by
        calc
          ∑ r : Fin (ℓ - 1), (r.1 + 1 + 1) * m r
              = ∑ r : Fin (ℓ - 1), ((r.1 + 1) * m r + m r) :=
                  Finset.sum_congr rfl fun r _ ↦ by ring
          _ = (∑ r : Fin (ℓ - 1), (r.1 + 1) * m r) + ∑ r : Fin (ℓ - 1), m r :=
                Finset.sum_add_distrib
          _ = ℓ - 1 + partitionLength m := by rw [hk_sum, partitionLength_def]
      omega
    rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  calc
    ∏ r : Fin (ℓ - 1), PowerSeries.coeff (r.1 + 1) L ^ m r / ((m r).factorial : ℚ)
        = ∏ r : Fin (ℓ - 1),
            ((-1 : ℚ) ^ (r.1 + 1 + 1) * invEvenPowSum v (r.1 + 1) / ((r.1 + 1 : ℚ))) ^ m r /
              ((m r).factorial : ℚ) := by
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          have hcast : ((r.1 + 1 : ℕ) : ℚ) = (r.1 : ℚ) + 1 := by push_cast; rfl
          rw [hcoeffL (r.1 + 1) (Nat.succ_pos r.1), hcast]
    _ = (∏ r : Fin (ℓ - 1), ((-1 : ℚ) ^ (r.1 + 1 + 1)) ^ m r) *
          ∏ r : Fin (ℓ - 1),
            (invEvenPowSum v (r.1 + 1)) ^ m r /
              (((r.1 + 1 : ℚ) ^ m r) * ((m r).factorial : ℚ)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [div_pow, mul_pow, div_div, mul_div_assoc']
    _ = (-1 : ℚ) ^ (ℓ - 1 - partitionLength m) *
          ∏ r : Fin (ℓ - 1),
            (invEvenPowSum v (r.1 + 1)) ^ m r /
              (((r.1 + 1 : ℚ) ^ m r) * ((m r).factorial : ℚ)) := by rw [hsign]

/-- Counterexample witnessing the prose sign/factorial discrepancy on lines 600–603 of `main.tex`
inside Eq. (35)'s outer factor $\Gamma(v)^2 / (\ell - 1)!$ at $v = 4, \ell = 3$ (the
literal combined formula evaluates to $-3409 / 144 \ne 14 = s(4, 1)$). -/
theorem quadEsymm_sub_ne_paper_prose_partition :
    ((((4 - 1).factorial : ℚ) ^ 2) / ((3 - 1).factorial : ℚ)) *
        ∑ m ∈ partitionMultFinset (3 - 1),
          (-1 : ℚ) ^ (partitionLength m + 1) * ((partitionLength m).factorial : ℚ) *
            ∏ r : Fin (3 - 1),
              (invEvenPowSum 4 (r.1 + 1)) ^ m r /
                (((r.1 + 1 : ℚ) ^ m r) * ((m r).factorial : ℚ)) ≠
      (quadEsymm 4 (4 - 3) : ℚ) := by
  have hp : partitionMultFinset 2 = {![2, 0], ![0, 1]} := by
    ext m
    simp only [mem_partitionMultFinset_iff_sum, Fin.sum_univ_two, Fin.isValue, Finset.mem_insert,
      Finset.mem_singleton]
    have hm_iff : ∀ a b : ℕ, m = ![a, b] ↔ m 0 = a ∧ m 1 = b := fun a b ↦
      ⟨by rintro rfl; simp, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩
    rw [hm_iff 2 0, hm_iff 0 1]
    change (0 + 1) * m 0 + (1 + 1) * m 1 = 2 ↔ _
    omega
  change ((3 : ℕ).factorial : ℚ) ^ 2 / ((3 - 1).factorial : ℚ) * _ ≠ (quadEsymm 4 1 : ℚ)
  rw [show (3 - 1 : ℕ) = 2 by decide, hp, Finset.sum_insert (by
    simp only [Finset.mem_singleton]; intro h; exact absurd (congrFun h 0) (by decide)),
    Finset.sum_singleton]
  have hP1 : invEvenPowSum 4 1 = 49 / 36 := by
    norm_num [invEvenPowSum_def, Finset.sum_Icc_succ_top]
  have hP2 : invEvenPowSum 4 2 = 1393 / 1296 := by
    norm_num [invEvenPowSum_def, Finset.sum_Icc_succ_top]
  have hq : (quadEsymm 4 1 : ℚ) = 14 := by decide
  rw [hq]
  simp only [partitionLength_def, Fin.sum_univ_two, Fin.prod_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change (Nat.factorial 3 : ℚ) ^ 2 / (Nat.factorial 2 : ℚ) *
      ((-1 : ℚ) ^ (2 + 0 + 1) * ((2 + 0).factorial : ℚ) *
          (invEvenPowSum 4 1 ^ 2 / ((0 + 1 : ℚ) ^ 2 * ((2).factorial : ℚ)) *
            (invEvenPowSum 4 2 ^ 0 / ((1 + 1 : ℚ) ^ 0 * ((0).factorial : ℚ)))) +
        (-1 : ℚ) ^ (0 + 1 + 1) * ((0 + 1).factorial : ℚ) *
          (invEvenPowSum 4 1 ^ 0 / ((0 + 1 : ℚ) ^ 0 * ((0).factorial : ℚ)) *
            (invEvenPowSum 4 2 ^ 1 / ((1 + 1 : ℚ) ^ 1 * ((1).factorial : ℚ))))) ≠ 14
  rw [hP1, hP2]
  norm_num [Nat.factorial]

/-- Counterexample at $v = 5, \ell = 4$ where the parity $(-1)^{N + 1} = (-1)^{3 - N}$ agrees with
the true sign, isolating the prose numerator discrepancy $N!$ versus $(\ell - 1)!$ inside
Eq. (35)'s outer factor $\Gamma(5)^2 / 3!$. -/
theorem quadEsymm_sub_four_ne_paper_prose_partition :
    ((((5 - 1).factorial : ℚ) ^ 2) / ((4 - 1).factorial : ℚ)) *
        ∑ m ∈ partitionMultFinset (4 - 1),
          (-1 : ℚ) ^ (partitionLength m + 1) * ((partitionLength m).factorial : ℚ) *
            ∏ r : Fin (4 - 1),
              (invEvenPowSum 5 (r.1 + 1)) ^ m r /
                (((r.1 + 1 : ℚ) ^ m r) * ((m r).factorial : ℚ)) ≠
      (quadEsymm 5 (5 - 4) : ℚ) := by
  have hp : partitionMultFinset 3 = {![3, 0, 0], ![1, 1, 0], ![0, 0, 1]} := by
    ext m
    simp only [mem_partitionMultFinset_iff_sum, Fin.sum_univ_three, Fin.isValue, Finset.mem_insert,
      Finset.mem_singleton]
    have hm_iff : ∀ a b c : ℕ, m = ![a, b, c] ↔ m 0 = a ∧ m 1 = b ∧ m 2 = c := fun a b c ↦
      ⟨by rintro rfl; simp, fun ⟨h0, h1, h2⟩ ↦ by ext i; fin_cases i <;> assumption⟩
    rw [hm_iff 3 0 0, hm_iff 1 1 0, hm_iff 0 0 1]
    change (0 + 1) * m 0 + (1 + 1) * m 1 + (2 + 1) * m 2 = 3 ↔ _
    omega
  change ((4 : ℕ).factorial : ℚ) ^ 2 / ((4 - 1).factorial : ℚ) * _ ≠ (quadEsymm 5 1 : ℚ)
  rw [show (4 - 1 : ℕ) = 3 by decide, hp, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hP1 : invEvenPowSum 5 1 = 205 / 144 := by
    norm_num [invEvenPowSum_def, Finset.sum_Icc_succ_top]
  have hP2 : invEvenPowSum 5 2 = 22369 / 20736 := by
    norm_num [invEvenPowSum_def, Finset.sum_Icc_succ_top]
  have hP3 : invEvenPowSum 5 3 = 3037465 / 2985984 := by
    norm_num [invEvenPowSum_def, Finset.sum_Icc_succ_top]
  have hq : (quadEsymm 5 1 : ℚ) = 30 := by decide
  rw [hq]
  simp only [partitionLength_def, Fin.sum_univ_three, Fin.prod_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  change (Nat.factorial 4 : ℚ) ^ 2 / (Nat.factorial 3 : ℚ) *
      ((-1 : ℚ) ^ (3 + 0 + 0 + 1) * ((3 + 0 + 0).factorial : ℚ) *
          (invEvenPowSum 5 1 ^ 3 / ((0 + 1 : ℚ) ^ 3 * ((3).factorial : ℚ)) *
            (invEvenPowSum 5 2 ^ 0 / ((1 + 1 : ℚ) ^ 0 * ((0).factorial : ℚ))) *
            (invEvenPowSum 5 3 ^ 0 / ((2 + 1 : ℚ) ^ 0 * ((0).factorial : ℚ)))) +
        ((-1 : ℚ) ^ (1 + 1 + 0 + 1) * ((1 + 1 + 0).factorial : ℚ) *
            (invEvenPowSum 5 1 ^ 1 / ((0 + 1 : ℚ) ^ 1 * ((1).factorial : ℚ)) *
              (invEvenPowSum 5 2 ^ 1 / ((1 + 1 : ℚ) ^ 1 * ((1).factorial : ℚ))) *
              (invEvenPowSum 5 3 ^ 0 / ((2 + 1 : ℚ) ^ 0 * ((0).factorial : ℚ)))) +
          (-1 : ℚ) ^ (0 + 0 + 1 + 1) * ((0 + 0 + 1).factorial : ℚ) *
            (invEvenPowSum 5 1 ^ 0 / ((0 + 1 : ℚ) ^ 0 * ((0).factorial : ℚ)) *
              (invEvenPowSum 5 2 ^ 0 / ((1 + 1 : ℚ) ^ 0 * ((0).factorial : ℚ))) *
              (invEvenPowSum 5 3 ^ 1 / ((2 + 1 : ℚ) ^ 1 * ((1).factorial : ℚ)))))) ≠ 30
  rw [hP1, hP2, hP3]
  norm_num [Nat.factorial]

/-- Closed-form expression for $s(v, v - 1) = \Gamma(v)^2$ for $1 \le v$. -/
theorem quadEsymm_sub_one {v : ℕ} (hv : 1 ≤ v) :
    (quadEsymm v (v - 1) : ℝ) = Real.Gamma (v : ℝ) ^ 2 := by
  have h := quadEsymm_sub_eq_gamma_sum_injective le_rfl hv
  have hset : (Fintype.piFinset fun _ : Fin (1 - 1) ↦ Finset.Icc 1 (v - 1)).filter
      Function.Injective = {Fin.elim0} := by
    ext f
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
    refine ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun hf ↦ ?_⟩
    subst hf; exact ⟨fun i ↦ Fin.elim0 i, fun a _ _ ↦ Fin.elim0 a⟩
  rw [hset, Finset.sum_singleton] at h
  simpa using h

/-- Closed-form expression for $s(v, v - 2)$ in terms of $\zeta(2) - \zeta(2, v)$ for $2 \le v$. -/
theorem quadEsymm_sub_two {v : ℕ} (hv : 2 ≤ v) :
    (quadEsymm v (v - 2) : ℂ) =
      (Complex.Gamma (v : ℂ) ^ 2) * (riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ)) := by
  have hv1 : 1 ≤ v := by omega
  have hrat := quadEsymm_sub_eq_sum_partitionMult (v := v) (ℓ := 2) (by decide) hv
  have hp : partitionMultFinset 1 = {![1]} := by
    ext m
    simp only [mem_partitionMultFinset_iff_sum, Fin.sum_univ_one, Fin.isValue, Finset.mem_singleton]
    have hm_iff : m = ![1] ↔ m 0 = 1 :=
      ⟨by rintro rfl; simp, fun h0 ↦ by ext i; fin_cases i; exact h0⟩
    rw [hm_iff]
    change (0 + 1) * m 0 = 1 ↔ _
    omega
  rw [show 2 - 1 = 1 by decide, hp, Finset.sum_singleton] at hrat
  simp only [partitionLength_def, Fin.sum_univ_one, Fin.prod_univ_one, Fin.isValue,
    Matrix.cons_val_zero, Nat.sub_self, pow_zero, one_mul, pow_one, Nat.factorial_one,
    Nat.cast_one, mul_one] at hrat
  have hC := congrArg ((↑) : ℚ → ℂ) hrat
  push_cast at hC
  have hz1 : ((invEvenPowSum v (↑(0 : Fin 1) + 1) : ℚ) : ℂ) =
      riemannZeta 2 - hurwitzZetaShift 2 (v : ℝ) := by
    have hz := invEvenPowSum_eq_zeta_sub hv1 1
    norm_num at hz
    simpa using hz
  rw [hC, hz1]
  have hvC : (v : ℂ) = ((v - 1 : ℕ) : ℂ) + 1 := by
    rw [Nat.cast_sub hv1]; push_cast; ring
  rw [hvC, Complex.Gamma_nat_eq_factorial]
  norm_num

end Papers.arxiv_1702_04090

end
