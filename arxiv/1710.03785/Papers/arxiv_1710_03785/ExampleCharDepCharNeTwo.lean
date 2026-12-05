module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriko Pitones, Enrique Reyes, Jonathan
   Toledo, "Monomial ideals of weighted oriented graphs", arXiv:1710.03785v1,
   https://arxiv.org/abs/1710.03785v1, DOI: https://doi.org/10.37236/8479. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_03785.ExampleCharDepBasic

import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Papers.arxiv_1710_03785.ExampleCharDepLSOP
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Example 5.8: Characteristic ≠ 2 — Möbius Cycle and Cohen–Macaulayness

This module proves the characteristic-`≠ 2` direction of Example 5.8 in Pitones, Reyes, and
Toledo, *Monomial ideals of weighted oriented graphs* (`arXiv:1710.03785v1`, Section 5): over any
field `K` with `(2 : K) ≠ 0`, the edge ring `K[x₁..x₁₁] / I(G)` of `charDepSimpleGraph` is
Cohen–Macaulay.

Modulo the universal unimodular LSOP `L = (θ₀, θ₁, θ₂)` from `ExampleCharDepLSOP`, a 9-step
sign-flip cycle gives `2 · x₄ x₅ x₆ = 0`, collapsing all degree-3 monomials to `0` and spanning
degree 2 by 11 generators (`mobius_deg3_zero`, `mobius_deg2_span`). Comparing graded
`K`-dimensions (`10 d² + 1` in every degree `d`) shows that `K[x₁..x₁₁] / I(G)` is free of
rank 20 over `K[y₀, y₁, y₂]`, hence flat and Cohen–Macaulay by `isCohenMacaulay_edgeRing_iff_flat`.

## Main declarations

- `Papers.arxiv_1710_03785.isCohenMacaulay_charDepSimpleGraph_of_two_ne_zero`

## Source correspondence

- `main.tex` (Section 5, Example 5.8, lines 809–890).
-/

public section

namespace Papers.arxiv_1710_03785

open Finset MvPolynomial TauCeti.GradedAlgebra

section CharNeTwo

private def deg2Pairs : Fin 11 → Fin 8 × Fin 8 :=
  ![(0, 2), (0, 6), (1, 3), (2, 3), (3, 4), (3, 5), (4, 5), (4, 6), (4, 7), (5, 6), (6, 7)]

private def shiftIdx (i : Fin 8) : Fin 11 := ⟨i.1 + 3, by omega⟩

private def ne3List : List (Fin 8 × Fin 8 × Fin 8) :=
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 5), (0, 0, 6), (0, 1, 1), (0, 1, 2), (0, 2, 2),
   (0, 2, 6), (0, 5, 5), (0, 5, 6), (0, 6, 6), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 1, 4),
   (1, 2, 2), (1, 2, 3), (1, 3, 3), (1, 3, 4), (1, 4, 4), (2, 2, 2), (2, 2, 3), (2, 2, 6),
   (2, 3, 3), (2, 6, 6), (3, 3, 3), (3, 3, 4), (3, 3, 5), (3, 4, 4), (3, 4, 5), (3, 5, 5),
   (4, 4, 4), (4, 4, 5), (4, 4, 6), (4, 4, 7), (4, 5, 5), (4, 5, 6), (4, 6, 6), (4, 6, 7),
   (4, 7, 7), (5, 5, 5), (5, 5, 6), (5, 6, 6), (6, 6, 6), (6, 6, 7), (6, 7, 7), (7, 7, 7)]

private lemma mem_ne3List_of_nonEdge (a b c : Fin 8) (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : charDepAdjBool (shiftIdx a) (shiftIdx b) = false)
    (h2 : charDepAdjBool (shiftIdx a) (shiftIdx c) = false)
    (h3 : charDepAdjBool (shiftIdx b) (shiftIdx c) = false) :
    (a, b, c) ∈ ne3List := by
  have haux : ∀ a : Fin 8, ∀ b c : Fin 8, a ≤ b → b ≤ c →
      charDepAdjBool (shiftIdx a) (shiftIdx b) = false →
      charDepAdjBool (shiftIdx a) (shiftIdx c) = false →
      charDepAdjBool (shiftIdx b) (shiftIdx c) = false → (a, b, c) ∈ ne3List := by
    intro a; fin_cases a <;> decide
  exact haux a b c hab hbc h1 h2 h3

private lemma weight_one_eq_degree {ι : Type*} (m : ι →₀ ℕ) :
    Finsupp.weight (1 : ι → ℕ) m = m.degree := by
  simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]

private noncomputable def thetaBar (K : Type*) [Field K] (r : Fin 3) :
    MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K :=
  Ideal.Quotient.mk (charDepSimpleGraph.edgeIdeal K) (thetaPoly K r)

private noncomputable def lsopIdeal (K : Type*) [Field K] :
    Ideal (MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K) :=
  Ideal.ofList [thetaBar K 0, thetaBar K 1, thetaBar K 2]

private noncomputable def mkArtin (K : Type*) [Field K] :
    MvPolynomial (Fin 11) K →+*
      ((MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K) ⧸ lsopIdeal K) :=
  (Ideal.Quotient.mk (lsopIdeal K)).comp (Ideal.Quotient.mk (charDepSimpleGraph.edgeIdeal K))

private noncomputable def zVar (K : Type*) [Field K] (i : Fin 8) :
    (MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K) ⧸ lsopIdeal K :=
  mkArtin K (X (shiftIdx i))

private lemma mkArtin_thetaPoly (K : Type*) [Field K] (r : Fin 3) :
    mkArtin K (thetaPoly K r) = 0 := by
  change Ideal.Quotient.mk (lsopIdeal K) (thetaBar K r) = 0
  refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ?_)
  fin_cases r <;> simp

private lemma mkArtin_mul_eq_zero_of_adj (K : Type*) [Field K] {u v : Fin 11}
    (huv : charDepAdjBool u v = true) :
    mkArtin K (X u) * mkArtin K (X v) = 0 := by
  rw [← map_mul]
  have hmem : (X u * X v : MvPolynomial (Fin 11) K) ∈ charDepSimpleGraph.edgeIdeal K :=
    SimpleGraph.mul_X_mem_edgeIdeal_of_adj K ((charDepAdjBool_eq_true_iff u v).mp huv)
  change Ideal.Quotient.mk (lsopIdeal K) (Ideal.Quotient.mk _ (X u * X v)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]

private lemma zVar_mul_eq_zero_of_adj (K : Type*) [Field K] {i j : Fin 8}
    (hij : charDepAdjBool (shiftIdx i) (shiftIdx j) = true) :
    zVar K i * zVar K j = 0 :=
  mkArtin_mul_eq_zero_of_adj K hij

private lemma mkArtin_X0 (K : Type*) [Field K] :
    mkArtin K (X 0) = -(zVar K 0 + zVar K 3 + zVar K 4) := by
  have h := mkArtin_thetaPoly K 0
  rw [thetaPoly_zero, map_add, map_add, map_add] at h
  change mkArtin K (X 0) + zVar K 0 + zVar K 3 + zVar K 4 = 0 at h
  linear_combination h

private lemma mkArtin_X1 (K : Type*) [Field K] :
    mkArtin K (X 1) = -(zVar K 1 + zVar K 3 + zVar K 6 + zVar K 7) := by
  have h := mkArtin_thetaPoly K 1
  rw [thetaPoly_one, map_add, map_add, map_add, map_add] at h
  change mkArtin K (X 1) + zVar K 1 + zVar K 3 + zVar K 6 + zVar K 7 = 0 at h
  linear_combination h

private lemma mkArtin_X2 (K : Type*) [Field K] :
    mkArtin K (X 2) = -(zVar K 2 + zVar K 3 + zVar K 5 + zVar K 7) := by
  have h := mkArtin_thetaPoly K 2
  rw [thetaPoly_two, map_add, map_add, map_add, map_add] at h
  change mkArtin K (X 2) + zVar K 2 + zVar K 3 + zVar K 5 + zVar K 7 = 0 at h
  linear_combination h

private lemma zVar_q0 (K : Type*) [Field K] : zVar K 0 * zVar K 0 = 0 := by
  have h : zVar K 0 * mkArtin K (X 0) = 0 := mkArtin_mul_eq_zero_of_adj K (u := 3) (v := 0) rfl
  have e03 : zVar K 0 * zVar K 3 = 0 := zVar_mul_eq_zero_of_adj K (i := 0) (j := 3) rfl
  have e04 : zVar K 0 * zVar K 4 = 0 := zVar_mul_eq_zero_of_adj K (i := 0) (j := 4) rfl
  rw [mkArtin_X0] at h; linear_combination -h - e03 - e04

private lemma zVar_q1 (K : Type*) [Field K] : zVar K 1 * zVar K 1 + zVar K 1 * zVar K 3 = 0 := by
  have h : zVar K 1 * mkArtin K (X 1) = 0 := mkArtin_mul_eq_zero_of_adj K (u := 4) (v := 1) rfl
  have e16 : zVar K 1 * zVar K 6 = 0 := zVar_mul_eq_zero_of_adj K (i := 1) (j := 6) rfl
  have e17 : zVar K 1 * zVar K 7 = 0 := zVar_mul_eq_zero_of_adj K (i := 1) (j := 7) rfl
  rw [mkArtin_X1] at h; linear_combination -h - e16 - e17

private lemma zVar_q2 (K : Type*) [Field K] : zVar K 2 * zVar K 2 + zVar K 2 * zVar K 3 = 0 := by
  have h : zVar K 2 * mkArtin K (X 2) = 0 := mkArtin_mul_eq_zero_of_adj K (u := 5) (v := 2) rfl
  have e25 : zVar K 2 * zVar K 5 = 0 := zVar_mul_eq_zero_of_adj K (i := 2) (j := 5) rfl
  have e27 : zVar K 2 * zVar K 7 = 0 := zVar_mul_eq_zero_of_adj K (i := 2) (j := 7) rfl
  rw [mkArtin_X2] at h; linear_combination -h - e25 - e27

private lemma zVar_q3 (K : Type*) [Field K] :
    zVar K 3 * zVar K 3 + zVar K 2 * zVar K 3 + zVar K 3 * zVar K 5 = 0 := by
  have h : zVar K 3 * mkArtin K (X 2) = 0 := mkArtin_mul_eq_zero_of_adj K (u := 6) (v := 2) rfl
  have e37 : zVar K 3 * zVar K 7 = 0 := zVar_mul_eq_zero_of_adj K (i := 3) (j := 7) rfl
  rw [mkArtin_X2] at h; linear_combination -h - e37

private lemma zVar_q4 (K : Type*) [Field K] : zVar K 4 * zVar K 4 + zVar K 3 * zVar K 4 = 0 := by
  have h : zVar K 4 * mkArtin K (X 0) = 0 := mkArtin_mul_eq_zero_of_adj K (u := 7) (v := 0) rfl
  have e04 : zVar K 0 * zVar K 4 = 0 := zVar_mul_eq_zero_of_adj K (i := 0) (j := 4) rfl
  rw [mkArtin_X0] at h; linear_combination -h - e04

private lemma zVar_q5 (K : Type*) [Field K] : zVar K 5 * zVar K 5 + zVar K 3 * zVar K 5 = 0 := by
  have h : zVar K 5 * mkArtin K (X 2) = 0 := mkArtin_mul_eq_zero_of_adj K (u := 8) (v := 2) rfl
  have e25 : zVar K 2 * zVar K 5 = 0 := zVar_mul_eq_zero_of_adj K (i := 2) (j := 5) rfl
  have e57 : zVar K 5 * zVar K 7 = 0 := zVar_mul_eq_zero_of_adj K (i := 5) (j := 7) rfl
  rw [mkArtin_X2] at h; linear_combination -h - e25 - e57

private lemma zVar_q6 (K : Type*) [Field K] : zVar K 6 * zVar K 6 + zVar K 6 * zVar K 7 = 0 := by
  have h : zVar K 6 * mkArtin K (X 1) = 0 := mkArtin_mul_eq_zero_of_adj K (u := 9) (v := 1) rfl
  have e16 : zVar K 1 * zVar K 6 = 0 := zVar_mul_eq_zero_of_adj K (i := 1) (j := 6) rfl
  have e36 : zVar K 3 * zVar K 6 = 0 := zVar_mul_eq_zero_of_adj K (i := 3) (j := 6) rfl
  rw [mkArtin_X1] at h; linear_combination -h - e16 - e36

private lemma zVar_q7 (K : Type*) [Field K] : zVar K 7 * zVar K 7 + zVar K 6 * zVar K 7 = 0 := by
  have h : zVar K 7 * mkArtin K (X 1) = 0 := mkArtin_mul_eq_zero_of_adj K (u := 10) (v := 1) rfl
  have e17 : zVar K 1 * zVar K 7 = 0 := zVar_mul_eq_zero_of_adj K (i := 1) (j := 7) rfl
  have e37 : zVar K 3 * zVar K 7 = 0 := zVar_mul_eq_zero_of_adj K (i := 3) (j := 7) rfl
  rw [mkArtin_X1] at h; linear_combination -h - e17 - e37

private lemma zVar_r1 (K : Type*) [Field K] :
    zVar K 0 * zVar K 1 + zVar K 1 * zVar K 3 + zVar K 1 * zVar K 4 = 0 := by
  have h : zVar K 1 * mkArtin K (X 0) = 0 := mkArtin_mul_eq_zero_of_adj K (u := 4) (v := 0) rfl
  rw [mkArtin_X0] at h; linear_combination -h

private lemma zVar_r2 (K : Type*) [Field K] :
    zVar K 0 * zVar K 5 + zVar K 3 * zVar K 5 + zVar K 4 * zVar K 5 = 0 := by
  have h : zVar K 5 * mkArtin K (X 0) = 0 := mkArtin_mul_eq_zero_of_adj K (u := 8) (v := 0) rfl
  rw [mkArtin_X0] at h; linear_combination -h

private lemma zVar_r3 (K : Type*) [Field K] :
    zVar K 1 * zVar K 4 + zVar K 3 * zVar K 4 + zVar K 4 * zVar K 6 + zVar K 4 * zVar K 7 = 0 := by
  have h : zVar K 4 * mkArtin K (X 1) = 0 := mkArtin_mul_eq_zero_of_adj K (u := 7) (v := 1) rfl
  rw [mkArtin_X1] at h; linear_combination -h

private lemma zVar_r4 (K : Type*) [Field K] :
    zVar K 1 * zVar K 2 + zVar K 2 * zVar K 3 + zVar K 2 * zVar K 6 = 0 := by
  have h : zVar K 2 * mkArtin K (X 1) = 0 := mkArtin_mul_eq_zero_of_adj K (u := 5) (v := 1) rfl
  have e27 : zVar K 2 * zVar K 7 = 0 := zVar_mul_eq_zero_of_adj K (i := 2) (j := 7) rfl
  rw [mkArtin_X1] at h; linear_combination -h - e27

private lemma zVar_r5 (K : Type*) [Field K] :
    zVar K 2 * zVar K 6 + zVar K 5 * zVar K 6 + zVar K 6 * zVar K 7 = 0 := by
  have h : zVar K 6 * mkArtin K (X 2) = 0 := mkArtin_mul_eq_zero_of_adj K (u := 9) (v := 2) rfl
  have e36 : zVar K 3 * zVar K 6 = 0 := zVar_mul_eq_zero_of_adj K (i := 3) (j := 6) rfl
  rw [mkArtin_X2] at h; linear_combination -h - e36

private lemma mobius_deg2_span (K : Type*) [Field K] (i j : Fin 8) :
    zVar K i * zVar K j ∈ Submodule.span K
      (Set.range fun p : Fin 11 ↦ zVar K (deg2Pairs p).1 * zVar K (deg2Pairs p).2) := by
  let z := zVar K
  let W2 : Submodule K
      ((MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K) ⧸ lsopIdeal K) :=
    Submodule.span K (Set.range fun p : Fin 11 ↦ z (deg2Pairs p).1 * z (deg2Pairs p).2)
  have hmem (p : Fin 11) : z (deg2Pairs p).1 * z (deg2Pairs p).2 ∈ W2 :=
    Submodule.subset_span ⟨p, rfl⟩
  have w02 : z 0 * z 2 ∈ W2 := hmem 0
  have w06 : z 0 * z 6 ∈ W2 := hmem 1
  have w13 : z 1 * z 3 ∈ W2 := hmem 2
  have w23 : z 2 * z 3 ∈ W2 := hmem 3
  have w34 : z 3 * z 4 ∈ W2 := hmem 4
  have w35 : z 3 * z 5 ∈ W2 := hmem 5
  have w45 : z 4 * z 5 ∈ W2 := hmem 6
  have w46 : z 4 * z 6 ∈ W2 := hmem 7
  have w47 : z 4 * z 7 ∈ W2 := hmem 8
  have w56 : z 5 * z 6 ∈ W2 := hmem 9
  have w67 : z 6 * z 7 ∈ W2 := hmem 10
  have w26 : z 2 * z 6 ∈ W2 := by
    rw [show z 2 * z 6 = -(z 5 * z 6 + z 6 * z 7) by linear_combination zVar_r5 K]
    exact W2.neg_mem (W2.add_mem w56 w67)
  have w12 : z 1 * z 2 ∈ W2 := by
    rw [show z 1 * z 2 = -(z 2 * z 3 + z 2 * z 6) by linear_combination zVar_r4 K]
    exact W2.neg_mem (W2.add_mem w23 w26)
  have w14 : z 1 * z 4 ∈ W2 := by
    rw [show z 1 * z 4 = -(z 3 * z 4 + z 4 * z 6 + z 4 * z 7) by linear_combination zVar_r3 K]
    exact W2.neg_mem (W2.add_mem (W2.add_mem w34 w46) w47)
  have w01 : z 0 * z 1 ∈ W2 := by
    rw [show z 0 * z 1 = -(z 1 * z 3 + z 1 * z 4) by linear_combination zVar_r1 K]
    exact W2.neg_mem (W2.add_mem w13 w14)
  have w05 : z 0 * z 5 ∈ W2 := by
    rw [show z 0 * z 5 = -(z 3 * z 5 + z 4 * z 5) by linear_combination zVar_r2 K]
    exact W2.neg_mem (W2.add_mem w35 w45)
  have w00 : z 0 * z 0 ∈ W2 := (zVar_q0 K).symm ▸ W2.zero_mem
  have w11 : z 1 * z 1 ∈ W2 := by
    rw [show z 1 * z 1 = -(z 1 * z 3) by linear_combination zVar_q1 K]; exact W2.neg_mem w13
  have w22 : z 2 * z 2 ∈ W2 := by
    rw [show z 2 * z 2 = -(z 2 * z 3) by linear_combination zVar_q2 K]; exact W2.neg_mem w23
  have w33 : z 3 * z 3 ∈ W2 := by
    rw [show z 3 * z 3 = -(z 2 * z 3 + z 3 * z 5) by linear_combination zVar_q3 K]
    exact W2.neg_mem (W2.add_mem w23 w35)
  have w44 : z 4 * z 4 ∈ W2 := by
    rw [show z 4 * z 4 = -(z 3 * z 4) by linear_combination zVar_q4 K]; exact W2.neg_mem w34
  have w55 : z 5 * z 5 ∈ W2 := by
    rw [show z 5 * z 5 = -(z 3 * z 5) by linear_combination zVar_q5 K]; exact W2.neg_mem w35
  have w66 : z 6 * z 6 ∈ W2 := by
    rw [show z 6 * z 6 = -(z 6 * z 7) by linear_combination zVar_q6 K]; exact W2.neg_mem w67
  have w77 : z 7 * z 7 ∈ W2 := by
    rw [show z 7 * z 7 = -(z 6 * z 7) by linear_combination zVar_q7 K]; exact W2.neg_mem w67
  have hord2 : ∀ a b : Fin 8, a ≤ b → z a * z b ∈ W2 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
      | exact (not_le.mpr (by decide) hab).elim
      | assumption
      | exact (by rw [zVar_mul_eq_zero_of_adj K rfl]; exact W2.zero_mem)
  rcases le_total i j with hij | hji
  · exact hord2 i j hij
  · rw [show zVar K i * zVar K j = zVar K j * zVar K i by ring]; exact hord2 j i hji

private lemma mobius_deg3_zero (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (i j k : Fin 8) :
    zVar K i * zVar K j * zVar K k = 0 := by
  let z := zVar K
  have e03 : z 0 * z 3 = 0 := zVar_mul_eq_zero_of_adj K (i := 0) (j := 3) rfl
  have e04 : z 0 * z 4 = 0 := zVar_mul_eq_zero_of_adj K (i := 0) (j := 4) rfl
  have e07 : z 0 * z 7 = 0 := zVar_mul_eq_zero_of_adj K (i := 0) (j := 7) rfl
  have e15 : z 1 * z 5 = 0 := zVar_mul_eq_zero_of_adj K (i := 1) (j := 5) rfl
  have e16 : z 1 * z 6 = 0 := zVar_mul_eq_zero_of_adj K (i := 1) (j := 6) rfl
  have e17 : z 1 * z 7 = 0 := zVar_mul_eq_zero_of_adj K (i := 1) (j := 7) rfl
  have e24 : z 2 * z 4 = 0 := zVar_mul_eq_zero_of_adj K (i := 2) (j := 4) rfl
  have e27 : z 2 * z 7 = 0 := zVar_mul_eq_zero_of_adj K (i := 2) (j := 7) rfl
  have e36 : z 3 * z 6 = 0 := zVar_mul_eq_zero_of_adj K (i := 3) (j := 6) rfl
  have e37 : z 3 * z 7 = 0 := zVar_mul_eq_zero_of_adj K (i := 3) (j := 7) rfl
  have e57 : z 5 * z 7 = 0 := zVar_mul_eq_zero_of_adj K (i := 5) (j := 7) rfl
  have q0 := zVar_q0 K; have q1 := zVar_q1 K; have q2 := zVar_q2 K; have q3 := zVar_q3 K
  have q4 := zVar_q4 K; have q5 := zVar_q5 K; have q6 := zVar_q6 K; have q7 := zVar_q7 K
  have r1 := zVar_r1 K; have r2 := zVar_r2 K; have r3 := zVar_r3 K
  have r4 := zVar_r4 K; have r5 := zVar_r5 K
  have h2t :
      (2 : (MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K) ⧸ lsopIdeal K) *
        (z 0 * z 1 * z 2) = 0 := by
    linear_combination z 2 * r1 - z 1 * q3 + z 3 * r1 - z 3 * r3 + z 4 * q3 -
      z 5 * r3 + z 6 * r2 - z 0 * r5 + z 0 * r4 -
      z 1 * e03 - z 2 * e03 + z 6 * e07 - z 1 * e24 + z 3 * e15 + z 4 * e15 -
      z 3 * e24 + z 4 * e36 + z 4 * e37 - z 5 * e36 + z 4 * e57
  have m012 : z 0 * z 1 * z 2 = 0 := by
    have hsmul : (2 : K) • (z 0 * z 1 * z 2) = 0 := by
      rw [show (2 : K) = 1 + 1 by norm_num, add_smul, one_smul]
      linear_combination h2t
    have hinv := congrArg ((2 : K)⁻¹ • ·) hsmul
    rw [smul_smul, inv_mul_cancel₀ h2, one_smul, smul_zero] at hinv
    exact hinv
  have m000 : z 0 * z 0 * z 0 = 0 := by linear_combination z 0 * q0
  have m001 : z 0 * z 0 * z 1 = 0 := by linear_combination z 1 * q0
  have m002 : z 0 * z 0 * z 2 = 0 := by linear_combination z 2 * q0
  have m005 : z 0 * z 0 * z 5 = 0 := by linear_combination z 5 * q0
  have m006 : z 0 * z 0 * z 6 = 0 := by linear_combination z 6 * q0
  have m011 : z 0 * z 1 * z 1 = 0 := by linear_combination z 0 * q1 - z 1 * e03
  have m022 : z 0 * z 2 * z 2 = 0 := by linear_combination z 0 * q2 - z 2 * e03
  have m226 : z 2 * z 2 * z 6 = 0 := by linear_combination z 6 * q2 - z 2 * e36
  have m446 : z 4 * z 4 * z 6 = 0 := by linear_combination z 6 * q4 - z 4 * e36
  have m447 : z 4 * z 4 * z 7 = 0 := by linear_combination z 7 * q4 - z 4 * e37
  have m055 : z 0 * z 5 * z 5 = 0 := by linear_combination z 0 * q5 - z 5 * e03
  have m556 : z 5 * z 5 * z 6 = 0 := by linear_combination z 6 * q5 - z 5 * e36
  have m066 : z 0 * z 6 * z 6 = 0 := by linear_combination z 0 * q6 - z 6 * e07
  have m266 : z 2 * z 6 * z 6 = 0 := by linear_combination z 2 * q6 - z 6 * e27
  have m566 : z 5 * z 6 * z 6 = 0 := by linear_combination z 5 * q6 - z 6 * e57
  have m123 : z 1 * z 2 * z 3 = 0 := by linear_combination z 2 * r1 - m012 - z 1 * e24
  have m026 : z 0 * z 2 * z 6 = 0 := by linear_combination z 0 * r4 - m012 - z 2 * e03
  have m112 : z 1 * z 1 * z 2 = 0 := by linear_combination z 1 * r4 - m123 - z 2 * e16
  have m233 : z 2 * z 3 * z 3 = 0 := by linear_combination z 3 * r4 - m123 - z 2 * e36
  have m056 : z 0 * z 5 * z 6 = 0 := by linear_combination z 0 * r5 - m026 - z 6 * e07
  have m667 : z 6 * z 6 * z 7 = 0 := by linear_combination z 6 * r5 - m266 - m566
  have m677 : z 6 * z 7 * z 7 = 0 := by linear_combination z 7 * r5 - z 6 * e27 - z 6 * e57
  have m122 : z 1 * z 2 * z 2 = 0 := by linear_combination z 1 * q2 - m123
  have m223 : z 2 * z 2 * z 3 = 0 := by linear_combination z 3 * q2 - m233
  have m133 : z 1 * z 3 * z 3 = 0 := by linear_combination z 1 * q3 - m123 - z 3 * e15
  have m666 : z 6 * z 6 * z 6 = 0 := by linear_combination z 6 * q6 - m667
  have m777 : z 7 * z 7 * z 7 = 0 := by linear_combination z 7 * q7 - m677
  have m134 : z 1 * z 3 * z 4 = 0 := by linear_combination z 3 * r1 - m133 - z 1 * e03
  have m144 : z 1 * z 4 * z 4 = 0 := by linear_combination z 4 * r1 - m134 - z 1 * e04
  have m456 : z 4 * z 5 * z 6 = 0 := by linear_combination z 6 * r2 - m056 - z 5 * e36
  have m114 : z 1 * z 1 * z 4 = 0 := by linear_combination z 1 * r3 - m134 - z 4 * e16 - z 4 * e17
  have m334 : z 3 * z 3 * z 4 = 0 := by linear_combination z 3 * r3 - m134 - z 4 * e36 - z 4 * e37
  have m344 : z 3 * z 4 * z 4 = 0 := by linear_combination z 4 * r3 - m144 - m446 - m447
  have m345 : z 3 * z 4 * z 5 = 0 := by linear_combination z 5 * r3 - m456 - z 4 * e15 - z 4 * e57
  have m467 : z 4 * z 6 * z 7 = 0 := by linear_combination z 4 * r5 - m456 - z 6 * e24
  have m113 : z 1 * z 1 * z 3 = 0 := by linear_combination z 3 * q1 - m133
  have m222 : z 2 * z 2 * z 2 = 0 := by linear_combination z 2 * q2 - m223
  have m444 : z 4 * z 4 * z 4 = 0 := by linear_combination z 4 * q4 - m344
  have m445 : z 4 * z 4 * z 5 = 0 := by linear_combination z 5 * q4 - m345
  have m455 : z 4 * z 5 * z 5 = 0 := by linear_combination z 4 * q5 - m345
  have m466 : z 4 * z 6 * z 6 = 0 := by linear_combination z 4 * q6 - m467
  have m477 : z 4 * z 7 * z 7 = 0 := by linear_combination z 4 * q7 - m467
  have m335 : z 3 * z 3 * z 5 = 0 := by linear_combination z 3 * r2 - m345 - z 5 * e03
  have m355 : z 3 * z 5 * z 5 = 0 := by linear_combination z 5 * r2 - m055 - m455
  have m111 : z 1 * z 1 * z 1 = 0 := by linear_combination z 1 * q1 - m113
  have m333 : z 3 * z 3 * z 3 = 0 := by linear_combination z 3 * q3 - m233 - m335
  have m555 : z 5 * z 5 * z 5 = 0 := by linear_combination z 5 * q5 - m355
  have hord3 : ∀ a b c : Fin 8, a ≤ b → b ≤ c → z a * z b * z c = 0 := by
    intro a b c hab hbc
    cases h1 : charDepAdjBool (shiftIdx a) (shiftIdx b)
    · cases h2' : charDepAdjBool (shiftIdx a) (shiftIdx c)
      · cases h3 : charDepAdjBool (shiftIdx b) (shiftIdx c)
        · have hmem := mem_ne3List_of_nonEdge a b c hab hbc h1 h2' h3
          simp only [ne3List, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ <;> assumption
        · linear_combination z a * zVar_mul_eq_zero_of_adj K h3
      · linear_combination z b * zVar_mul_eq_zero_of_adj K h2'
    · linear_combination z c * zVar_mul_eq_zero_of_adj K h1
  rcases le_total i j with hij | hji
  · rcases le_total j k with hjk | hkj
    · exact hord3 i j k hij hjk
    · rcases le_total i k with hik | hki
      · rw [show z i * z j * z k = z i * z k * z j by ring]; exact hord3 i k j hik hkj
      · rw [show z i * z j * z k = z k * z i * z j by ring]; exact hord3 k i j hki hij
  · rcases le_total i k with hik | hki
    · rw [show z i * z j * z k = z j * z i * z k by ring]; exact hord3 j i k hji hik
    · rcases le_total j k with hjk | hkj
      · rw [show z i * z j * z k = z j * z k * z i by ring]; exact hord3 j k i hjk hki
      · rw [show z i * z j * z k = z k * z j * z i by ring]; exact hord3 k j i hkj hji

private lemma multichoose_three_eq (n : ℕ) : (3 : ℕ).multichoose n = (n + 2).choose 2 := by
  rw [Nat.multichoose_eq, show 3 + n - 1 = n + 2 by omega]
  have hsym := Nat.choose_symm (show 2 ≤ n + 2 by omega)
  rwa [show n + 2 - 2 = n by omega] at hsym

private lemma free_hilbert_arith (d : ℕ) :
    (3 : ℕ).multichoose d +
      8 * (if 1 ≤ d then (3 : ℕ).multichoose (d - 1) else 0) +
      11 * (if 2 ≤ d then (3 : ℕ).multichoose (d - 2) else 0) =
    10 * d ^ 2 + 1 := by
  have h2c : ∀ n : ℕ, 2 * (n + 2).choose 2 = (n + 2) * (n + 1) := fun n ↦ by
    rw [Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega]
    have heven : 2 ∣ (n + 2) * (n + 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
    obtain ⟨q, hq⟩ := heven
    rw [hq, Nat.mul_div_right q (by decide)]
  rcases d with _ | _ | k
  · simp
  · simp
  · simp only [show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega, ite_true,
      show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, multichoose_three_eq]
    rw [show k + 2 + 2 = k + 4 by omega, show k + 1 + 2 = k + 3 by omega]
    have hA := h2c (k + 2)
    have hB := h2c (k + 1)
    have hC := h2c k
    have h2eq :
        2 * ((k + 4).choose 2 + 8 * (k + 3).choose 2 + 11 * (k + 2).choose 2) =
          2 * (10 * (k + 2) ^ 2 + 1) := by
      calc 2 * ((k + 4).choose 2 + 8 * (k + 3).choose 2 + 11 * (k + 2).choose 2)
          = 2 * (k + 4).choose 2 + 8 * (2 * (k + 3).choose 2) +
              11 * (2 * (k + 2).choose 2) := by ring
        _ = (k + 4) * (k + 3) + 8 * ((k + 3) * (k + 2)) + 11 * ((k + 2) * (k + 1)) := by
            rw [show k + 4 = k + 2 + 2 by omega, show k + 3 = k + 1 + 2 by omega, hA, hB, hC]
        _ = 2 * (10 * (k + 2) ^ 2 + 1) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2eq

private lemma isHomogeneous_charDepEdgeIdeal (K : Type*) [Field K] :
    let _ : GradedAlgebra (homogeneousSubmodule (Fin 11) K) := MvPolynomial.gradedAlgebra
    (charDepSimpleGraph.edgeIdeal K).IsHomogeneous (homogeneousSubmodule (Fin 11) K) := by
  let _ : GradedAlgebra (homogeneousSubmodule (Fin 11) K) := MvPolynomial.gradedAlgebra
  rw [SimpleGraph.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet]
  exact isHomogeneous_stanleyReisnerIdeal K _

private noncomputable def gradedFreeSubmod (K : Type*) [Field K] (d : ℕ) :
    Submodule K (MvPolynomial (Fin 3) K × (Fin 8 → MvPolynomial (Fin 3) K) ×
      (Fin 11 → MvPolynomial (Fin 3) K)) :=
  Submodule.prod (homogeneousSubmodule (Fin 3) K d)
    (Submodule.prod
      (Submodule.pi Set.univ fun _ : Fin 8 ↦
        if 1 ≤ d then homogeneousSubmodule (Fin 3) K (d - 1) else ⊥)
      (Submodule.pi Set.univ fun _ : Fin 11 ↦
        if 2 ≤ d then homogeneousSubmodule (Fin 3) K (d - 2) else ⊥))

private lemma finrank_gradedFreeSubmod (K : Type*) [Field K] (d : ℕ) :
    Module.Finite K (gradedFreeSubmod K d) ∧
      Module.finrank K (gradedFreeSubmod K d) = 10 * d ^ 2 + 1 := by
  let P := MvPolynomial (Fin 3) K
  let Q1 : Submodule K P := if 1 ≤ d then homogeneousSubmodule (Fin 3) K (d - 1) else ⊥
  let Q2 : Submodule K P := if 2 ≤ d then homogeneousSubmodule (Fin 3) K (d - 2) else ⊥
  have hfin1 : Module.Finite K Q1 := by
    by_cases hd : 1 ≤ d
    · have hQ : Q1 = homogeneousSubmodule (Fin 3) K (d - 1) :=
        ite_eq_left_iff.mpr fun h ↦ (h hd).elim
      rw [hQ]; infer_instance
    · have hQ : Q1 = ⊥ := ite_eq_right_iff.mpr fun h ↦ (hd h).elim
      rw [hQ]; infer_instance
  have hfin2 : Module.Finite K Q2 := by
    by_cases hd : 2 ≤ d
    · have hQ : Q2 = homogeneousSubmodule (Fin 3) K (d - 2) :=
        ite_eq_left_iff.mpr fun h ↦ (h hd).elim
      rw [hQ]; infer_instance
    · have hQ : Q2 = ⊥ := ite_eq_right_iff.mpr fun h ↦ (hd h).elim
      rw [hQ]; infer_instance
  let ePi1 : ↥(Submodule.pi Set.univ (fun _ : Fin 8 ↦ Q1)) ≃ₗ[K] (Fin 8 → Q1) :=
    { toFun := fun f i ↦ ⟨f.1 i, f.2 i trivial⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i _ ↦ (f i).2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let ePi2 : ↥(Submodule.pi Set.univ (fun _ : Fin 11 ↦ Q2)) ≃ₗ[K] (Fin 11 → Q2) :=
    { toFun := fun f i ↦ ⟨f.1 i, f.2 i trivial⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i _ ↦ (f i).2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eV : ↥(gradedFreeSubmod K d) ≃ₗ[K]
      ↥(homogeneousSubmodule (Fin 3) K d) × ((Fin 8 → Q1) × (Fin 11 → Q2)) :=
    (Submodule.prodEquiv _ _).trans
      (LinearEquiv.prodCongr (LinearEquiv.refl K _)
        ((Submodule.prodEquiv _ _).trans (LinearEquiv.prodCongr ePi1 ePi2)))
  refine ⟨Module.Finite.equiv eV.symm, ?_⟩
  rw [eV.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin]
  have hr1 : Module.finrank K Q1 = if 1 ≤ d then (3 : ℕ).multichoose (d - 1) else 0 := by
    by_cases hd : 1 ≤ d
    · have hQ : Q1 = homogeneousSubmodule (Fin 3) K (d - 1) :=
        ite_eq_left_iff.mpr fun h ↦ (h hd).elim
      rw [hQ, ite_eq_left_iff.mpr fun h ↦ (h hd).elim,
        TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin]
    · have hQ : Q1 = ⊥ := ite_eq_right_iff.mpr fun h ↦ (hd h).elim
      rw [hQ, ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
      exact finrank_bot K P
  have hr2 : Module.finrank K Q2 = if 2 ≤ d then (3 : ℕ).multichoose (d - 2) else 0 := by
    by_cases hd : 2 ≤ d
    · have hQ : Q2 = homogeneousSubmodule (Fin 3) K (d - 2) :=
        ite_eq_left_iff.mpr fun h ↦ (h hd).elim
      rw [hQ, ite_eq_left_iff.mpr fun h ↦ (h hd).elim,
        TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin]
    · have hQ : Q2 = ⊥ := ite_eq_right_iff.mpr fun h ↦ (hd h).elim
      rw [hQ, ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
      exact finrank_bot K P
  rw [hr1, hr2, ← add_assoc, free_hilbert_arith d]

private lemma red_monomial_to_z (K : Type*) [Field K] (d : ℕ) (m : Fin 11 →₀ ℕ)
    (hm : m.degree = d) :
    mkArtin K (monomial m 1) ∈ Submodule.span K
      {b : (MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K) ⧸ lsopIdeal K |
        ∃ n : Fin 11 →₀ ℕ, n.degree = d ∧ n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0 ∧
          b = mkArtin K (monomial n 1)} := by
  let Sp : Submodule K
      ((MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K) ⧸ lsopIdeal K) :=
    Submodule.span K
      {b | ∃ n : Fin 11 →₀ ℕ, n.degree = d ∧ n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0 ∧
        b = mkArtin K (monomial n 1)}
  suffices haux : ∀ k : ℕ, ∀ m : Fin 11 →₀ ℕ, m.degree = d → m 0 + m 1 + m 2 = k →
      mkArtin K (monomial m 1) ∈ Sp from haux (m 0 + m 1 + m 2) m hm rfl
  have hx0B : mkArtin K (X 0) = -(mkArtin K (X 3) + mkArtin K (X 6) + mkArtin K (X 7)) :=
    mkArtin_X0 K
  have hx1B : mkArtin K (X 1) =
      -(mkArtin K (X 4) + mkArtin K (X 6) + mkArtin K (X 9) + mkArtin K (X 10)) := mkArtin_X1 K
  have hx2B : mkArtin K (X 2) =
      -(mkArtin K (X 5) + mkArtin K (X 6) + mkArtin K (X 8) + mkArtin K (X 10)) := mkArtin_X2 K
  intro k
  induction k with
  | zero =>
    intro m hmd hk0
    exact Submodule.subset_span ⟨m, hmd, by omega, by omega, by omega, rfl⟩
  | succ k ih =>
    intro m hmd hk
    have hsplit : ∀ (v : Fin 11), 0 < m v →
        m = Finsupp.single v 1 + (m - Finsupp.single v 1) ∧
        (m - Finsupp.single v 1).degree + 1 = d := fun v hv ↦ by
      refine ⟨?_, ?_⟩
      · ext u
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hvu
        · subst hvu; omega
        · omega
      · have hle : Finsupp.single v 1 ≤ m := by
          intro u; simp only [Finsupp.single_apply]; split_ifs with hvu
          · subst hvu; omega
          · exact Nat.zero_le _
        have hdeg : (Finsupp.single v 1 + (m - Finsupp.single v 1)).degree =
            1 + (m - Finsupp.single v 1).degree := by
          rw [map_add, Finsupp.degree_single]
        rw [add_tsub_cancel_of_le hle] at hdeg
        omega
    have hstep_var : ∀ (m' : Fin 11 →₀ ℕ) (w : Fin 11),
        m'.degree + 1 = d → w ≠ 0 → w ≠ 1 → w ≠ 2 → m' 0 + m' 1 + m' 2 = k →
        mkArtin K (X w) * mkArtin K (monomial m' 1) ∈ Sp := fun m' w hdeg hw0 hw1 hw2 hmk ↦ by
      rw [← map_mul, X, monomial_mul_monomial, one_mul]
      refine ih (Finsupp.single w 1 + m') ?_ ?_
      · rw [map_add, Finsupp.degree_single]; omega
      · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hw0.symm,
          Finsupp.single_eq_of_ne hw1.symm, Finsupp.single_eq_of_ne hw2.symm, zero_add]
        exact hmk
    by_cases h0 : 0 < m 0
    · obtain ⟨heq, hdeg⟩ := hsplit 0 h0
      set m' := m - Finsupp.single 0 1
      have hmk : m' 0 + m' 1 + m' 2 = k := by
        simp only [m', Finsupp.tsub_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 11) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 11) ≠ 0)]
        omega
      rw [heq, ← mul_one (1 : K), ← monomial_mul_monomial, ← X, map_mul, hx0B]
      rw [show -(mkArtin K (X 3) + mkArtin K (X 6) + mkArtin K (X 7)) * mkArtin K (monomial m' 1) =
          -(mkArtin K (X 3) * mkArtin K (monomial m' 1) +
            mkArtin K (X 6) * mkArtin K (monomial m' 1) +
            mkArtin K (X 7) * mkArtin K (monomial m' 1)) by ring]
      exact Sp.neg_mem (Sp.add_mem (Sp.add_mem
        (hstep_var m' 3 hdeg (by decide) (by decide) (by decide) hmk)
        (hstep_var m' 6 hdeg (by decide) (by decide) (by decide) hmk))
        (hstep_var m' 7 hdeg (by decide) (by decide) (by decide) hmk))
    · by_cases h1 : 0 < m 1
      · obtain ⟨heq, hdeg⟩ := hsplit 1 h1
        set m' := m - Finsupp.single 1 1
        have hmk : m' 0 + m' 1 + m' 2 = k := by
          simp only [m', Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 11) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (2 : Fin 11) ≠ 1)]
          omega
        rw [heq, ← mul_one (1 : K), ← monomial_mul_monomial, ← X, map_mul, hx1B]
        rw [show -(mkArtin K (X 4) + mkArtin K (X 6) + mkArtin K (X 9) + mkArtin K (X 10)) *
              mkArtin K (monomial m' 1) =
            -(mkArtin K (X 4) * mkArtin K (monomial m' 1) +
              mkArtin K (X 6) * mkArtin K (monomial m' 1) +
              mkArtin K (X 9) * mkArtin K (monomial m' 1) +
              mkArtin K (X 10) * mkArtin K (monomial m' 1)) by ring]
        exact Sp.neg_mem (Sp.add_mem (Sp.add_mem (Sp.add_mem
          (hstep_var m' 4 hdeg (by decide) (by decide) (by decide) hmk)
          (hstep_var m' 6 hdeg (by decide) (by decide) (by decide) hmk))
          (hstep_var m' 9 hdeg (by decide) (by decide) (by decide) hmk))
          (hstep_var m' 10 hdeg (by decide) (by decide) (by decide) hmk))
      · have h2pos : 0 < m 2 := by omega
        obtain ⟨heq, hdeg⟩ := hsplit 2 h2pos
        set m' := m - Finsupp.single 2 1
        have hmk : m' 0 + m' 1 + m' 2 = k := by
          simp only [m', Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 11) ≠ 2),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 11) ≠ 2)]
          omega
        rw [heq, ← mul_one (1 : K), ← monomial_mul_monomial, ← X, map_mul, hx2B]
        rw [show -(mkArtin K (X 5) + mkArtin K (X 6) + mkArtin K (X 8) + mkArtin K (X 10)) *
              mkArtin K (monomial m' 1) =
            -(mkArtin K (X 5) * mkArtin K (monomial m' 1) +
              mkArtin K (X 6) * mkArtin K (monomial m' 1) +
              mkArtin K (X 8) * mkArtin K (monomial m' 1) +
              mkArtin K (X 10) * mkArtin K (monomial m' 1)) by ring]
        exact Sp.neg_mem (Sp.add_mem (Sp.add_mem (Sp.add_mem
          (hstep_var m' 5 hdeg (by decide) (by decide) (by decide) hmk)
          (hstep_var m' 6 hdeg (by decide) (by decide) (by decide) hmk))
          (hstep_var m' 8 hdeg (by decide) (by decide) (by decide) hmk))
          (hstep_var m' 10 hdeg (by decide) (by decide) (by decide) hmk))

private lemma proj_mul_thetaBar (K : Type*) [Field K]
    [GradedAlgebra (quotientPiece (homogeneousSubmodule (Fin 11) K)
      (charDepSimpleGraph.edgeIdeal K))]
    (r : Fin 3) (c : MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K) (d : ℕ) :
    let 𝒜A := quotientPiece (homogeneousSubmodule (Fin 11) K) (charDepSimpleGraph.edgeIdeal K)
    (DirectSum.decompose 𝒜A (thetaBar K r * c) d :
        MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K) =
      if 1 ≤ d then
        thetaBar K r * (DirectSum.decompose 𝒜A c (d - 1) :
          MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K)
      else 0 := by
  classical
  let 𝒜 := homogeneousSubmodule (Fin 11) K
  let I := charDepSimpleGraph.edgeIdeal K
  let A := MvPolynomial (Fin 11) K ⧸ I
  let 𝒜A := quotientPiece 𝒜 I
  let _ : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
  have hθ_hom : thetaBar K r ∈ 𝒜A 1 :=
    mk_mem_quotientPiece 𝒜 I (thetaPoly_mem_homogeneousSubmodule K r)
  let s := (DirectSum.decompose 𝒜A c).support
  have hc_sum : c = ∑ k ∈ s, (DirectSum.decompose 𝒜A c k : A) :=
    (DirectSum.sum_support_decompose 𝒜A c).symm
  have hmul_sum : thetaBar K r * c =
      ∑ k ∈ s, thetaBar K r * (DirectSum.decompose 𝒜A c k : A) := by
    conv_lhs => rw [hc_sum, Finset.mul_sum]
  have hdecomp_sum : ∀ (t : Finset ℕ) (f : ℕ → A),
      (DirectSum.decompose 𝒜A (∑ k ∈ t, f k) d : A) =
        ∑ k ∈ t, (DirectSum.decompose 𝒜A (f k) d : A) := fun t f ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change ((DirectSum.decompose 𝒜A (f a + ∑ k ∈ u, f k) d : 𝒜A d) : A) = _
      rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, ih]
  change (DirectSum.decompose 𝒜A (thetaBar K r * c) d : A) = _
  rw [hmul_sum, hdecomp_sum]
  have hterm : ∀ k ∈ s,
      (DirectSum.decompose 𝒜A (thetaBar K r * (DirectSum.decompose 𝒜A c k : A)) d : A) =
        if 1 + k = d then thetaBar K r * (DirectSum.decompose 𝒜A c k : A) else 0 :=
    fun k _ ↦ by
      have hmem : thetaBar K r * (DirectSum.decompose 𝒜A c k : A) ∈ 𝒜A (1 + k) :=
        mul_mem_quotientPiece 𝒜 I hθ_hom (DirectSum.decompose 𝒜A c k).2
      split_ifs with hk
      · subst hk; exact DirectSum.decompose_of_mem_same 𝒜A hmem
      · exact DirectSum.decompose_of_mem_ne 𝒜A hmem hk
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hd1
  · by_cases hm : d - 1 ∈ s
    · rw [Finset.sum_eq_single (d - 1)]
      · exact ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim
      · intro k _ hk; exact ite_eq_right_iff.mpr fun h ↦ (hk (by omega)).elim
      · intro hnot; exact (hnot hm).elim
    · have hz : (DirectSum.decompose 𝒜A c (d - 1) : A) = 0 := by
        have := DFinsupp.notMem_support_iff.mp hm
        exact congrArg Subtype.val this
      rw [hz, mul_zero]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      exact ite_eq_right_iff.mpr fun heq ↦ by
        have hdk : d - 1 = k := by omega
        exact (hm (hdk ▸ hk)).elim
  · refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega

private noncomputable def freeBasisMapFun (K : Type*) [Field K]
    (x : MvPolynomial (Fin 3) K × (Fin 8 → MvPolynomial (Fin 3) K) ×
      (Fin 11 → MvPolynomial (Fin 3) K)) :
    MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K :=
  lsopHom K x.1 +
    (∑ i : Fin 8, lsopHom K (x.2.1 i) * Ideal.Quotient.mk _ (X (shiftIdx i))) +
    (∑ p : Fin 11, lsopHom K (x.2.2 p) *
      Ideal.Quotient.mk _ (X (shiftIdx (deg2Pairs p).1) * X (shiftIdx (deg2Pairs p).2)))

private lemma freeBasisMapFun_add (K : Type*) [Field K]
    (x y : MvPolynomial (Fin 3) K × (Fin 8 → MvPolynomial (Fin 3) K) ×
      (Fin 11 → MvPolynomial (Fin 3) K)) :
    freeBasisMapFun K (x + y) = freeBasisMapFun K x + freeBasisMapFun K y := by
  simp only [freeBasisMapFun, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_mul,
    Finset.sum_add_distrib]
  abel

private lemma freeBasisMapFun_smul_P (K : Type*) [Field K] (r : MvPolynomial (Fin 3) K)
    (x : MvPolynomial (Fin 3) K × (Fin 8 → MvPolynomial (Fin 3) K) ×
      (Fin 11 → MvPolynomial (Fin 3) K)) :
    freeBasisMapFun K (r • x) = lsopHom K r * freeBasisMapFun K x := by
  simp only [freeBasisMapFun, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, map_mul,
    mul_add, Finset.mul_sum, mul_assoc]

private lemma freeBasisMapFun_smul_K (K : Type*) [Field K] (c : K)
    (x : MvPolynomial (Fin 3) K × (Fin 8 → MvPolynomial (Fin 3) K) ×
      (Fin 11 → MvPolynomial (Fin 3) K)) :
    freeBasisMapFun K (c • x) = c • freeBasisMapFun K x := by
  simp only [freeBasisMapFun, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul,
    smul_mul_assoc, Finset.smul_sum, smul_add]

private lemma freeBasisMapFun_maps_graded (K : Type*) [Field K] (d : ℕ)
    {x : MvPolynomial (Fin 3) K × (Fin 8 → MvPolynomial (Fin 3) K) ×
      (Fin 11 → MvPolynomial (Fin 3) K)}
    (hx : x ∈ gradedFreeSubmod K d) :
    freeBasisMapFun K x ∈
      quotientPiece (homogeneousSubmodule (Fin 11) K) (charDepSimpleGraph.edgeIdeal K) d := by
  let _ : GradedAlgebra (homogeneousSubmodule (Fin 11) K) := MvPolynomial.gradedAlgebra
  let 𝒜 := homogeneousSubmodule (Fin 11) K
  let I := charDepSimpleGraph.edgeIdeal K
  let 𝒜A := quotientPiece 𝒜 I
  rcases hx with ⟨hx0, hx1, hx2⟩
  have h0 : lsopHom K x.1 ∈ 𝒜A d := by
    rw [lsopHom_apply]
    exact mk_mem_quotientPiece 𝒜 I (lsopLift_mem_homogeneousSubmodule K hx0)
  have h1 : (∑ i : Fin 8, lsopHom K (x.2.1 i) *
      (Ideal.Quotient.mk I (X (shiftIdx i)))) ∈ 𝒜A d := by
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hi := hx1 i (Set.mem_univ i)
    split_ifs at hi with hd1
    · rw [lsopHom_apply]
      have hg1 : Ideal.Quotient.mk I (X (shiftIdx i)) ∈ 𝒜A 1 :=
        mk_mem_quotientPiece 𝒜 I ((mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X K _))
      have hmul := mul_mem_quotientPiece 𝒜 I
        (mk_mem_quotientPiece 𝒜 I (lsopLift_mem_homogeneousSubmodule K hi)) hg1
      rwa [Nat.sub_add_cancel hd1] at hmul
    · rw [(Submodule.mem_bot K).mp hi, map_zero, zero_mul]
      exact Submodule.zero_mem _
  have h2' : (∑ p : Fin 11, lsopHom K (x.2.2 p) *
      Ideal.Quotient.mk I (X (shiftIdx (deg2Pairs p).1) * X (shiftIdx (deg2Pairs p).2))) ∈
      𝒜A d := by
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    have hp := hx2 p (Set.mem_univ p)
    split_ifs at hp with hd2
    · rw [lsopHom_apply]
      have hg2 : Ideal.Quotient.mk I
          (X (shiftIdx (deg2Pairs p).1) * X (shiftIdx (deg2Pairs p).2)) ∈ 𝒜A 2 :=
        mk_mem_quotientPiece 𝒜 I ((mem_homogeneousSubmodule 2 _).mpr
          ((isHomogeneous_X K _).mul (isHomogeneous_X K _)))
      have hmul := mul_mem_quotientPiece 𝒜 I
        (mk_mem_quotientPiece 𝒜 I (lsopLift_mem_homogeneousSubmodule K hp)) hg2
      rwa [Nat.sub_add_cancel hd2] at hmul
    · rw [(Submodule.mem_bot K).mp hp, map_zero, zero_mul]
      exact Submodule.zero_mem _
  exact Submodule.add_mem _ (Submodule.add_mem _ h0 h1) h2'

private noncomputable def freeBasisMapDeg (K : Type*) [Field K] (d : ℕ) :
    gradedFreeSubmod K d →ₗ[K]
      quotientPiece (homogeneousSubmodule (Fin 11) K) (charDepSimpleGraph.edgeIdeal K) d :=
  let ΦK : (MvPolynomial (Fin 3) K × (Fin 8 → MvPolynomial (Fin 3) K) ×
      (Fin 11 → MvPolynomial (Fin 3) K)) →ₗ[K]
      (MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K) :=
    { toFun := freeBasisMapFun K
      map_add' := freeBasisMapFun_add K
      map_smul' := freeBasisMapFun_smul_K K }
  (ΦK.domRestrict (gradedFreeSubmod K d)).codRestrict _ fun x ↦
    freeBasisMapFun_maps_graded K d x.2

private lemma modL_surj_deg (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (d : ℕ)
    (a : quotientPiece (homogeneousSubmodule (Fin 11) K) (charDepSimpleGraph.edgeIdeal K) d) :
    ∃ x : gradedFreeSubmod K d,
      Ideal.Quotient.mk (lsopIdeal K) (freeBasisMapDeg K d x).1 =
        Ideal.Quotient.mk (lsopIdeal K) a.1 := by
  classical
  let P := MvPolynomial (Fin 3) K
  let I := charDepSimpleGraph.edgeIdeal K
  let 𝒜 := homogeneousSubmodule (Fin 11) K
  let 𝒜A := quotientPiece 𝒜 I
  let ImB : Submodule K
      ((MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K) ⧸ lsopIdeal K) :=
    Submodule.map ((Ideal.Quotient.mkₐ K (lsopIdeal K)).toLinearMap.comp (𝒜A d).subtype)
      (LinearMap.range (freeBasisMapDeg K d))
  suffices haIm : Ideal.Quotient.mk (lsopIdeal K) a.1 ∈ ImB by
    rcases haIm with ⟨_, ⟨x, rfl⟩, hx⟩
    exact ⟨x, hx⟩
  have hmon_mem : ∀ m : Fin 11 →₀ ℕ, m.degree = d → mkArtin K (monomial m 1) ∈ ImB := by
    intro m hm
    have hsp := red_monomial_to_z K d m hm
    refine (Submodule.span_le.mpr ?_) hsp
    rintro _ ⟨n, hnd, hn0, hn1, hn2, rfl⟩
    have hex_ge3 : ∀ {u : Fin 11 →₀ ℕ}, 0 < u.degree → u 0 = 0 → u 1 = 0 → u 2 = 0 →
        ∃ i : Fin 8, 0 < u (shiftIdx i) := fun {u} hpos hu0 hu1 hu2 ↦ by
      have hne : u ≠ 0 := fun h ↦ by simp [h] at hpos
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne
      have hvpos : 0 < u v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      have hv3 : 3 ≤ v.1 := by
        by_contra hlt
        have hcases : v = 0 ∨ v = 1 ∨ v = 2 := by
          fin_cases v <;> simp_all
        rcases hcases with rfl | rfl | rfl <;> omega
      exact ⟨⟨v.1 - 3, by omega⟩, by
        have : shiftIdx ⟨v.1 - 3, by omega⟩ = v := Fin.ext (by dsimp [shiftIdx]; omega)
        rwa [this]⟩
    have hsplit_idx : ∀ {u : Fin 11 →₀ ℕ} (i : Fin 8), 0 < u (shiftIdx i) →
        u = Finsupp.single (shiftIdx i) 1 + (u - Finsupp.single (shiftIdx i) 1) ∧
        (u - Finsupp.single (shiftIdx i) 1).degree + 1 = u.degree := fun {u} i hi ↦ by
      refine ⟨?_, ?_⟩
      · ext v; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with h
        · subst h; omega
        · omega
      · have hle : Finsupp.single (shiftIdx i) 1 ≤ u := fun v ↦ by
          simp only [Finsupp.single_apply]
          split_ifs with h
          · subst h; omega
          · exact Nat.zero_le _
        have hdeg : (Finsupp.single (shiftIdx i) 1 + (u - Finsupp.single (shiftIdx i) 1)).degree =
            1 + (u - Finsupp.single (shiftIdx i) 1).degree := by
          rw [map_add, Finsupp.degree_single]
        rw [add_tsub_cancel_of_le hle] at hdeg; omega
    rcases d with _ | _ | _ | d'
    · have hn_eq : n = 0 := (Finsupp.degree_eq_zero_iff n).mp hnd
      rw [hn_eq, monomial_zero', map_one]
      let x0 : gradedFreeSubmod K 0 := ⟨(1, 0, 0),
        (mem_homogeneousSubmodule 0 1).mpr (isHomogeneous_one _ _),
        fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
      refine ⟨freeBasisMapDeg K 0 x0, ⟨x0, rfl⟩, ?_⟩
      change Ideal.Quotient.mk (lsopIdeal K) (freeBasisMapFun K x0.1) = 1
      simp [freeBasisMapFun, x0]
    · obtain ⟨i, hi⟩ := hex_ge3 (u := n) (by omega) hn0 hn1 hn2
      obtain ⟨heq, hdeg⟩ := hsplit_idx i hi
      have hrem0 : n - Finsupp.single (shiftIdx i) 1 = 0 :=
        (Finsupp.degree_eq_zero_iff _).mp (by omega)
      rw [heq, hrem0, add_zero, ← X]
      let x1 : gradedFreeSubmod K 1 := ⟨(0, (Pi.single i (1 : P) : Fin 8 → P), 0),
        (mem_homogeneousSubmodule 1 0).mpr (isHomogeneous_zero _ _ _),
        fun j _ ↦ by
          change (Pi.single i (1 : P) : Fin 8 → P) j ∈
            if 1 ≤ (1 : ℕ) then homogeneousSubmodule (Fin 3) K (1 - 1) else ⊥
          rw [ite_eq_left_iff.mpr (fun h ↦ (h (le_refl 1)).elim), Nat.sub_self,
            mem_homogeneousSubmodule]
          by_cases hji : j = i
          · subst hji; rw [Pi.single_eq_same]; exact isHomogeneous_one _ _
          · rw [Pi.single_eq_of_ne hji]; exact isHomogeneous_zero _ _ _,
        fun _ _ ↦ by simp⟩
      refine ⟨freeBasisMapDeg K 1 x1, ⟨x1, rfl⟩, ?_⟩
      change Ideal.Quotient.mk (lsopIdeal K) (freeBasisMapFun K x1.1) = mkArtin K (X (shiftIdx i))
      simp [freeBasisMapFun, x1, mkArtin, Pi.single_apply]
    · obtain ⟨i, hi⟩ := hex_ge3 (u := n) (by omega) hn0 hn1 hn2
      set n₁ := n - Finsupp.single (shiftIdx i) 1
      obtain ⟨heq1, hdeg1⟩ := hsplit_idx i hi
      change n = Finsupp.single (shiftIdx i) 1 + n₁ at heq1
      change n₁.degree + 1 = n.degree at hdeg1
      have hn₁0 : n₁ 0 = 0 := by simp [n₁, hn0]
      have hn₁1 : n₁ 1 = 0 := by simp [n₁, hn1]
      have hn₁2 : n₁ 2 = 0 := by simp [n₁, hn2]
      obtain ⟨j, hj⟩ := hex_ge3 (u := n₁) (by omega) hn₁0 hn₁1 hn₁2
      obtain ⟨heq2, hdeg2⟩ := hsplit_idx j hj
      have hrem0 : n₁ - Finsupp.single (shiftIdx j) 1 = 0 :=
        (Finsupp.degree_eq_zero_iff _).mp (by omega)
      have hn_eq : n = Finsupp.single (shiftIdx i) 1 + Finsupp.single (shiftIdx j) 1 := by
        rw [heq1, heq2, hrem0, add_zero]
      rw [hn_eq, ← mul_one (1 : K), ← monomial_mul_monomial, ← X, ← X, map_mul]
      have hsub_ImB :
          Submodule.span K (Set.range fun p : Fin 11 ↦
            zVar K (deg2Pairs p).1 * zVar K (deg2Pairs p).2) ≤ ImB := by
        rw [Submodule.span_le]
        rintro _ ⟨p, rfl⟩
        let x2 : gradedFreeSubmod K 2 := ⟨(0, 0, (Pi.single p (1 : P) : Fin 11 → P)),
          (mem_homogeneousSubmodule 2 0).mpr (isHomogeneous_zero _ _ _),
          fun _ _ ↦ by
            change (0 : P) ∈
              if 1 ≤ (2 : ℕ) then homogeneousSubmodule (Fin 3) K (2 - 1) else ⊥
            rw [ite_eq_left_iff.mpr (fun h ↦ (h (by decide)).elim)]
            exact Submodule.zero_mem _,
          fun q _ ↦ by
            change (Pi.single p (1 : P) : Fin 11 → P) q ∈
              if 2 ≤ (2 : ℕ) then homogeneousSubmodule (Fin 3) K (2 - 2) else ⊥
            rw [ite_eq_left_iff.mpr (fun h ↦ (h (le_refl 2)).elim), Nat.sub_self,
              mem_homogeneousSubmodule]
            by_cases hqp : q = p
            · subst hqp; rw [Pi.single_eq_same]; exact isHomogeneous_one _ _
            · rw [Pi.single_eq_of_ne hqp]; exact isHomogeneous_zero _ _ _⟩
        refine ⟨freeBasisMapDeg K 2 x2, ⟨x2, rfl⟩, ?_⟩
        change Ideal.Quotient.mk (lsopIdeal K) (freeBasisMapFun K x2.1) =
          zVar K (deg2Pairs p).1 * zVar K (deg2Pairs p).2
        simp [freeBasisMapFun, x2, zVar, mkArtin, Pi.single_apply]
      exact hsub_ImB (mobius_deg2_span K i j)
    · obtain ⟨i, hi⟩ := hex_ge3 (u := n) (by omega) hn0 hn1 hn2
      set n₁ := n - Finsupp.single (shiftIdx i) 1
      obtain ⟨heq1, hdeg1⟩ := hsplit_idx i hi
      change n = Finsupp.single (shiftIdx i) 1 + n₁ at heq1
      change n₁.degree + 1 = n.degree at hdeg1
      obtain ⟨j, hj⟩ := hex_ge3 (u := n₁) (by omega) (by simp [n₁, hn0]) (by simp [n₁, hn1])
        (by simp [n₁, hn2])
      set n₂ := n₁ - Finsupp.single (shiftIdx j) 1
      obtain ⟨heq2, hdeg2⟩ := hsplit_idx j hj
      change n₁ = Finsupp.single (shiftIdx j) 1 + n₂ at heq2
      change n₂.degree + 1 = n₁.degree at hdeg2
      obtain ⟨k, hk⟩ := hex_ge3 (u := n₂) (by omega) (by simp [n₂, n₁, hn0]) (by simp [n₂, n₁, hn1])
        (by simp [n₂, n₁, hn2])
      set n₃ := n₂ - Finsupp.single (shiftIdx k) 1
      obtain ⟨heq3, _⟩ := hsplit_idx k hk
      change n₂ = Finsupp.single (shiftIdx k) 1 + n₃ at heq3
      have hn_eq : n = Finsupp.single (shiftIdx i) 1 + Finsupp.single (shiftIdx j) 1 +
          Finsupp.single (shiftIdx k) 1 + n₃ := by
        rw [heq1, heq2, heq3]; abel
      have hmon_eq : (monomial n (1 : K) : MvPolynomial (Fin 11) K) =
          X (shiftIdx i) * X (shiftIdx j) * X (shiftIdx k) * monomial n₃ 1 := by
        rw [hn_eq, X, X, X, monomial_mul_monomial, monomial_mul_monomial,
          monomial_mul_monomial, one_mul, one_mul, one_mul]
      have hzero : mkArtin K (monomial n 1) = 0 := by
        rw [hmon_eq, map_mul, map_mul, map_mul]
        change zVar K i * zVar K j * zVar K k * mkArtin K (monomial n₃ 1) = 0
        linear_combination mkArtin K (monomial n₃ 1) * mobius_deg3_zero K h2 i j k
      rw [hzero]
      exact ImB.zero_mem
  obtain ⟨f, hf_hom, hf_eq⟩ := (mem_quotientPiece_iff 𝒜 I).mp a.2
  have hf_deg : f.IsHomogeneous d := (mem_homogeneousSubmodule d f).mp hf_hom
  rw [← hf_eq]
  change mkArtin K f ∈ ImB
  rw [f.as_sum, map_sum]
  refine ImB.sum_mem fun m hm ↦ ?_
  have hsm : mkArtin K (monomial m (f.coeff m)) = f.coeff m • mkArtin K (monomial m 1) := by
    conv_lhs => rw [← mul_one (f.coeff m), ← smul_eq_mul, ← smul_monomial]
    change (Ideal.Quotient.mkₐ K (lsopIdeal K))
      ((Ideal.Quotient.mkₐ K I) (f.coeff m • monomial m 1)) = _
    rw [map_smul, map_smul]
    rfl
  rw [hsm]
  have hmdeg : m.degree = d := by
    rw [← weight_one_eq_degree]
    exact hf_deg (mem_support_iff.mp hm)
  exact ImB.smul_mem _ (hmon_mem m hmdeg)

/-- Over any field `K` with `(2 : K) ≠ 0`, `K[x₁..x₁₁] / I(G)` is Cohen–Macaulay. -/
theorem isCohenMacaulay_charDepSimpleGraph_of_two_ne_zero (K : Type*) [Field K]
    (h2 : (2 : K) ≠ 0) :
    TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K) := by
  classical
  let P := MvPolynomial (Fin 3) K
  let I := charDepSimpleGraph.edgeIdeal K
  let A := MvPolynomial (Fin 11) K ⧸ I
  let 𝒜 := homogeneousSubmodule (Fin 11) K
  let 𝒜A := quotientPiece 𝒜 I
  let _ : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
  let _ : GradedAlgebra (homogeneousSubmodule (Fin 3) K) := MvPolynomial.gradedAlgebra
  have hI_hom : I.IsHomogeneous 𝒜 := isHomogeneous_charDepEdgeIdeal K
  let _ : GradedAlgebra 𝒜A := gradedAlgebraQuotientPiece 𝒜 I hI_hom
  let _ : Algebra P A := (lsopHom K).toRingHom.toAlgebra
  have hPA_smul : ∀ (p : P) (a : A), p • a = lsopHom K p * a := fun _ _ ↦ rfl
  let Φ : P × (Fin 8 → P) × (Fin 11 → P) →ₗ[P] A :=
    { toFun := freeBasisMapFun K
      map_add' := freeBasisMapFun_add K
      map_smul' := fun r x ↦ freeBasisMapFun_smul_P K r x }
  let V := gradedFreeSubmod K
  let Φd := freeBasisMapDeg K
  have hlsop_eq : lsopIdeal K =
      Ideal.span ({thetaBar K 0, thetaBar K 1, thetaBar K 2} : Set A) := by
    dsimp [lsopIdeal, Ideal.ofList]
    congr 1
    ext r
    simp
  -- Step 1: Surjectivity of `Φd d` for all `d` by induction on `d`.
  have hΦd_surj : ∀ d : ℕ, Function.Surjective (Φd d) := by
    intro d
    induction d with
    | zero =>
      intro a
      obtain ⟨x, hx⟩ := modL_surj_deg K h2 0 a
      have hsub : a.1 - (Φd 0 x).1 ∈ lsopIdeal K := Ideal.Quotient.eq.mp hx.symm
      rw [hlsop_eq, Ideal.mem_span_insert] at hsub
      obtain ⟨c0, b1, hb1, hsub1⟩ := hsub
      rw [Ideal.mem_span_insert] at hb1
      obtain ⟨c1, b2, hb2, hsub2⟩ := hb1
      rw [Ideal.mem_span_singleton] at hb2
      obtain ⟨c2, rfl⟩ := hb2
      have hdiff : a.1 - (Φd 0 x).1 =
          thetaBar K 0 * c0 + thetaBar K 1 * c1 + thetaBar K 2 * c2 := by
        rw [hsub1, hsub2]; ring
      have hmem0 : a.1 - (Φd 0 x).1 ∈ 𝒜A 0 := Submodule.sub_mem _ a.2 (Φd 0 x).2
      have hproj := congrArg (fun u ↦ (DirectSum.decompose 𝒜A u 0 : A)) hdiff
      rw [DirectSum.decompose_of_mem_same 𝒜A hmem0] at hproj
      change a.1 - (Φd 0 x).1 =
        (DirectSum.decompose 𝒜A
          (thetaBar K 0 * c0 + thetaBar K 1 * c1 + thetaBar K 2 * c2) 0 : A) at hproj
      have hadd_dec : ∀ u v : A, (DirectSum.decompose 𝒜A (u + v) 0 : A) =
          (DirectSum.decompose 𝒜A u 0 : A) + (DirectSum.decompose 𝒜A v 0 : A) := fun u v ↦ by
        rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
      rw [hadd_dec, hadd_dec, proj_mul_thetaBar K 0, proj_mul_thetaBar K 1,
        proj_mul_thetaBar K 2] at hproj
      simp only [show ¬ (1 : ℕ) ≤ 0 by decide, ite_false, add_zero] at hproj
      exact ⟨x, Subtype.ext (sub_eq_zero.mp hproj).symm⟩
    | succ d ih =>
      intro a
      obtain ⟨x, hx⟩ := modL_surj_deg K h2 (d + 1) a
      have hsub : a.1 - (Φd (d + 1) x).1 ∈ lsopIdeal K := Ideal.Quotient.eq.mp hx.symm
      rw [hlsop_eq, Ideal.mem_span_insert] at hsub
      obtain ⟨c0, b1, hb1, hsub1⟩ := hsub
      rw [Ideal.mem_span_insert] at hb1
      obtain ⟨c1, b2, hb2, hsub2⟩ := hb1
      rw [Ideal.mem_span_singleton] at hb2
      obtain ⟨c2, rfl⟩ := hb2
      have hdiff : a.1 - (Φd (d + 1) x).1 =
          thetaBar K 0 * c0 + thetaBar K 1 * c1 + thetaBar K 2 * c2 := by
        rw [hsub1, hsub2]; ring
      have hmemd : a.1 - (Φd (d + 1) x).1 ∈ 𝒜A (d + 1) := Submodule.sub_mem _ a.2 (Φd (d + 1) x).2
      have hproj := congrArg (fun u ↦ (DirectSum.decompose 𝒜A u (d + 1) : A)) hdiff
      rw [DirectSum.decompose_of_mem_same 𝒜A hmemd] at hproj
      have hadd_dec : ∀ u v : A, (DirectSum.decompose 𝒜A (u + v) (d + 1) : A) =
          (DirectSum.decompose 𝒜A u (d + 1) : A) +
            (DirectSum.decompose 𝒜A v (d + 1) : A) := fun u v ↦ by
        rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
      change a.1 - (Φd (d + 1) x).1 =
        (DirectSum.decompose 𝒜A
          (thetaBar K 0 * c0 + thetaBar K 1 * c1 + thetaBar K 2 * c2) (d + 1) : A) at hproj
      rw [hadd_dec, hadd_dec, proj_mul_thetaBar K 0, proj_mul_thetaBar K 1,
        proj_mul_thetaBar K 2] at hproj
      simp only [show 1 ≤ d + 1 by omega, ite_true] at hproj
      change a.1 - (Φd (d + 1) x).1 =
        thetaBar K 0 * (DirectSum.decompose 𝒜A c0 d : A) +
          thetaBar K 1 * (DirectSum.decompose 𝒜A c1 d : A) +
          thetaBar K 2 * (DirectSum.decompose 𝒜A c2 d : A) at hproj
      obtain ⟨y0, hy0⟩ := ih (DirectSum.decompose 𝒜A c0 d)
      obtain ⟨y1, hy1⟩ := ih (DirectSum.decompose 𝒜A c1 d)
      obtain ⟨y2, hy2⟩ := ih (DirectSum.decompose 𝒜A c2 d)
      have hshift_V : ∀ (r : Fin 3) (y : V d), ((X r : P) • y.1) ∈ V (d + 1) := fun r y ↦ by
        rcases y.2 with ⟨hy_0, hy_1, hy_2⟩
        have hXr : (X r : P) ∈ homogeneousSubmodule (Fin 3) K 1 :=
          (mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X K r)
        refine ⟨?_, fun i _ ↦ ?_, fun p _ ↦ ?_⟩
        · have hm := SetLike.mul_mem_graded hXr hy_0
          rwa [add_comm] at hm
        · change (X r : P) * y.1.2.1 i ∈
            if 1 ≤ d + 1 then homogeneousSubmodule (Fin 3) K (d + 1 - 1) else ⊥
          rw [ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim), Nat.add_sub_cancel]
          have hi := hy_1 i trivial
          split_ifs at hi with hd1
          · have hm := SetLike.mul_mem_graded hXr hi
            rwa [show 1 + (d - 1) = d by omega] at hm
          · rw [(Submodule.mem_bot K).mp hi, mul_zero]; exact Submodule.zero_mem _
        · have hp := hy_2 p trivial
          change (X r : P) * y.1.2.2 p ∈
            if 2 ≤ d + 1 then homogeneousSubmodule (Fin 3) K (d + 1 - 2) else ⊥
          split_ifs with hd2
          · split_ifs at hp with hd2'
            · have hm := SetLike.mul_mem_graded hXr hp
              rwa [show 1 + (d - 2) = d + 1 - 2 by omega] at hm
            · rw [(Submodule.mem_bot K).mp hp, mul_zero]; exact Submodule.zero_mem _
          · split_ifs at hp with hd2'
            · omega
            · rw [(Submodule.mem_bot K).mp hp, mul_zero]; exact Submodule.zero_mem _
      let z0 : V (d + 1) := ⟨(X 0 : P) • y0.1, hshift_V 0 y0⟩
      let z1 : V (d + 1) := ⟨(X 1 : P) • y1.1, hshift_V 1 y1⟩
      let z2 : V (d + 1) := ⟨(X 2 : P) • y2.1, hshift_V 2 y2⟩
      refine ⟨x + z0 + z1 + z2, Subtype.ext ?_⟩
      have hΦz : ∀ (r : Fin 3) (y : V d) (hmem : (X r : P) • y.1 ∈ V (d + 1)),
          (Φd (d + 1) ⟨(X r : P) • y.1, hmem⟩).1 = thetaBar K r * (Φd d y).1 := fun r y _ ↦ by
        change Φ ((X r : P) • y.1) = thetaBar K r * Φ y.1
        rw [map_smul, hPA_smul, lsopHom_X]
        rfl
      rw [map_add, map_add, map_add, Submodule.coe_add, Submodule.coe_add, Submodule.coe_add]
      rw [hΦz 0 y0, hΦz 1 y1, hΦz 2 y2, hy0, hy1, hy2]
      linear_combination -hproj
  -- Step 2: Injectivity of `Φd d` via equal finrank (`10 * d ^ 2 + 1`).
  have hΦd_inj : ∀ d : ℕ, Function.Injective (Φd d) := fun d ↦ by
    have : Module.Finite K (V d) := (finrank_gradedFreeSubmod K d).1
    have hfr : Module.finrank K (V d) = Module.finrank K (𝒜A d) := by
      rw [(finrank_gradedFreeSubmod K d).2, finrank_quotientPiece_edgeIdeal K d]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mpr (hΦd_surj d)
  -- Step 3: Bijectivity of `Φ`, hence `Module.Free P A`, `Module.Flat P A`, `IsCohenMacaulay A`.
  have hΦ_surj : Function.Surjective Φ := by
    intro a
    rw [← DirectSum.sum_support_decompose 𝒜A a]
    have hmem : ∀ d ∈ (DirectSum.decompose 𝒜A a).support,
        (DirectSum.decompose 𝒜A a d : A) ∈ LinearMap.range Φ := fun d _ ↦ by
      obtain ⟨x, hx⟩ := hΦd_surj d (DirectSum.decompose 𝒜A a d)
      exact ⟨x.1, congrArg Subtype.val hx⟩
    exact Submodule.sum_mem (LinearMap.range Φ) hmem
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    let comp : ℕ → P × (Fin 8 → P) × (Fin 11 → P) := fun d ↦
      (homogeneousComponent d x.1,
       fun i ↦ if 1 ≤ d then homogeneousComponent (d - 1) (x.2.1 i) else 0,
       fun p ↦ if 2 ≤ d then homogeneousComponent (d - 2) (x.2.2 p) else 0)
    have hcomp_V : ∀ d : ℕ, comp d ∈ V d := fun d ↦ by
      refine ⟨(mem_homogeneousSubmodule d _).mpr (homogeneousComponent_isHomogeneous d x.1),
        fun i _ ↦ ?_, fun p _ ↦ ?_⟩
      · dsimp [comp]; split_ifs
        · exact (mem_homogeneousSubmodule _ _).mpr (homogeneousComponent_isHomogeneous _ _)
        · exact Submodule.zero_mem _
      · dsimp [comp]; split_ifs
        · exact (mem_homogeneousSubmodule _ _).mpr (homogeneousComponent_isHomogeneous _ _)
        · exact Submodule.zero_mem _
    let N : ℕ := x.1.totalDegree +
      (Finset.univ.sup fun i : Fin 8 ↦ (x.2.1 i).totalDegree) +
      (Finset.univ.sup fun p : Fin 11 ↦ (x.2.2 p).totalDegree) + 3
    have hsum_poly : ∀ (q : P) (M : ℕ), q.totalDegree < M →
        ∑ k ∈ Finset.range M, homogeneousComponent k q = q := fun q M hM ↦ by
      conv_rhs => rw [← sum_homogeneousComponent q]
      exact (Finset.sum_subset (Finset.range_mono hM) fun k _ hk ↦
        homogeneousComponent_eq_zero k q (not_lt.mp (Finset.mem_range.not.mp hk))).symm
    have hx_sum : ∑ d ∈ Finset.range N, comp d = x := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [Prod.fst_sum]; exact hsum_poly x.1 N (by omega)
      · funext i
        rw [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply]
        have hlt : (x.2.1 i).totalDegree < N - 1 := by
          have := Finset.le_sup (f := fun j : Fin 8 ↦ (x.2.1 j).totalDegree) (Finset.mem_univ i)
          omega
        have hN : N = (N - 1) + 1 := by omega
        conv_lhs => rw [hN, Finset.sum_range_succ']
        simp only [comp, show ¬ (1 : ℕ) ≤ 0 by decide, ite_false, add_zero]
        have hcongr : ∑ k ∈ Finset.range (N - 1),
            (if 1 ≤ k + 1 then homogeneousComponent (k + 1 - 1) (x.2.1 i) else 0) =
            ∑ k ∈ Finset.range (N - 1), homogeneousComponent k (x.2.1 i) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim), Nat.add_sub_cancel]
        rw [hcongr, hsum_poly (x.2.1 i) (N - 1) hlt]
      · funext p
        rw [Prod.snd_sum, Prod.snd_sum, Finset.sum_apply]
        have hlt : (x.2.2 p).totalDegree < N - 2 := by
          have := Finset.le_sup (f := fun q : Fin 11 ↦ (x.2.2 q).totalDegree) (Finset.mem_univ p)
          omega
        have hN : N = (N - 2) + 2 := by omega
        conv_lhs => rw [hN, Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [comp, show ¬ (2 : ℕ) ≤ 0 by decide, show ¬ (2 : ℕ) ≤ 1 by decide,
          ite_false, add_zero]
        have hcongr : ∑ k ∈ Finset.range (N - 2),
            (if 2 ≤ k + 2 then homogeneousComponent (k + 2 - 2) (x.2.2 p) else 0) =
            ∑ k ∈ Finset.range (N - 2), homogeneousComponent k (x.2.2 p) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim), Nat.add_sub_cancel]
        rw [hcongr, hsum_poly (x.2.2 p) (N - 2) hlt]
    have hΦ_sum0 : ∑ d ∈ Finset.range N, Φ (comp d) = 0 := by
      rw [← map_sum, hx_sum, hx]
    have hcomp0 : ∀ d ∈ Finset.range N, comp d = 0 := fun d hd ↦ by
      have hΦ0 : Φ (comp d) = 0 := by
        have hdecomp_sum : ∀ (t : Finset ℕ) (f : ℕ → A),
            (DirectSum.decompose 𝒜A (∑ k ∈ t, f k) d : A) =
              ∑ k ∈ t, (DirectSum.decompose 𝒜A (f k) d : A) := fun t f ↦ by
          induction t using Finset.induction_on with
          | empty => simp
          | insert a u ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            change ((DirectSum.decompose 𝒜A (f a + ∑ k ∈ u, f k) d : 𝒜A d) : A) = _
            rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, ih]
        have hproj := congrArg (fun u ↦ (DirectSum.decompose 𝒜A u d : A)) hΦ_sum0
        rw [hdecomp_sum, DirectSum.decompose_zero, DirectSum.zero_apply,
          Submodule.coe_zero] at hproj
        have hmem_k : ∀ k : ℕ, Φ (comp k) ∈ 𝒜A k := fun k ↦
          freeBasisMapFun_maps_graded K k (hcomp_V k)
        rw [Finset.sum_eq_single d] at hproj
        · rwa [DirectSum.decompose_of_mem_same 𝒜A (hmem_k d)] at hproj
        · intro k _ hkd
          exact DirectSum.decompose_of_mem_ne 𝒜A (hmem_k k) hkd
        · intro hnot; exact (hnot hd).elim
      have hsub0 : Φd d ⟨comp d, hcomp_V d⟩ = 0 := Subtype.ext hΦ0
      exact congrArg Subtype.val (hΦd_inj d (hsub0.trans (map_zero (Φd d)).symm))
    rw [← hx_sum]
    exact Finset.sum_eq_zero hcomp0
  let ePA : (P × (Fin 8 → P) × (Fin 11 → P)) ≃ₗ[P] A :=
    LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  have : Module.Free P A := Module.Free.of_equiv' inferInstance ePA
  have : Module.Flat P A := inferInstance
  exact (isCohenMacaulay_edgeRing_iff_flat K).mpr this

end CharNeTwo

end Papers.arxiv_1710_03785
