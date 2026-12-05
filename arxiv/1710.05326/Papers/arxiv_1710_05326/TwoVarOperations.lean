/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thai Hoa, Pham Thi Kim Minh, Nguyen
   Sum, "On the action of the Steenrod-Milnor operations on the invariants of the general linear
   groups", arXiv:1710.05326v1, https://arxiv.org/abs/1710.05326v1. Original paper copyright (c)
   2017 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1710_05326.MuiInvariants

import Mathlib.Data.Finset.NatAntidiagonal
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Two-Variable Steenrod-Milnor Operations, Lemma 2.2, and Dickson Invariant Recurrences

This module specializes the pure-polynomial Milnor operations
`AlgebraicTopology.milnorPolyOp` to length-two operations $\mathrm{St}^{(i, j)}$ (`stTwo p i j`)
acting on $(\mathbb{Z}/p\mathbb{Z})[y_0, y_1]$, proves Lemma 2.2 of Hoa--Minh--Sum
(`arXiv:1710.05326v1`) giving the complete action tables on $L_2$, $L_{2, 0}$, and $L_{2, 1}$, and
derives the Cartan inversion recurrences for $\mathrm{St}^{(i, j)} Q_{2, 0}$ and
$\mathrm{St}^{(i, j)} Q_{2, 1}$ by canceling $L_2 \ne 0$.

## Main declarations

* `Papers.arxiv_1710_05326.stTwo`: the two-variable Steenrod-Milnor operation
  $\mathrm{St}^{(i, j)} = \mathrm{St}^{\emptyset, (i, j)}$ on
  `MvPolynomial (Fin 2) (ZMod p)`.
* `Papers.arxiv_1710_05326.stTwo_mul`,
  `Papers.arxiv_1710_05326.stTwo_eq_zero_of_totalDegree_lt`: Cartan formula and total-degree
  stability for `stTwo`.
* `Papers.arxiv_1710_05326.stTwo_mooreDetPoly`,
  `Papers.arxiv_1710_05326.stTwo_dicksonUpperL_zero`,
  `Papers.arxiv_1710_05326.stTwo_dicksonUpperL_one`: Lemma 2.2 action tables (Sum [20]) for
  $L_2$, $L_{2, 0}$, and $L_{2, 1}$.
* `Papers.arxiv_1710_05326.stTwo_dicksonInvariant_zero_recurrence`,
  `Papers.arxiv_1710_05326.stTwo_dicksonInvariant_one_recurrence`: general Cartan inversion
  recurrences for $\mathrm{St}^{(i, j)} Q_{2, 0}$ and $\mathrm{St}^{(i, j)} Q_{2, 1}$.

## Source correspondence

* `main.tex` (`Lemma 2.2`, lines 116--154):
  * `Papers.arxiv_1710_05326.stTwo_mooreDetPoly` (first table, lines 121--128);
  * `Papers.arxiv_1710_05326.stTwo_dicksonUpperL_zero` (second table, lines 131--138);
  * `Papers.arxiv_1710_05326.stTwo_dicksonUpperL_one` (third table, lines 141--153).

## Formalization notes

None for Lemma 2.2 (all entries hold for every prime $p$).
-/

public section

namespace Papers.arxiv_1710_05326

open AlgebraicTopology

/-! ### 1. Two-Variable Steenrod-Milnor Operations $\mathrm{St}^{(i, j)}$ -/

section TwoVarSt

/-- The length-two pure-polynomial Steenrod-Milnor operation
$\mathrm{St}^{(i, j)} = \mathrm{St}^{\emptyset, i \Delta_1 + j \Delta_2}$ on
$(\mathbb{Z}/p\mathbb{Z})[y_0, y_1]$. -/
noncomputable def stTwo (p i j : ℕ) :
    MvPolynomial (Fin 2) (ZMod p) →ₗ[ZMod p] MvPolynomial (Fin 2) (ZMod p) :=
  milnorPolyOp p (Finsupp.single 1 i + Finsupp.single 2 j)

/-- Explicit unfolding of `stTwo`. -/
theorem stTwo_def (p i j : ℕ) :
    stTwo p i j = milnorPolyOp p (Finsupp.single 1 i + Finsupp.single 2 j) := by
  rw [stTwo]

/-- Identity property $\mathrm{St}^{(0, 0)} = \mathrm{id}$. -/
@[simp] theorem stTwo_zero_zero (p : ℕ) (f : MvPolynomial (Fin 2) (ZMod p)) :
    stTwo p 0 0 f = f := by
  rw [stTwo_def, Finsupp.single_zero, Finsupp.single_zero, add_zero, milnorPolyOp_zero_apply]

/-- Total-degree stability: if $\deg_{\mathrm{tot}}(f) < i + j$, then
$\mathrm{St}^{(i, j)}(f) = 0$. -/
theorem stTwo_eq_zero_of_totalDegree_lt (p i j : ℕ) {f : MvPolynomial (Fin 2) (ZMod p)}
    (hdeg : f.totalDegree < i + j) : stTwo p i j f = 0 := by
  rw [stTwo_def]
  apply milnorPolyOp_eq_zero_of_totalDegree_lt
  have hsum : ((Finsupp.single (1 : ℕ+) i + Finsupp.single 2 j).sum fun _ c ↦ c) = i + j := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  simpa only [hsum] using hdeg

private lemma single_one_add_two_eq_iff (a b i j : ℕ) :
    Finsupp.single (1 : ℕ+) a + Finsupp.single 2 b =
      Finsupp.single 1 i + Finsupp.single 2 j ↔ i = a ∧ j = b := by
  constructor
  · intro h
    have h1 := DFunLike.congr_fun h 1
    have h2 := DFunLike.congr_fun h 2
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : ℕ+) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (2 : ℕ+) ≠ 1), add_zero, zero_add] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Specialized Cartan product formula for $\mathrm{St}^{(i, j)}$ on
$(\mathbb{Z}/p\mathbb{Z})[y_0, y_1]$:
$\mathrm{St}^{(i, j)}(fg) = \sum_{a = 0}^i \sum_{b = 0}^j
\mathrm{St}^{(i - a, j - b)}(f) \, \mathrm{St}^{(a, b)}(g)$. -/
theorem stTwo_mul (p i j : ℕ) (f g : MvPolynomial (Fin 2) (ZMod p)) :
    stTwo p i j (f * g) =
      ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        stTwo p (i - a) (j - b) f * stTwo p a b g := by
  classical
  let R : ℕ+ →₀ ℕ := Finsupp.single 1 i + Finsupp.single 2 j
  rw [stTwo_def, milnorPolyOp_mul]
  let φ : ℕ × ℕ → (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ) := fun ab ↦
    (Finsupp.single 1 (i - ab.1) + Finsupp.single 2 (j - ab.2),
      Finsupp.single 1 ab.1 + Finsupp.single 2 ab.2)
  have hbij :
      (∑ x ∈ Finset.antidiagonal R, milnorPolyOp p x.1 f * milnorPolyOp p x.2 g) =
        ∑ ab ∈ Finset.range (i + 1) ×ˢ Finset.range (j + 1),
          milnorPolyOp p (φ ab).1 f * milnorPolyOp p (φ ab).2 g := by
    symm
    refine Finset.sum_bij (fun ab _ ↦ φ ab) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro ab hab
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
      rw [Finset.mem_antidiagonal]
      change (Finsupp.single 1 (i - ab.1) + Finsupp.single 2 (j - ab.2)) +
        (Finsupp.single 1 ab.1 + Finsupp.single 2 ab.2) = R
      ext k
      simp only [R, Finsupp.coe_add, Pi.add_apply]
      have h1 := Nat.sub_add_cancel (Nat.lt_succ_iff.mp hab.1)
      have h2 := Nat.sub_add_cancel (Nat.lt_succ_iff.mp hab.2)
      by_cases hk1 : k = 1
      · subst hk1
        simp [Finsupp.single_eq_of_ne (by decide : (1 : ℕ+) ≠ 2), h1]
      · by_cases hk2 : k = 2
        · subst hk2
          simp [Finsupp.single_eq_of_ne (by decide : (2 : ℕ+) ≠ 1), h2]
        · simp [Finsupp.single_eq_of_ne hk1, Finsupp.single_eq_of_ne hk2]
    · intro ab₁ _ ab₂ _ h
      have h2 := congrArg Prod.snd h
      dsimp only [φ] at h2
      rw [single_one_add_two_eq_iff] at h2
      exact Prod.ext h2.1.symm h2.2.symm
    · intro x hx
      rw [Finset.mem_antidiagonal] at hx
      have hx1 : x.1 1 + x.2 1 = i := by
        have h := DFunLike.congr_fun hx 1
        simp only [R, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : ℕ+) ≠ 2), add_zero] at h
        exact h
      have hx2 : x.1 2 + x.2 2 = j := by
        have h := DFunLike.congr_fun hx 2
        simp only [R, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (2 : ℕ+) ≠ 1), zero_add] at h
        exact h
      have hother : ∀ k : ℕ+, k ≠ 1 → k ≠ 2 → x.1 k = 0 ∧ x.2 k = 0 := fun k hk1 hk2 ↦ by
        have h := DFunLike.congr_fun hx k
        simp only [R, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hk1,
          Finsupp.single_eq_of_ne hk2, add_zero] at h
        exact Nat.add_eq_zero_iff.mp h
      refine ⟨(x.2 1, x.2 2), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
      ext k
      · dsimp only [φ]
        by_cases hk1 : k = 1
        · subst hk1
          simp [Finsupp.single_eq_of_ne (by decide : (1 : ℕ+) ≠ 2)]
          omega
        · by_cases hk2 : k = 2
          · subst hk2
            simp [Finsupp.single_eq_of_ne (by decide : (2 : ℕ+) ≠ 1)]
            omega
          · simp [Finsupp.single_eq_of_ne hk1, Finsupp.single_eq_of_ne hk2,
              (hother k hk1 hk2).1]
      · dsimp only [φ]
        by_cases hk1 : k = 1
        · subst hk1
          simp [Finsupp.single_eq_of_ne (by decide : (1 : ℕ+) ≠ 2)]
        · by_cases hk2 : k = 2
          · subst hk2
            simp [Finsupp.single_eq_of_ne (by decide : (2 : ℕ+) ≠ 1)]
          · simp [Finsupp.single_eq_of_ne hk1, Finsupp.single_eq_of_ne hk2,
              (hother k hk1 hk2).2]
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [stTwo_def, stTwo_def]

/-- Total degree bound on $Q_{2, 0}$: $\deg_{\mathrm{tot}}(Q_{2, 0}) \le p^2 - 1$. -/
theorem totalDegree_dicksonInvariant_two_zero (p : ℕ) [Fact p.Prime] :
    (MvPolynomial.dicksonInvariant (ZMod p) 2 0).totalDegree ≤ p ^ 2 - 1 := by
  have hhom := MvPolynomial.isHomogeneous_dicksonInvariant (ZMod p) 2 0
  simpa [ZMod.card] using hhom.totalDegree_le

/-- Total degree bound on $Q_{2, 1}$: $\deg_{\mathrm{tot}}(Q_{2, 1}) \le p^2 - p$. -/
theorem totalDegree_dicksonInvariant_two_one (p : ℕ) [Fact p.Prime] :
    (MvPolynomial.dicksonInvariant (ZMod p) 2 1).totalDegree ≤ p ^ 2 - p := by
  have hhom := MvPolynomial.isHomogeneous_dicksonInvariant (ZMod p) 2 1
  simpa [ZMod.card] using hhom.totalDegree_le

/-- Stability vanishing on $Q_{2, 0}$ for $i + j \ge p^2$. -/
theorem stTwo_dicksonInvariant_zero_of_le (p : ℕ) [Fact p.Prime] {i j : ℕ}
    (hij : p ^ 2 ≤ i + j) :
    stTwo p i j (MvPolynomial.dicksonInvariant (ZMod p) 2 0) = 0 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp2 : 1 ≤ p ^ 2 := by nlinarith
  apply stTwo_eq_zero_of_totalDegree_lt
  exact lt_of_le_of_lt (totalDegree_dicksonInvariant_two_zero p) (by omega)

/-- Stability vanishing on $Q_{2, 1}$ for $i + j > p^2 - p$. -/
theorem stTwo_dicksonInvariant_one_of_lt (p : ℕ) [Fact p.Prime] {i j : ℕ}
    (hij : p ^ 2 - p < i + j) :
    stTwo p i j (MvPolynomial.dicksonInvariant (ZMod p) 2 1) = 0 := by
  apply stTwo_eq_zero_of_totalDegree_lt
  exact lt_of_le_of_lt (totalDegree_dicksonInvariant_two_one p) hij

/-- Non-vanishing of any polynomial evaluation of $(Q_{2, 0}, Q_{2, 1})$ for non-zero two-variable
polynomials $F \in \mathbb{F}_p[T_0, T_1]$. -/
theorem aeval_dicksonInvariant_two_ne_zero (p : ℕ) [Fact p.Prime]
    {F : MvPolynomial (Fin 2) (ZMod p)} (hF : F ≠ 0) :
    MvPolynomial.aeval (MvPolynomial.dicksonInvariant (ZMod p) 2) F ≠ 0 := by
  have hinj := algebraicIndependent_iff_injective_aeval.mp
    (MvPolynomial.algebraicIndependent_dicksonInvariant (ZMod p) 2)
  intro heq
  apply hF
  apply hinj
  rwa [map_zero]

/-- In particular, $Q_{2, 0} \ne 0$ and $Q_{2, 1} \ne 0$. -/
theorem dicksonInvariant_two_ne_zero (p : ℕ) [Fact p.Prime] (s : Fin 2) :
    MvPolynomial.dicksonInvariant (ZMod p) 2 s ≠ 0 := by
  have h := aeval_dicksonInvariant_two_ne_zero p (MvPolynomial.X_ne_zero s)
  simpa using h

end TwoVarSt

/-! ### 2. Two-Variable Frobenius Determinants and Lemma 2.2 Action Tables -/

section LemmaTwoTwo

private lemma polyDet_two_eq (p a b : ℕ) :
    polyDet p ![a, b] =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ (p ^ a) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)) ^ (p ^ b) -
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ (p ^ b) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)) ^ (p ^ a) := by
  rw [polyDet_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma polyDet_two_diag (p a : ℕ) :
    polyDet p ![a, a] = 0 := by
  rw [polyDet_two_eq, sub_self]

private lemma polyDet_two_swap (p a b : ℕ) :
    polyDet p ![a, b] = - polyDet p ![b, a] := by
  rw [polyDet_two_eq, polyDet_two_eq]; ring

private lemma polyDet_two_zero_one (p : ℕ) [Fact p.Prime] :
    polyDet p ![0, 1] = MvPolynomial.mooreDetPoly (ZMod p) 2 := by
  rw [← polyDet_eq_mooreDetPoly p 2]
  congr 1; ext i; fin_cases i <;> rfl

private lemma polyDet_two_zero_two (p : ℕ) [Fact p.Prime] :
    polyDet p ![0, 2] =
      MvPolynomial.dicksonInvariant (ZMod p) 2 1 * MvPolynomial.mooreDetPoly (ZMod p) 2 := by
  have h := dicksonUpperL_eq_dicksonInvariant_mul_mooreDetPoly p (n := 2) (s := 1) (by decide)
  rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl] at h
  rw [← h, dicksonUpperL_def]
  congr 1; ext i; fin_cases i <;> rfl

private lemma polyDet_two_one_two (p : ℕ) [Fact p.Prime] :
    polyDet p ![1, 2] =
      MvPolynomial.dicksonInvariant (ZMod p) 2 0 * MvPolynomial.mooreDetPoly (ZMod p) 2 := by
  have h := dicksonUpperL_eq_dicksonInvariant_mul_mooreDetPoly p (n := 2) (s := 0) (by decide)
  rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl] at h
  rw [← h, dicksonUpperL_def]
  congr 1; ext i; fin_cases i <;> rfl

private lemma X_pow_prime_pow_two_two (p : ℕ) [Fact p.Prime] (j : Fin 2) :
    (MvPolynomial.X j : MvPolynomial (Fin 2) (ZMod p)) ^ (p ^ 2) =
      MvPolynomial.dicksonInvariant (ZMod p) 2 1 *
          (MvPolynomial.X j : MvPolynomial (Fin 2) (ZMod p)) ^ p -
        MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
          (MvPolynomial.X j : MvPolynomial (Fin 2) (ZMod p)) := by
  have hev : (MvPolynomial.dicksonSubspacePoly (ZMod p) 2).eval
      (MvPolynomial.X j : MvPolynomial (Fin 2) (ZMod p)) = 0 := by
    rw [MvPolynomial.dicksonSubspacePoly_def, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (Pi.single j (1 : ZMod p)))
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.sum_eq_single j]
    · simp
    · intro l _ hne; simp [Pi.single_eq_of_ne hne]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  rw [MvPolynomial.dicksonSubspacePoly_eq_X_pow_add_sum, ZMod.card,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Fin.sum_univ_two] at hev
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Fin.val_zero, Fin.val_one, Nat.sub_zero, pow_zero, pow_one] at hev
  have hev' :
      (MvPolynomial.X j : MvPolynomial (Fin 2) (ZMod p)) ^ (p ^ 2) -
        (MvPolynomial.dicksonInvariant (ZMod p) 2 1 *
            (MvPolynomial.X j : MvPolynomial (Fin 2) (ZMod p)) ^ p -
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
            (MvPolynomial.X j : MvPolynomial (Fin 2) (ZMod p))) = 0 := by
    calc _ = (MvPolynomial.X j : MvPolynomial (Fin 2) (ZMod p)) ^ (p ^ 2) +
            ((-1) ^ 2 * MvPolynomial.dicksonInvariant (ZMod p) 2 0 * MvPolynomial.X j +
              (-1) ^ (2 - 1) * MvPolynomial.dicksonInvariant (ZMod p) 2 1 *
                MvPolynomial.X j ^ p) := by
          norm_num; ring
      _ = 0 := hev
  exact sub_eq_zero.mp hev'

private lemma frobenius_pow_zmod_mv2 (p : ℕ) [Fact p.Prime] (e : ℕ)
    (f : MvPolynomial (Fin 2) (ZMod p)) :
    (FiniteField.frobeniusAlgHom (ZMod p) (MvPolynomial (Fin 2) (ZMod p)) ^ e) f = f ^ (p ^ e) := by
  rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_zmod]

private lemma polyDet_two_add_two (p : ℕ) [Fact p.Prime] (a e : ℕ) :
    polyDet p ![a, e + 2] =
      MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ e) * polyDet p ![a, e + 1] -
        MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p ^ e) * polyDet p ![a, e] := by
  have hrel : ∀ j : Fin 2,
      (MvPolynomial.X j : MvPolynomial (Fin 2) (ZMod p)) ^ (p ^ (e + 2)) =
        MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ e) *
            (MvPolynomial.X j : MvPolynomial (Fin 2) (ZMod p)) ^ (p ^ (e + 1)) -
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p ^ e) *
            (MvPolynomial.X j : MvPolynomial (Fin 2) (ZMod p)) ^ (p ^ e) := fun j ↦ by
    have h0 := congrArg
      (FiniteField.frobeniusAlgHom (ZMod p) (MvPolynomial (Fin 2) (ZMod p)) ^ e)
      (X_pow_prime_pow_two_two p j)
    rw [map_sub, map_mul, map_mul, frobenius_pow_zmod_mv2, frobenius_pow_zmod_mv2,
      frobenius_pow_zmod_mv2, frobenius_pow_zmod_mv2, frobenius_pow_zmod_mv2] at h0
    simpa only [← pow_mul, pow_add, pow_one, mul_comm (p ^ 2), mul_comm p (p ^ e)] using h0
  rw [polyDet_two_eq, hrel 0, hrel 1, polyDet_two_eq, polyDet_two_eq]
  ring

private lemma polyDet_two_zero_three (p : ℕ) [Fact p.Prime] :
    polyDet p ![0, 3] =
      MvPolynomial.mooreDetPoly (ZMod p) 2 *
        (MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1) -
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p) := by
  rw [polyDet_two_add_two p 0 1, polyDet_two_zero_two, polyDet_two_zero_one, pow_one]; ring

private lemma polyDet_two_one_three (p : ℕ) [Fact p.Prime] :
    polyDet p ![1, 3] =
      MvPolynomial.mooreDetPoly (ZMod p) 2 *
        (MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p) := by
  rw [polyDet_two_add_two p 1 1, polyDet_two_one_two, polyDet_two_diag, mul_zero, sub_zero,
    pow_one]
  ring

private lemma polyDet_two_two_three (p : ℕ) [Fact p.Prime] :
    polyDet p ![2, 3] =
      MvPolynomial.mooreDetPoly (ZMod p) 2 *
        MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) := by
  rw [polyDet_two_add_two p 2 1, polyDet_two_diag, mul_zero, zero_sub,
    polyDet_two_swap p 2 1, polyDet_two_one_two, pow_one, pow_succ]
  ring

private lemma polyDet_two_zero_four (p : ℕ) [Fact p.Prime] :
    polyDet p ![0, 4] =
      MvPolynomial.mooreDetPoly (ZMod p) 2 *
        (MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ 2 + p + 1) -
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p *
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ 2) -
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p ^ 2) *
            MvPolynomial.dicksonInvariant (ZMod p) 2 1) := by
  rw [polyDet_two_add_two p 0 2, polyDet_two_zero_three, polyDet_two_zero_two]
  rw [show p ^ 2 + p + 1 = p ^ 2 + (p + 1) by omega, pow_add]
  ring

private lemma polyDet_two_one_four (p : ℕ) [Fact p.Prime] :
    polyDet p ![1, 4] =
      MvPolynomial.mooreDetPoly (ZMod p) 2 *
        (MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ 2 + p) -
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p ^ 2 + 1)) := by
  rw [polyDet_two_add_two p 1 2, polyDet_two_one_three, polyDet_two_one_two]
  rw [pow_add, pow_add, pow_one]
  ring

private lemma polyDet_two_two_four (p : ℕ) [Fact p.Prime] :
    polyDet p ![2, 4] =
      MvPolynomial.mooreDetPoly (ZMod p) 2 *
        (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ 2)) := by
  rw [polyDet_two_add_two p 2 2, polyDet_two_two_three, polyDet_two_diag, mul_zero, sub_zero]
  ring

private lemma polyDet_two_three_four (p : ℕ) [Fact p.Prime] :
    polyDet p ![3, 4] =
      MvPolynomial.mooreDetPoly (ZMod p) 2 *
        MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p ^ 2 + p + 1) := by
  rw [polyDet_two_add_two p 3 2, polyDet_two_diag, mul_zero, zero_sub,
    polyDet_two_swap p 3 2, polyDet_two_two_three]
  rw [show p ^ 2 + p + 1 = p ^ 2 + (p + 1) by omega, pow_add]
  ring

private noncomputable def xiTerm (p e : ℕ) (a : Fin 3) :
    MvPolynomial ℕ+ (MvPolynomial (Fin 2) (ZMod p)) :=
  match a with
  | 0 => 1
  | 1 => MvPolynomial.X 1 ^ (p ^ e)
  | 2 => MvPolynomial.X 2 ^ (p ^ e)

private noncomputable def xiExp (p e : ℕ) (a : Fin 3) : ℕ+ →₀ ℕ :=
  match a with
  | 0 => 0
  | 1 => Finsupp.single 1 (p ^ e)
  | 2 => Finsupp.single 2 (p ^ e)

private lemma xiTerm_eq_monomial (p e : ℕ) (a : Fin 3) :
    xiTerm p e a = MvPolynomial.monomial (xiExp p e a) 1 := by
  fin_cases a
  · simp [xiTerm, xiExp, MvPolynomial.monomial_zero']
  · simp [xiTerm, xiExp, MvPolynomial.X_pow_eq_monomial]
  · simp [xiTerm, xiExp, MvPolynomial.X_pow_eq_monomial]

private lemma totalMilnorPolyTrunc_two_X_pow (p : ℕ) [Fact p.Prime] (e : ℕ) (j : Fin 2) :
    totalMilnorPolyTrunc p 2 ((MvPolynomial.X j : MvPolynomial (Fin 2) (ZMod p)) ^ (p ^ e)) =
      ∑ a : Fin 3,
        MvPolynomial.C ((MvPolynomial.X j : MvPolynomial (Fin 2) (ZMod p)) ^ (p ^ (e + (a : ℕ)))) *
          xiTerm p e a := by
  rw [totalMilnorPolyTrunc_X_pow_prime_pow, Fin.sum_univ_three,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h1 : Nat.succPNat 0 = 1 := rfl
  have h2 : Nat.succPNat 1 = 2 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero, xiTerm, mul_one, h1, h2,
    show (0 : ℕ) + 1 + e = e + 1 by omega, show (1 : ℕ) + 1 + e = e + 2 by omega]
  ring

private lemma stTwo_polyDet_two (p : ℕ) [Fact p.Prime] (e₀ e₁ i j : ℕ) :
    stTwo p i j (polyDet p ![e₀, e₁]) =
      ∑ a₀ : Fin 3, ∑ a₁ : Fin 3,
        if xiExp p e₀ a₀ + xiExp p e₁ a₁ = Finsupp.single 1 i + Finsupp.single 2 j then
          polyDet p ![e₀ + (a₀ : ℕ), e₁ + (a₁ : ℕ)]
        else 0 := by
  have hN : ∀ k : ℕ+, k ∈ (Finsupp.single (1 : ℕ+) i + Finsupp.single 2 j).support →
      (k : ℕ) ≤ 2 := by
    intro k hk
    have hk' := Finsupp.support_add hk
    rcases Finset.mem_union.mp hk' with hk1 | hk2
    · have := Finsupp.support_single_subset hk1
      rw [Finset.mem_singleton] at this; subst this; decide
    · have := Finsupp.support_single_subset hk2
      rw [Finset.mem_singleton] at this; subst this; decide
  rw [stTwo_def, milnorPolyOp_eq_coeff_totalMilnorPolyTrunc p hN, polyDet_two_eq,
    map_sub, map_mul, map_mul, totalMilnorPolyTrunc_two_X_pow, totalMilnorPolyTrunc_two_X_pow,
    totalMilnorPolyTrunc_two_X_pow, totalMilnorPolyTrunc_two_X_pow]
  have hmul1 :
      (∑ a₀ : Fin 3, MvPolynomial.C (MvPolynomial.X 0 ^ (p ^ (e₀ + (a₀ : ℕ)))) * xiTerm p e₀ a₀) *
        (∑ a₁ : Fin 3, MvPolynomial.C (MvPolynomial.X 1 ^ (p ^ (e₁ + (a₁ : ℕ)))) * xiTerm p e₁ a₁) =
      ∑ a₀ : Fin 3, ∑ a₁ : Fin 3,
        MvPolynomial.C (MvPolynomial.X 0 ^ (p ^ (e₀ + (a₀ : ℕ))) *
          MvPolynomial.X 1 ^ (p ^ (e₁ + (a₁ : ℕ)))) *
          (xiTerm p e₀ a₀ * xiTerm p e₁ a₁) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [MvPolynomial.C_mul]; ring
  have hmul2 :
      (∑ a₁ : Fin 3, MvPolynomial.C (MvPolynomial.X 0 ^ (p ^ (e₁ + (a₁ : ℕ)))) * xiTerm p e₁ a₁) *
        (∑ a₀ : Fin 3, MvPolynomial.C (MvPolynomial.X 1 ^ (p ^ (e₀ + (a₀ : ℕ)))) * xiTerm p e₀ a₀) =
      ∑ a₀ : Fin 3, ∑ a₁ : Fin 3,
        MvPolynomial.C (MvPolynomial.X 0 ^ (p ^ (e₁ + (a₁ : ℕ))) *
          MvPolynomial.X 1 ^ (p ^ (e₀ + (a₀ : ℕ)))) *
          (xiTerm p e₀ a₀ * xiTerm p e₁ a₁) := by
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [MvPolynomial.C_mul]; ring
  rw [hmul1, hmul2, ← Finset.sum_sub_distrib]
  have hdiff :
      (∑ a₀ : Fin 3,
        ((∑ a₁ : Fin 3, MvPolynomial.C (MvPolynomial.X 0 ^ (p ^ (e₀ + (a₀ : ℕ))) *
            MvPolynomial.X 1 ^ (p ^ (e₁ + (a₁ : ℕ)))) *
            (xiTerm p e₀ a₀ * xiTerm p e₁ a₁)) -
          ∑ a₁ : Fin 3, MvPolynomial.C (MvPolynomial.X 0 ^ (p ^ (e₁ + (a₁ : ℕ))) *
            MvPolynomial.X 1 ^ (p ^ (e₀ + (a₀ : ℕ)))) *
            (xiTerm p e₀ a₀ * xiTerm p e₁ a₁))) =
      ∑ a₀ : Fin 3, ∑ a₁ : Fin 3,
        MvPolynomial.monomial (xiExp p e₀ a₀ + xiExp p e₁ a₁)
          (polyDet p ![e₀ + (a₀ : ℕ), e₁ + (a₁ : ℕ)]) := by
    refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [← sub_mul, ← MvPolynomial.C_sub, ← polyDet_two_eq, xiTerm_eq_monomial, xiTerm_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, ← MvPolynomial.smul_eq_C_mul,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hdiff, ← MvPolynomial.lcoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]

private lemma xiExp_add_eq_zero_add (p : ℕ) (a₀ a₁ : Fin 3) (e₀ e₁ : ℕ) :
    xiExp p e₀ a₀ + xiExp p e₁ a₁ =
      Finsupp.single 1 ((if a₀ = 1 then p ^ e₀ else 0) + (if a₁ = 1 then p ^ e₁ else 0)) +
        Finsupp.single 2 ((if a₀ = 2 then p ^ e₀ else 0) + (if a₁ = 2 then p ^ e₁ else 0)) := by
  fin_cases a₀ <;> fin_cases a₁ <;>
    simp [xiExp, add_comm, Finsupp.single_add]

private lemma stTwo_polyDet_two_cases (p : ℕ) [Fact p.Prime] (e₀ e₁ i j : ℕ) :
    stTwo p i j (polyDet p ![e₀, e₁]) =
      (if i = 0 ∧ j = 0 then polyDet p ![e₀, e₁] else 0) +
      (if i = p ^ e₁ ∧ j = 0 then polyDet p ![e₀, e₁ + 1] else 0) +
      (if i = 0 ∧ j = p ^ e₁ then polyDet p ![e₀, e₁ + 2] else 0) +
      (if i = p ^ e₀ ∧ j = 0 then polyDet p ![e₀ + 1, e₁] else 0) +
      (if i = p ^ e₀ + p ^ e₁ ∧ j = 0 then polyDet p ![e₀ + 1, e₁ + 1] else 0) +
      (if i = p ^ e₀ ∧ j = p ^ e₁ then polyDet p ![e₀ + 1, e₁ + 2] else 0) +
      (if i = 0 ∧ j = p ^ e₀ then polyDet p ![e₀ + 2, e₁] else 0) +
      (if i = p ^ e₁ ∧ j = p ^ e₀ then polyDet p ![e₀ + 2, e₁ + 1] else 0) +
      (if i = 0 ∧ j = p ^ e₀ + p ^ e₁ then polyDet p ![e₀ + 2, e₁ + 2] else 0) := by
  rw [stTwo_polyDet_two, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, xiExp_add_eq_zero_add, single_one_add_two_eq_iff,
    Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [h01, h02, h12, h21, ↓reduceIte, add_zero, zero_add, add_assoc]

private lemma sum7_ite_eq_nested {β : Type*} [AddCommMonoid β]
    {p₁ p₂ p₃ p₄ p₅ p₆ p₇ : Prop}
    [Decidable p₁] [Decidable p₂] [Decidable p₃] [Decidable p₄]
    [Decidable p₅] [Decidable p₆] [Decidable p₇]
    (v₁ v₂ v₃ v₄ v₅ v₆ v₇ : β)
    (h12 : p₁ → ¬p₂) (h13 : p₁ → ¬p₃) (h14 : p₁ → ¬p₄) (h15 : p₁ → ¬p₅)
    (h16 : p₁ → ¬p₆) (h17 : p₁ → ¬p₇)
    (h23 : p₂ → ¬p₃) (h24 : p₂ → ¬p₄) (h25 : p₂ → ¬p₅) (h26 : p₂ → ¬p₆) (h27 : p₂ → ¬p₇)
    (h34 : p₃ → ¬p₄) (h35 : p₃ → ¬p₅) (h36 : p₃ → ¬p₆) (h37 : p₃ → ¬p₇)
    (h45 : p₄ → ¬p₅) (h46 : p₄ → ¬p₆) (h47 : p₄ → ¬p₇)
    (h56 : p₅ → ¬p₆) (h57 : p₅ → ¬p₇) (h67 : p₆ → ¬p₇) :
    (if p₁ then v₁ else 0) + (if p₂ then v₂ else 0) + (if p₃ then v₃ else 0) +
      (if p₄ then v₄ else 0) + (if p₅ then v₅ else 0) + (if p₆ then v₆ else 0) +
      (if p₇ then v₇ else 0) =
    if p₁ then v₁ else if p₂ then v₂ else if p₃ then v₃ else if p₄ then v₄
    else if p₅ then v₅ else if p₆ then v₆ else if p₇ then v₇ else 0 := by
  by_cases h1 : p₁
  · simp [h1, h12 h1, h13 h1, h14 h1, h15 h1, h16 h1, h17 h1]
  · by_cases h2 : p₂
    · simp [h1, h2, h23 h2, h24 h2, h25 h2, h26 h2, h27 h2]
    · by_cases h3 : p₃
      · simp [h1, h2, h3, h34 h3, h35 h3, h36 h3, h37 h3]
      · by_cases h4 : p₄
        · simp [h1, h2, h3, h4, h45 h4, h46 h4, h47 h4]
        · by_cases h5 : p₅
          · simp [h1, h2, h3, h4, h5, h56 h5, h57 h5]
          · by_cases h6 : p₆
            · simp [h1, h2, h3, h4, h5, h6, h67 h6]
            · by_cases h7 : p₇ <;> simp [h1, h2, h3, h4, h5, h6, h7]

private lemma sum8_ite_eq_nested {β : Type*} [AddCommMonoid β]
    {p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ : Prop}
    [Decidable p₁] [Decidable p₂] [Decidable p₃] [Decidable p₄]
    [Decidable p₅] [Decidable p₆] [Decidable p₇] [Decidable p₈]
    (v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : β)
    (h1 : p₁ → ¬p₂ ∧ ¬p₃ ∧ ¬p₄ ∧ ¬p₅ ∧ ¬p₆ ∧ ¬p₇ ∧ ¬p₈)
    (h2 : p₂ → ¬p₃ ∧ ¬p₄ ∧ ¬p₅ ∧ ¬p₆ ∧ ¬p₇ ∧ ¬p₈)
    (h3 : p₃ → ¬p₄ ∧ ¬p₅ ∧ ¬p₆ ∧ ¬p₇ ∧ ¬p₈)
    (h4 : p₄ → ¬p₅ ∧ ¬p₆ ∧ ¬p₇ ∧ ¬p₈)
    (h5 : p₅ → ¬p₆ ∧ ¬p₇ ∧ ¬p₈)
    (h6 : p₆ → ¬p₇ ∧ ¬p₈)
    (h7 : p₇ → ¬p₈) :
    (if p₁ then v₁ else 0) + (if p₂ then v₂ else 0) + (if p₃ then v₃ else 0) +
      (if p₄ then v₄ else 0) + (if p₅ then v₅ else 0) + (if p₆ then v₆ else 0) +
      (if p₇ then v₇ else 0) + (if p₈ then v₈ else 0) =
    if p₁ then v₁ else if p₂ then v₂ else if p₃ then v₃ else if p₄ then v₄
    else if p₅ then v₅ else if p₆ then v₆ else if p₇ then v₇ else if p₈ then v₈ else 0 := by
  by_cases hp1 : p₁
  · obtain ⟨a, b, c, d, e, f, g⟩ := h1 hp1
    simp [hp1, a, b, c, d, e, f, g]
  · rw [ite_eq_right hp1, zero_add, ite_eq_right hp1]
    exact sum7_ite_eq_nested v₂ v₃ v₄ v₅ v₆ v₇ v₈
      (fun x ↦ (h2 x).1) (fun x ↦ (h2 x).2.1) (fun x ↦ (h2 x).2.2.1)
      (fun x ↦ (h2 x).2.2.2.1) (fun x ↦ (h2 x).2.2.2.2.1) (fun x ↦ (h2 x).2.2.2.2.2)
      (fun x ↦ (h3 x).1) (fun x ↦ (h3 x).2.1) (fun x ↦ (h3 x).2.2.1)
      (fun x ↦ (h3 x).2.2.2.1) (fun x ↦ (h3 x).2.2.2.2)
      (fun x ↦ (h4 x).1) (fun x ↦ (h4 x).2.1) (fun x ↦ (h4 x).2.2.1) (fun x ↦ (h4 x).2.2.2)
      (fun x ↦ (h5 x).1) (fun x ↦ (h5 x).2.1) (fun x ↦ (h5 x).2.2)
      (fun x ↦ (h6 x).1) (fun x ↦ (h6 x).2) h7

/-- First table of Lemma 2.2 (Sum [20]): complete action of $\mathrm{St}^{(i, j)}$ on
$L_2 = \mathrm{mooreDetPoly}\ (\mathrm{ZMod}\ p)\ 2$. -/
theorem stTwo_mooreDetPoly (p : ℕ) [Fact p.Prime] (i j : ℕ) :
    stTwo p i j (MvPolynomial.mooreDetPoly (ZMod p) 2) =
      if i = 0 ∧ j = 0 then MvPolynomial.mooreDetPoly (ZMod p) 2
      else if i = 0 ∧ j = 1 then
        - MvPolynomial.mooreDetPoly (ZMod p) 2 * MvPolynomial.dicksonInvariant (ZMod p) 2 0
      else if i = 0 ∧ j = p then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          (MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1) -
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p)
      else if i = 0 ∧ j = p + 1 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1)
      else if i = 1 ∧ j = p then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p
      else if i = p ∧ j = 0 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 * MvPolynomial.dicksonInvariant (ZMod p) 2 1
      else if i = p + 1 ∧ j = 0 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 * MvPolynomial.dicksonInvariant (ZMod p) 2 0
      else 0 := by
  have hp := (Fact.out : p.Prime).two_le
  rw [← polyDet_two_zero_one p, stTwo_polyDet_two_cases]
  simp only [pow_zero, pow_one, zero_add]
  norm_num only
  rw [polyDet_two_diag, polyDet_two_diag, ite_self, ite_self]
  rw [polyDet_two_zero_one, polyDet_two_zero_two, polyDet_two_zero_three, polyDet_two_one_two,
    polyDet_two_one_three, polyDet_two_swap p 2 1, polyDet_two_one_two, polyDet_two_two_three]
  rw [show (if i = 0 ∧ j = 0 then MvPolynomial.mooreDetPoly (ZMod p) 2 else 0) +
      (if i = p ∧ j = 0 then
        MvPolynomial.dicksonInvariant (ZMod p) 2 1 * MvPolynomial.mooreDetPoly (ZMod p) 2
       else 0) +
      (if i = 0 ∧ j = p then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          (MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1) -
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p)
       else 0) +
      (0 : MvPolynomial (Fin 2) (ZMod p)) +
      (if i = 1 + p ∧ j = 0 then
        MvPolynomial.dicksonInvariant (ZMod p) 2 0 * MvPolynomial.mooreDetPoly (ZMod p) 2
       else 0) +
      (if i = 1 ∧ j = p then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          (MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p)
       else 0) +
      (if i = 0 ∧ j = 1 then
        -(MvPolynomial.dicksonInvariant (ZMod p) 2 0 * MvPolynomial.mooreDetPoly (ZMod p) 2)
       else 0) +
      (0 : MvPolynomial (Fin 2) (ZMod p)) +
      (if i = 0 ∧ j = 1 + p then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1)
       else 0) =
      (if i = 0 ∧ j = 0 then MvPolynomial.mooreDetPoly (ZMod p) 2 else 0) +
      (if i = 0 ∧ j = 1 then
        -MvPolynomial.mooreDetPoly (ZMod p) 2 * MvPolynomial.dicksonInvariant (ZMod p) 2 0
       else 0) +
      (if i = 0 ∧ j = p then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          (MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1) -
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p)
       else 0) +
      (if i = 0 ∧ j = p + 1 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1)
       else 0) +
      (if i = 1 ∧ j = p then
        MvPolynomial.mooreDetPoly (ZMod p) 2 * MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p
       else 0) +
      (if i = p ∧ j = 0 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 * MvPolynomial.dicksonInvariant (ZMod p) 2 1
       else 0) +
      (if i = p + 1 ∧ j = 0 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 * MvPolynomial.dicksonInvariant (ZMod p) 2 0
       else 0) by
    simp only [add_zero, add_comm 1 p, mul_comm, mul_assoc, neg_mul]; ac_rfl]
  exact sum7_ite_eq_nested _ _ _ _ _ _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-- Second table of Lemma 2.2 (Sum [20]): complete action of $\mathrm{St}^{(i, j)}$ on
$L_{2, 0} = [1, 2]$. -/
theorem stTwo_dicksonUpperL_zero (p : ℕ) [Fact p.Prime] (i j : ℕ) :
    stTwo p i j (dicksonUpperL p 2 0) =
      if i = 0 ∧ j = 0 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 * MvPolynomial.dicksonInvariant (ZMod p) 2 0
      else if i = 0 ∧ j = p then
        - MvPolynomial.mooreDetPoly (ZMod p) 2 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1)
      else if i = 0 ∧ j = p ^ 2 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          (MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
              MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ 2 + p) -
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p ^ 2 + 1))
      else if i = 0 ∧ j = p ^ 2 + p then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p ^ 2 + p + 1)
      else if i = p ∧ j = p ^ 2 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ 2)
      else if i = p ^ 2 ∧ j = 0 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p
      else if i = p ^ 2 + p ∧ j = 0 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1)
      else 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have hp2 : p < p ^ 2 := by nlinarith
  have hL : dicksonUpperL p 2 0 = polyDet p ![1, 2] := by
    rw [dicksonUpperL_def]; congr 1; ext k; fin_cases k <;> rfl
  rw [hL, stTwo_polyDet_two_cases]
  simp only [pow_one]
  norm_num only
  rw [polyDet_two_diag, polyDet_two_diag, polyDet_two_one_two, polyDet_two_one_three,
    polyDet_two_one_four, polyDet_two_two_three, polyDet_two_two_four,
    polyDet_two_swap p 3 2, polyDet_two_two_three, polyDet_two_three_four]
  rw [show (if i = 0 ∧ j = 0 then
        MvPolynomial.dicksonInvariant (ZMod p) 2 0 * MvPolynomial.mooreDetPoly (ZMod p) 2 else 0) +
      (if i = p ^ 2 ∧ j = 0 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 * (MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p) else 0) +
      (if i = 0 ∧ j = p ^ 2 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 * (MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ 2 + p) -
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p ^ 2 + 1)) else 0) +
      (if i = p ∧ j = 0 then (0 : MvPolynomial (Fin 2) (ZMod p)) else 0) +
      (if i = p + p ^ 2 ∧ j = 0 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 * MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1)
       else 0) +
      (if i = p ∧ j = p ^ 2 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) *
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p ^ 2) else 0) +
      (if i = 0 ∧ j = p then
        -(MvPolynomial.mooreDetPoly (ZMod p) 2 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1)) else 0) +
      (if i = p ^ 2 ∧ j = p then (0 : MvPolynomial (Fin 2) (ZMod p)) else 0) +
      (if i = 0 ∧ j = p + p ^ 2 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p ^ 2 + p + 1) else 0) =
      (if i = 0 ∧ j = 0 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 * MvPolynomial.dicksonInvariant (ZMod p) 2 0
       else 0) +
      (if i = 0 ∧ j = p then
        -MvPolynomial.mooreDetPoly (ZMod p) 2 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1)
       else 0) +
      (if i = 0 ∧ j = p ^ 2 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          (MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
              MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ 2 + p) -
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p ^ 2 + 1))
       else 0) +
      (if i = 0 ∧ j = p ^ 2 + p then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p ^ 2 + p + 1)
       else 0) +
      (if i = p ∧ j = p ^ 2 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p ^ 2
       else 0) +
      (if i = p ^ 2 ∧ j = 0 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p
       else 0) +
      (if i = p ^ 2 + p ∧ j = 0 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1)
       else 0) by
    simp only [ite_self, add_zero, add_comm p (p ^ 2), mul_comm, mul_assoc, neg_mul]; ac_rfl]
  exact sum7_ite_eq_nested _ _ _ _ _ _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-- Third table of Lemma 2.2 (Sum [20]): complete action of $\mathrm{St}^{(i, j)}$ on
$L_{2, 1} = [0, 2]$. -/
theorem stTwo_dicksonUpperL_one (p : ℕ) [Fact p.Prime] (i j : ℕ) :
    stTwo p i j (dicksonUpperL p 2 1) =
      if i = 0 ∧ j = 0 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 * MvPolynomial.dicksonInvariant (ZMod p) 2 1
      else if i = 0 ∧ j = p ^ 2 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          (MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ 2 + p + 1) -
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p *
              MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ 2) -
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p ^ 2) *
              MvPolynomial.dicksonInvariant (ZMod p) 2 1)
      else if i = 0 ∧ j = p ^ 2 + 1 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ 2)
      else if i = 1 ∧ j = 0 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 * MvPolynomial.dicksonInvariant (ZMod p) 2 0
      else if i = 1 ∧ j = p ^ 2 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          (MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
              MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ 2 + p) -
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p ^ 2 + 1))
      else if i = p ^ 2 ∧ j = 0 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          (MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1) -
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p)
      else if i = p ^ 2 ∧ j = 1 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1)
      else if i = p ^ 2 + 1 ∧ j = 0 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p
      else 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have hp2 : 1 < p ^ 2 := by nlinarith
  have hL : dicksonUpperL p 2 1 = polyDet p ![0, 2] := by
    rw [dicksonUpperL_def]; congr 1; ext k; fin_cases k <;> rfl
  rw [hL, stTwo_polyDet_two_cases]
  simp only [pow_zero]
  norm_num only
  rw [polyDet_two_diag, polyDet_two_zero_two, polyDet_two_zero_three, polyDet_two_zero_four,
    polyDet_two_one_two, polyDet_two_one_three, polyDet_two_one_four,
    polyDet_two_two_three, polyDet_two_two_four]
  rw [show (if i = 0 ∧ j = 0 then
        MvPolynomial.dicksonInvariant (ZMod p) 2 1 * MvPolynomial.mooreDetPoly (ZMod p) 2 else 0) +
      (if i = p ^ 2 ∧ j = 0 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          (MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1) -
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p) else 0) +
      (if i = 0 ∧ j = p ^ 2 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          (MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ 2 + p + 1) -
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p *
              MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p ^ 2 -
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p ^ 2 *
              MvPolynomial.dicksonInvariant (ZMod p) 2 1) else 0) +
      (if i = 1 ∧ j = 0 then
        MvPolynomial.dicksonInvariant (ZMod p) 2 0 * MvPolynomial.mooreDetPoly (ZMod p) 2 else 0) +
      (if i = 1 + p ^ 2 ∧ j = 0 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 * (MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p) else 0) +
      (if i = 1 ∧ j = p ^ 2 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 * (MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ 2 + p) -
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p ^ 2 + 1)) else 0) +
      (if i = 0 ∧ j = 1 then (0 : MvPolynomial (Fin 2) (ZMod p)) else 0) +
      (if i = p ^ 2 ∧ j = 1 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) else 0) +
      (if i = 0 ∧ j = 1 + p ^ 2 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) *
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p ^ 2) else 0) =
      (if i = 0 ∧ j = 0 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 * MvPolynomial.dicksonInvariant (ZMod p) 2 1
       else 0) +
      (if i = 0 ∧ j = p ^ 2 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          (MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ 2 + p + 1) -
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p *
              MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p ^ 2 -
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p ^ 2 *
              MvPolynomial.dicksonInvariant (ZMod p) 2 1)
       else 0) +
      (if i = 0 ∧ j = p ^ 2 + 1 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p ^ 2
       else 0) +
      (if i = 1 ∧ j = 0 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 * MvPolynomial.dicksonInvariant (ZMod p) 2 0
       else 0) +
      (if i = 1 ∧ j = p ^ 2 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          (MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
              MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ 2 + p) -
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p ^ 2 + 1))
       else 0) +
      (if i = p ^ 2 ∧ j = 0 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          (MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1) -
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p)
       else 0) +
      (if i = p ^ 2 ∧ j = 1 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1)
       else 0) +
      (if i = p ^ 2 + 1 ∧ j = 0 then
        MvPolynomial.mooreDetPoly (ZMod p) 2 * MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p
       else 0) by
    simp only [ite_self, add_zero, add_comm 1 (p ^ 2), mul_comm, mul_assoc]; ac_rfl]
  exact sum8_ite_eq_nested _ _ _ _ _ _ _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end LemmaTwoTwo

/-! ### 3. Cartan Inversion Recurrences for $Q_{2, 0}$ and $Q_{2, 1}$ -/

section CartanRecurrence

/-- Evaluating $\mathrm{St}^{(0, 0)}(Q_{2, s}) = Q_{2, s}$ for $s \in \{0, 1\}$. -/
theorem stTwo_dicksonInvariant_zero_zero (p : ℕ) [Fact p.Prime] (s : Fin 2) :
    stTwo p 0 0 (MvPolynomial.dicksonInvariant (ZMod p) 2 s) =
      MvPolynomial.dicksonInvariant (ZMod p) 2 s :=
  stTwo_zero_zero p _

private lemma ite_zero_factor {R : Type*} [MulZeroClass R] (P : Prop) [Decidable P] (L X Y : R)
    (h : Y = L * X) : (if P then Y else 0) = L * (if P then X else 0) := by
  by_cases hp : P <;> simp [hp, h]

private lemma stTwo_mul_mooreDetPoly_eq (p : ℕ) [Fact p.Prime] (i j : ℕ)
    (q : MvPolynomial (Fin 2) (ZMod p)) :
    stTwo p i j (q * MvPolynomial.mooreDetPoly (ZMod p) 2) =
      MvPolynomial.mooreDetPoly (ZMod p) 2 *
        (stTwo p i j q -
          (if 1 ≤ j then MvPolynomial.dicksonInvariant (ZMod p) 2 0 * stTwo p i (j - 1) q
           else 0) +
          (if p ≤ j then
            (MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1) -
              MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p) * stTwo p i (j - p) q
           else 0) +
          (if p + 1 ≤ j then
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) * stTwo p i (j - (p + 1)) q
           else 0) +
          (if 1 ≤ i ∧ p ≤ j then
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
              MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p * stTwo p (i - 1) (j - p) q
           else 0) +
          (if p ≤ i then MvPolynomial.dicksonInvariant (ZMod p) 2 1 * stTwo p (i - p) j q
           else 0) +
          (if p + 1 ≤ i then MvPolynomial.dicksonInvariant (ZMod p) 2 0 * stTwo p (i - (p + 1)) j q
           else 0)) := by
  classical
  have hp := (Fact.out : p.Prime).two_le
  rw [stTwo_mul]
  let T : Finset (ℕ × ℕ) := Finset.range (i + 1) ×ˢ Finset.range (j + 1)
  let S₀ : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (0, p), (0, p + 1), (1, p), (p, 0), (p + 1, 0)}
  have hzero : ∀ ab ∈ T, ab ∉ S₀ →
      stTwo p (i - ab.1) (j - ab.2) q *
        stTwo p ab.1 ab.2 (MvPolynomial.mooreDetPoly (ZMod p) 2) = 0 := by
    intro ⟨a, b⟩ _ hnot
    have ha00 : ¬ (a = 0 ∧ b = 0) := fun h ↦ hnot (by simp [S₀, h.1, h.2])
    have ha01 : ¬ (a = 0 ∧ b = 1) := fun h ↦ hnot (by simp [S₀, h.1, h.2])
    have ha0p : ¬ (a = 0 ∧ b = p) := fun h ↦ hnot (by simp [S₀, h.1, h.2])
    have ha0p1 : ¬ (a = 0 ∧ b = p + 1) := fun h ↦ hnot (by simp [S₀, h.1, h.2])
    have ha1p : ¬ (a = 1 ∧ b = p) := fun h ↦ hnot (by simp [S₀, h.1, h.2])
    have hap0 : ¬ (a = p ∧ b = 0) := fun h ↦ hnot (by simp [S₀, h.1, h.2])
    have hap10 : ¬ (a = p + 1 ∧ b = 0) := fun h ↦ hnot (by simp [S₀, h.1, h.2])
    rw [stTwo_mooreDetPoly]
    simp [ha00, ha01, ha0p, ha0p1, ha1p, hap0, hap10]
  have hsum_eq :
      (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        stTwo p (i - a) (j - b) q * stTwo p a b (MvPolynomial.mooreDetPoly (ZMod p) 2)) =
        ∑ ab ∈ S₀, if ab ∈ T then
          stTwo p (i - ab.1) (j - ab.2) q *
            stTwo p ab.1 ab.2 (MvPolynomial.mooreDetPoly (ZMod p) 2) else 0 := by
    rw [← Finset.sum_product (f := fun ab : ℕ × ℕ ↦
      stTwo p (i - ab.1) (j - ab.2) q * stTwo p ab.1 ab.2 (MvPolynomial.mooreDetPoly (ZMod p) 2))]
    rw [← Finset.sum_filter_add_sum_filter_not T (· ∈ S₀)]
    have hrest : (∑ ab ∈ T.filter (· ∉ S₀),
        stTwo p (i - ab.1) (j - ab.2) q *
          stTwo p ab.1 ab.2 (MvPolynomial.mooreDetPoly (ZMod p) 2)) = 0 :=
      Finset.sum_eq_zero fun ab hab ↦
        hzero ab (Finset.mem_filter.mp hab).1 (Finset.mem_filter.mp hab).2
    rw [hrest, add_zero, Finset.sum_filter, Finset.sum_ite_mem, Finset.inter_comm,
      ← Finset.sum_ite_mem]
  rw [hsum_eq]
  have hmem : ∀ a b, (a, b) ∈ T ↔ a ≤ i ∧ b ≤ j := fun a b ↦ by
    simp only [T, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  have h00_mem : ((0 : ℕ), (0 : ℕ)) ∉ ({(0, 1), (0, p), (0, p + 1), (1, p), (p, 0),
      (p + 1, 0)} : Finset (ℕ × ℕ)) := by simp; omega
  have h01_mem : ((0 : ℕ), (1 : ℕ)) ∉ ({(0, p), (0, p + 1), (1, p), (p, 0),
      (p + 1, 0)} : Finset (ℕ × ℕ)) := by simp; omega
  have h0p_mem : ((0 : ℕ), p) ∉ ({(0, p + 1), (1, p), (p, 0),
      (p + 1, 0)} : Finset (ℕ × ℕ)) := by simp; omega
  have h0p1_mem : ((0 : ℕ), p + 1) ∉ ({(1, p), (p, 0),
      (p + 1, 0)} : Finset (ℕ × ℕ)) := by simp
  have h1p_mem : ((1 : ℕ), p) ∉ ({(p, 0), (p + 1, 0)} : Finset (ℕ × ℕ)) := by simp; omega
  have hp0_mem : (p, (0 : ℕ)) ∉ ({(p + 1, 0)} : Finset (ℕ × ℕ)) := by simp
  dsimp only [S₀]
  rw [Finset.sum_insert h00_mem, Finset.sum_insert h01_mem, Finset.sum_insert h0p_mem,
    Finset.sum_insert h0p1_mem, Finset.sum_insert h1p_mem, Finset.sum_insert hp0_mem,
    Finset.sum_singleton]
  simp only [hmem, Nat.zero_le, true_and, and_true, ite_true, Nat.sub_zero]
  have hL00 : stTwo p 0 0 (MvPolynomial.mooreDetPoly (ZMod p) 2) =
      MvPolynomial.mooreDetPoly (ZMod p) 2 := stTwo_zero_zero p _
  have hL01 : stTwo p 0 1 (MvPolynomial.mooreDetPoly (ZMod p) 2) =
      - MvPolynomial.mooreDetPoly (ZMod p) 2 * MvPolynomial.dicksonInvariant (ZMod p) 2 0 := by
    rw [stTwo_mooreDetPoly, ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩]
  have hL0p : stTwo p 0 p (MvPolynomial.mooreDetPoly (ZMod p) 2) =
      MvPolynomial.mooreDetPoly (ZMod p) 2 *
        (MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1) -
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p) := by
    rw [stTwo_mooreDetPoly, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left ⟨rfl, rfl⟩]
  have hL0p1 : stTwo p 0 (p + 1) (MvPolynomial.mooreDetPoly (ZMod p) 2) =
      MvPolynomial.mooreDetPoly (ZMod p) 2 *
        MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) := by
    rw [stTwo_mooreDetPoly, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩]
  have hL1p : stTwo p 1 p (MvPolynomial.mooreDetPoly (ZMod p) 2) =
      MvPolynomial.mooreDetPoly (ZMod p) 2 *
        MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
        MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p := by
    rw [stTwo_mooreDetPoly, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩]
  have hLp0 : stTwo p p 0 (MvPolynomial.mooreDetPoly (ZMod p) 2) =
      MvPolynomial.mooreDetPoly (ZMod p) 2 * MvPolynomial.dicksonInvariant (ZMod p) 2 1 := by
    rw [stTwo_mooreDetPoly, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left ⟨rfl, rfl⟩]
  have hLp10 : stTwo p (p + 1) 0 (MvPolynomial.mooreDetPoly (ZMod p) 2) =
      MvPolynomial.mooreDetPoly (ZMod p) 2 * MvPolynomial.dicksonInvariant (ZMod p) 2 0 := by
    rw [stTwo_mooreDetPoly, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩]
  rw [hL00, hL01, hL0p, hL0p1, hL1p, hLp0, hLp10]
  let L2 := MvPolynomial.mooreDetPoly (ZMod p) 2
  let Q0 := MvPolynomial.dicksonInvariant (ZMod p) 2 0
  let Q1 := MvPolynomial.dicksonInvariant (ZMod p) 2 1
  conv_lhs =>
    rw [ite_zero_factor (1 ≤ j) L2 (-(Q0 * stTwo p i (j - 1) q)) _ (by ring),
      ite_zero_factor (p ≤ j) L2 ((Q1 ^ (p + 1) - Q0 ^ p) * stTwo p i (j - p) q) _ (by ring),
      ite_zero_factor (p + 1 ≤ j) L2 (Q0 ^ (p + 1) * stTwo p i (j - (p + 1)) q) _ (by ring),
      ite_zero_factor (1 ≤ i ∧ p ≤ j) L2
        (Q0 * Q1 ^ p * stTwo p (i - 1) (j - p) q) _ (by ring),
      ite_zero_factor (p ≤ i) L2 (Q1 * stTwo p (i - p) j q) _ (by ring),
      ite_zero_factor (p + 1 ≤ i) L2 (Q0 * stTwo p (i - (p + 1)) j q) _ (by ring)]
  rw [show (if 1 ≤ j then -(Q0 * stTwo p i (j - 1) q) else 0) =
      -(if 1 ≤ j then Q0 * stTwo p i (j - 1) q else 0) by by_cases h : 1 ≤ j <;> simp [h]]
  ring

/-- Cartan inversion recurrence for $\mathrm{St}^{(i, j)} Q_{2, 0}$ for all $(i, j) \ne (0, 0)$. -/
theorem stTwo_dicksonInvariant_zero_recurrence (p : ℕ) [Fact p.Prime] {i j : ℕ}
    (hij : i ≠ 0 ∨ j ≠ 0) :
    stTwo p i j (MvPolynomial.dicksonInvariant (ZMod p) 2 0) =
      (if 1 ≤ j then MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
          stTwo p i (j - 1) (MvPolynomial.dicksonInvariant (ZMod p) 2 0) else 0) +
        (if p ≤ j then
          (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) *
            stTwo p i (j - p) (MvPolynomial.dicksonInvariant (ZMod p) 2 0) else 0) -
        (if p + 1 ≤ j then MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) *
          stTwo p i (j - (p + 1)) (MvPolynomial.dicksonInvariant (ZMod p) 2 0) else 0) -
        (if 1 ≤ i ∧ p ≤ j then
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p *
            stTwo p (i - 1) (j - p) (MvPolynomial.dicksonInvariant (ZMod p) 2 0) else 0) -
        (if p ≤ i then MvPolynomial.dicksonInvariant (ZMod p) 2 1 *
          stTwo p (i - p) j (MvPolynomial.dicksonInvariant (ZMod p) 2 0) else 0) -
        (if p + 1 ≤ i then MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
          stTwo p (i - (p + 1)) j (MvPolynomial.dicksonInvariant (ZMod p) 2 0) else 0) +
        (if i = 0 ∧ j = p then - MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1)
         else if i = 0 ∧ j = p ^ 2 then
           MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
               MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ 2 + p) -
             MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p ^ 2 + 1)
         else if i = 0 ∧ j = p ^ 2 + p then
           MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p ^ 2 + p + 1)
         else if i = p ∧ j = p ^ 2 then
           MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) *
             MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ 2)
         else if i = p ^ 2 ∧ j = 0 then
           MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
             MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p
         else if i = p ^ 2 + p ∧ j = 0 then
           MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1)
         else 0) := by
  have hrel := congrArg (stTwo p i j)
    (dicksonUpperL_eq_dicksonInvariant_mul_mooreDetPoly p (n := 2) (s := 0) (by decide))
  rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl] at hrel
  rw [stTwo_mul_mooreDetPoly_eq, stTwo_dicksonUpperL_zero] at hrel
  have h00 : ¬ (i = 0 ∧ j = 0) := by rintro ⟨rfl, rfl⟩; simp at hij
  rw [ite_eq_right h00] at hrel
  let Q0 := MvPolynomial.dicksonInvariant (ZMod p) 2 0
  let Q1 := MvPolynomial.dicksonInvariant (ZMod p) 2 1
  let L2 := MvPolynomial.mooreDetPoly (ZMod p) 2
  let tail :=
    if i = 0 ∧ j = p then - Q0 ^ (p + 1)
    else if i = 0 ∧ j = p ^ 2 then Q0 * Q1 ^ (p ^ 2 + p) - Q0 ^ (p ^ 2 + 1)
    else if i = 0 ∧ j = p ^ 2 + p then Q0 ^ (p ^ 2 + p + 1)
    else if i = p ∧ j = p ^ 2 then Q0 ^ (p + 1) * Q1 ^ (p ^ 2)
    else if i = p ^ 2 ∧ j = 0 then Q0 * Q1 ^ p
    else if i = p ^ 2 + p ∧ j = 0 then Q0 ^ (p + 1)
    else 0
  have hsplit :
      (if i = 0 ∧ j = p then -L2 * Q0 ^ (p + 1)
       else if i = 0 ∧ j = p ^ 2 then L2 * (Q0 * Q1 ^ (p ^ 2 + p) - Q0 ^ (p ^ 2 + 1))
       else if i = 0 ∧ j = p ^ 2 + p then L2 * Q0 ^ (p ^ 2 + p + 1)
       else if i = p ∧ j = p ^ 2 then L2 * Q0 ^ (p + 1) * Q1 ^ (p ^ 2)
       else if i = p ^ 2 ∧ j = 0 then L2 * Q0 * Q1 ^ p
       else if i = p ^ 2 + p ∧ j = 0 then L2 * Q0 ^ (p + 1)
       else 0) = L2 * tail := by
    dsimp only [tail]
    split_ifs <;> ring
  change _ = L2 * _ at hrel
  rw [hsplit] at hrel
  have hfactor : L2 * (stTwo p i j Q0 - (
      (if 1 ≤ j then Q0 * stTwo p i (j - 1) Q0 else 0) +
        (if p ≤ j then (Q0 ^ p - Q1 ^ (p + 1)) * stTwo p i (j - p) Q0 else 0) -
        (if p + 1 ≤ j then Q0 ^ (p + 1) * stTwo p i (j - (p + 1)) Q0 else 0) -
        (if 1 ≤ i ∧ p ≤ j then Q0 * Q1 ^ p * stTwo p (i - 1) (j - p) Q0 else 0) -
        (if p ≤ i then Q1 * stTwo p (i - p) j Q0 else 0) -
        (if p + 1 ≤ i then Q0 * stTwo p (i - (p + 1)) j Q0 else 0) +
        tail)) = 0 := by
    calc L2 * (stTwo p i j Q0 - (
          (if 1 ≤ j then Q0 * stTwo p i (j - 1) Q0 else 0) +
            (if p ≤ j then (Q0 ^ p - Q1 ^ (p + 1)) * stTwo p i (j - p) Q0 else 0) -
            (if p + 1 ≤ j then Q0 ^ (p + 1) * stTwo p i (j - (p + 1)) Q0 else 0) -
            (if 1 ≤ i ∧ p ≤ j then Q0 * Q1 ^ p * stTwo p (i - 1) (j - p) Q0 else 0) -
            (if p ≤ i then Q1 * stTwo p (i - p) j Q0 else 0) -
            (if p + 1 ≤ i then Q0 * stTwo p (i - (p + 1)) j Q0 else 0) +
            tail))
        = L2 * (stTwo p i j Q0 -
            (if 1 ≤ j then Q0 * stTwo p i (j - 1) Q0 else 0) +
            (if p ≤ j then (Q1 ^ (p + 1) - Q0 ^ p) * stTwo p i (j - p) Q0 else 0) +
            (if p + 1 ≤ j then Q0 ^ (p + 1) * stTwo p i (j - (p + 1)) Q0 else 0) +
            (if 1 ≤ i ∧ p ≤ j then Q0 * Q1 ^ p * stTwo p (i - 1) (j - p) Q0 else 0) +
            (if p ≤ i then Q1 * stTwo p (i - p) j Q0 else 0) +
            (if p + 1 ≤ i then Q0 * stTwo p (i - (p + 1)) j Q0 else 0)) - L2 * tail := by
          rw [show (if p ≤ j then (Q0 ^ p - Q1 ^ (p + 1)) * stTwo p i (j - p) Q0 else 0) =
              -(if p ≤ j then (Q1 ^ (p + 1) - Q0 ^ p) * stTwo p i (j - p) Q0 else 0) by
            by_cases hpj : p ≤ j <;> simp [hpj]; ring]
          ring
      _ = 0 := by rw [← hrel, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left
    (MvPolynomial.mooreDetPoly_ne_zero (ZMod p) 2))

/-- Cartan inversion recurrence for $\mathrm{St}^{(i, j)} Q_{2, 1}$ for all $(i, j) \ne (0, 0)$. -/
theorem stTwo_dicksonInvariant_one_recurrence (p : ℕ) [Fact p.Prime] {i j : ℕ}
    (hij : i ≠ 0 ∨ j ≠ 0) :
    stTwo p i j (MvPolynomial.dicksonInvariant (ZMod p) 2 1) =
      (if 1 ≤ j then MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
          stTwo p i (j - 1) (MvPolynomial.dicksonInvariant (ZMod p) 2 1) else 0) +
        (if p ≤ j then
          (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) *
            stTwo p i (j - p) (MvPolynomial.dicksonInvariant (ZMod p) 2 1) else 0) -
        (if p + 1 ≤ j then MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) *
          stTwo p i (j - (p + 1)) (MvPolynomial.dicksonInvariant (ZMod p) 2 1) else 0) -
        (if 1 ≤ i ∧ p ≤ j then
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p *
            stTwo p (i - 1) (j - p) (MvPolynomial.dicksonInvariant (ZMod p) 2 1) else 0) -
        (if p ≤ i then MvPolynomial.dicksonInvariant (ZMod p) 2 1 *
          stTwo p (i - p) j (MvPolynomial.dicksonInvariant (ZMod p) 2 1) else 0) -
        (if p + 1 ≤ i then MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
          stTwo p (i - (p + 1)) j (MvPolynomial.dicksonInvariant (ZMod p) 2 1) else 0) +
        (if i = 0 ∧ j = p ^ 2 then
           MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ 2 + p + 1) -
             MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p *
               MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ 2) -
             MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p ^ 2) *
               MvPolynomial.dicksonInvariant (ZMod p) 2 1
         else if i = 0 ∧ j = p ^ 2 + 1 then
           MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) *
             MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ 2)
         else if i = 1 ∧ j = 0 then MvPolynomial.dicksonInvariant (ZMod p) 2 0
         else if i = 1 ∧ j = p ^ 2 then
           MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
               MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p ^ 2 + p) -
             MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p ^ 2 + 1)
         else if i = p ^ 2 ∧ j = 0 then
           MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1) -
             MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p
         else if i = p ^ 2 ∧ j = 1 then
           MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1)
         else if i = p ^ 2 + 1 ∧ j = 0 then
           MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
             MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p
         else 0) := by
  have hrel := congrArg (stTwo p i j)
    (dicksonUpperL_eq_dicksonInvariant_mul_mooreDetPoly p (n := 2) (s := 1) (by decide))
  rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl] at hrel
  rw [stTwo_mul_mooreDetPoly_eq, stTwo_dicksonUpperL_one] at hrel
  have h00 : ¬ (i = 0 ∧ j = 0) := by rintro ⟨rfl, rfl⟩; simp at hij
  rw [ite_eq_right h00] at hrel
  let Q0 := MvPolynomial.dicksonInvariant (ZMod p) 2 0
  let Q1 := MvPolynomial.dicksonInvariant (ZMod p) 2 1
  let L2 := MvPolynomial.mooreDetPoly (ZMod p) 2
  let tail :=
    if i = 0 ∧ j = p ^ 2 then Q1 ^ (p ^ 2 + p + 1) - Q0 ^ p * Q1 ^ (p ^ 2) - Q0 ^ (p ^ 2) * Q1
    else if i = 0 ∧ j = p ^ 2 + 1 then Q0 ^ (p + 1) * Q1 ^ (p ^ 2)
    else if i = 1 ∧ j = 0 then Q0
    else if i = 1 ∧ j = p ^ 2 then Q0 * Q1 ^ (p ^ 2 + p) - Q0 ^ (p ^ 2 + 1)
    else if i = p ^ 2 ∧ j = 0 then Q1 ^ (p + 1) - Q0 ^ p
    else if i = p ^ 2 ∧ j = 1 then Q0 ^ (p + 1)
    else if i = p ^ 2 + 1 ∧ j = 0 then Q0 * Q1 ^ p
    else 0
  have hsplit :
      (if i = 0 ∧ j = p ^ 2 then
         L2 * (Q1 ^ (p ^ 2 + p + 1) - Q0 ^ p * Q1 ^ (p ^ 2) - Q0 ^ (p ^ 2) * Q1)
       else if i = 0 ∧ j = p ^ 2 + 1 then L2 * Q0 ^ (p + 1) * Q1 ^ (p ^ 2)
       else if i = 1 ∧ j = 0 then L2 * Q0
       else if i = 1 ∧ j = p ^ 2 then L2 * (Q0 * Q1 ^ (p ^ 2 + p) - Q0 ^ (p ^ 2 + 1))
       else if i = p ^ 2 ∧ j = 0 then L2 * (Q1 ^ (p + 1) - Q0 ^ p)
       else if i = p ^ 2 ∧ j = 1 then L2 * Q0 ^ (p + 1)
       else if i = p ^ 2 + 1 ∧ j = 0 then L2 * Q0 * Q1 ^ p
       else 0) = L2 * tail := by
    dsimp only [tail]
    split_ifs <;> ring
  change _ = L2 * _ at hrel
  rw [hsplit] at hrel
  have hfactor : L2 * (stTwo p i j Q1 - (
      (if 1 ≤ j then Q0 * stTwo p i (j - 1) Q1 else 0) +
        (if p ≤ j then (Q0 ^ p - Q1 ^ (p + 1)) * stTwo p i (j - p) Q1 else 0) -
        (if p + 1 ≤ j then Q0 ^ (p + 1) * stTwo p i (j - (p + 1)) Q1 else 0) -
        (if 1 ≤ i ∧ p ≤ j then Q0 * Q1 ^ p * stTwo p (i - 1) (j - p) Q1 else 0) -
        (if p ≤ i then Q1 * stTwo p (i - p) j Q1 else 0) -
        (if p + 1 ≤ i then Q0 * stTwo p (i - (p + 1)) j Q1 else 0) +
        tail)) = 0 := by
    calc L2 * (stTwo p i j Q1 - (
          (if 1 ≤ j then Q0 * stTwo p i (j - 1) Q1 else 0) +
            (if p ≤ j then (Q0 ^ p - Q1 ^ (p + 1)) * stTwo p i (j - p) Q1 else 0) -
            (if p + 1 ≤ j then Q0 ^ (p + 1) * stTwo p i (j - (p + 1)) Q1 else 0) -
            (if 1 ≤ i ∧ p ≤ j then Q0 * Q1 ^ p * stTwo p (i - 1) (j - p) Q1 else 0) -
            (if p ≤ i then Q1 * stTwo p (i - p) j Q1 else 0) -
            (if p + 1 ≤ i then Q0 * stTwo p (i - (p + 1)) j Q1 else 0) +
            tail))
        = L2 * (stTwo p i j Q1 -
            (if 1 ≤ j then Q0 * stTwo p i (j - 1) Q1 else 0) +
            (if p ≤ j then (Q1 ^ (p + 1) - Q0 ^ p) * stTwo p i (j - p) Q1 else 0) +
            (if p + 1 ≤ j then Q0 ^ (p + 1) * stTwo p i (j - (p + 1)) Q1 else 0) +
            (if 1 ≤ i ∧ p ≤ j then Q0 * Q1 ^ p * stTwo p (i - 1) (j - p) Q1 else 0) +
            (if p ≤ i then Q1 * stTwo p (i - p) j Q1 else 0) +
            (if p + 1 ≤ i then Q0 * stTwo p (i - (p + 1)) j Q1 else 0)) - L2 * tail := by
          rw [show (if p ≤ j then (Q0 ^ p - Q1 ^ (p + 1)) * stTwo p i (j - p) Q1 else 0) =
              -(if p ≤ j then (Q1 ^ (p + 1) - Q0 ^ p) * stTwo p i (j - p) Q1 else 0) by
            by_cases hpj : p ≤ j <;> simp [hpj]; ring]
          ring
      _ = 0 := by rw [← hrel, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left
    (MvPolynomial.mooreDetPoly_ne_zero (ZMod p) 2))

/-- Simplified Cartan recurrence for $\mathrm{St}^{(i, j)} Q_{2, 0}$ when $0 < i < p$. -/
theorem stTwo_dicksonInvariant_zero_recurrence_lt (p : ℕ) [Fact p.Prime] {i j : ℕ}
    (hi0 : 0 < i) (hip : i < p) :
    stTwo p i j (MvPolynomial.dicksonInvariant (ZMod p) 2 0) =
      (if 1 ≤ j then MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
          stTwo p i (j - 1) (MvPolynomial.dicksonInvariant (ZMod p) 2 0) else 0) +
        (if p ≤ j then
          (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) *
            stTwo p i (j - p) (MvPolynomial.dicksonInvariant (ZMod p) 2 0) else 0) -
        (if p + 1 ≤ j then MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) *
          stTwo p i (j - (p + 1)) (MvPolynomial.dicksonInvariant (ZMod p) 2 0) else 0) -
        (if p ≤ j then
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p *
            stTwo p (i - 1) (j - p) (MvPolynomial.dicksonInvariant (ZMod p) 2 0) else 0) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp2 : p < p ^ 2 := by nlinarith
  rw [stTwo_dicksonInvariant_zero_recurrence p (Or.inl hi0.ne')]
  have hi1 : 1 ≤ i := hi0
  have hpi : ¬ p ≤ i := by omega
  have hp1i : ¬ p + 1 ≤ i := by omega
  simp only [hi1, true_and, hpi, hp1i, ↓reduceIte]
  rw [ite_eq_right (by rintro ⟨h1, _⟩; omega : ¬ (i = 0 ∧ j = p)),
    ite_eq_right (by rintro ⟨h1, _⟩; omega : ¬ (i = 0 ∧ j = p ^ 2)),
    ite_eq_right (by rintro ⟨h1, _⟩; omega : ¬ (i = 0 ∧ j = p ^ 2 + p)),
    ite_eq_right (by rintro ⟨_, h2⟩; omega : ¬ (i = p ∧ j = p ^ 2)),
    ite_eq_right (by rintro ⟨h1, _⟩; omega : ¬ (i = p ^ 2 ∧ j = 0)),
    ite_eq_right (by rintro ⟨h1, _⟩; omega : ¬ (i = p ^ 2 + p ∧ j = 0))]
  ring

/-- Simplified Cartan recurrence for $\mathrm{St}^{(i, j)} Q_{2, 1}$ when $0 < i < p$ and
$j < p^2$. -/
theorem stTwo_dicksonInvariant_one_recurrence_lt (p : ℕ) [Fact p.Prime] {i j : ℕ}
    (hi0 : 0 < i) (hip : i < p) (hj : j < p ^ 2) :
    stTwo p i j (MvPolynomial.dicksonInvariant (ZMod p) 2 1) =
      (if 1 ≤ j then MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
          stTwo p i (j - 1) (MvPolynomial.dicksonInvariant (ZMod p) 2 1) else 0) +
        (if p ≤ j then
          (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) *
            stTwo p i (j - p) (MvPolynomial.dicksonInvariant (ZMod p) 2 1) else 0) -
        (if p + 1 ≤ j then MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) *
          stTwo p i (j - (p + 1)) (MvPolynomial.dicksonInvariant (ZMod p) 2 1) else 0) -
        (if p ≤ j then
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p *
            stTwo p (i - 1) (j - p) (MvPolynomial.dicksonInvariant (ZMod p) 2 1) else 0) +
        (if i = 1 ∧ j = 0 then MvPolynomial.dicksonInvariant (ZMod p) 2 0 else 0) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp2 : 1 < p ^ 2 := by nlinarith
  have hp2' : p < p ^ 2 := by nlinarith
  rw [stTwo_dicksonInvariant_one_recurrence p (Or.inl hi0.ne')]
  have hi1 : 1 ≤ i := hi0
  have hpi : ¬ p ≤ i := by omega
  have hp1i : ¬ p + 1 ≤ i := by omega
  simp only [hi1, true_and, hpi, hp1i, ↓reduceIte]
  rw [ite_eq_right (by rintro ⟨h1, _⟩; omega : ¬ (i = 0 ∧ j = p ^ 2)),
    ite_eq_right (by rintro ⟨h1, _⟩; omega : ¬ (i = 0 ∧ j = p ^ 2 + 1))]
  rw [ite_eq_right (by rintro ⟨_, h2⟩; omega : ¬ (i = 1 ∧ j = p ^ 2)),
    ite_eq_right (by rintro ⟨h1, _⟩; omega : ¬ (i = p ^ 2 ∧ j = 0)),
    ite_eq_right (by rintro ⟨h1, _⟩; omega : ¬ (i = p ^ 2 ∧ j = 1)),
    ite_eq_right (by rintro ⟨h1, _⟩; omega : ¬ (i = p ^ 2 + 1 ∧ j = 0))]
  ring

end CartanRecurrence

end Papers.arxiv_1710_05326
end
