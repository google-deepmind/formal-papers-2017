module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Carlet, Sihem Mesnager,
   "Characterizations of o-polynomials by the Walsh transform", arXiv:1709.03765 (v1),
   https://arxiv.org/abs/1709.03765. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trace Functions, Walsh Transform, and Moment Identities over $\mathbb{F}_{2^n}$

This module formalizes the preliminaries on relative and absolute trace functions over binary
finite fields, the Walsh transform of vectorial Boolean functions, character orthogonality,
Parseval's identity, the general $j$-th moment identity relating solution counts of
$F(x) + bx + a = 0$ to diagonal Walsh coefficients, its explicit specializations for $j = 1, 2, 3$,
and the diagonal Parseval identity from Carlet and Mesnager (`arXiv:1709.03765v1`, Sections 2--3).

## Main declarations

* `relTrace`, `absTrace`, `algebraMap_trace_eq_absTrace`: relative trace
  $\mathrm{Tr}_r^k(x) = \sum_{i=0}^{\lfloor k/r \rfloor - 1} x^{2^{ir}}$, absolute trace
  $\mathrm{tr}_n = \mathrm{Tr}_1^n$, and identification with `Algebra.trace (ZMod 2) F` when
  `|F| = 2^n`.
* `zmodTwoSign`, `zmodTwoSign_zero`, `zmodTwoSign_one`, `zmodTwoSign_add`, `zmodTwoSign_sq`:
  the additive character $(-1)^b \in \mathbb{Z}$ for $b \in \mathbb{Z}/2\mathbb{Z}$.
* `sum_zmodTwoSign_trace_mul_eq_ite`: character orthogonality
  $\sum_{v \in E} (-1)^{\mathrm{tr}_n(vy)} = 2^n \mathbf{1}_{y = 0}$.
* `walshTransform`, `walshTransform_zero_zero`, `walshTransform_zero_eq_zero_of_bijective`,
  `sum_walshTransform_sq`: the Walsh transform
  $W_F(u, v) = \sum_{x \in E} (-1)^{\mathrm{tr}_m(vF(x)) + \mathrm{tr}_n(ux)}$, evaluation at
  $(0, 0)$, vanishing at $(0, v)$ ($v \neq 0$) for bijections, and Parseval's identity.
* `linearEqSolCount`, `linearEqSolCount_eq_ncard`, `two_pow_mul_linearEqSolCount_eq_sum`:
  solution count $|\{x \in E \mid F(x) + bx + a = 0\}|$ and its character sum formula.
* `sum_linearEqSolCount_pow_eq`, `sum_linearEqSolCount_one`,
  `two_pow_mul_sum_linearEqSolCount_sq`, `two_pow_mul_sum_linearEqSolCount_cube`:
  the general $j$-th moment identity ($j \ge 1$) and its specializations at $j = 1, 2, 3$.
* `sum_units_sum_walshTransform_diag_sq`: the diagonal Parseval identity
  $\sum_{b \in E^\times} \sum_{v \in E} W_F(bv, v)^2 =
  (2^n - 1) 2^{2n + 1} - \sum_{v \in E^\times} W_F(0, v)^2$.

## Source correspondence

* Section 2 (Preliminaries):
  * Relative and absolute trace: `relTrace`, `relTrace_def`, `absTrace`, `absTrace_def`,
    `algebraMap_trace_eq_absTrace`
  * Walsh transform: `walshTransform`, `walshTransform_def`, `walshTransform_zero_zero`,
    `walshTransform_zero_eq_zero_of_bijective`, `sum_walshTransform_sq`
* Section 3 (A characterization of o-polynomials):
  * Character orthogonality and solution count: `sum_zmodTwoSign_trace_mul_eq_ite`,
    `linearEqSolCount`, `linearEqSolCount_def`, `linearEqSolCount_eq_ncard`,
    `two_pow_mul_linearEqSolCount_eq_sum`
  * General $j$-th moment identity and $j = 1, 2, 3$ specializations:
    `sum_linearEqSolCount_pow_eq`, `sum_linearEqSolCount_one`,
    `two_pow_mul_sum_linearEqSolCount_sq`, `two_pow_mul_sum_linearEqSolCount_cube`
  * Diagonal Parseval identity: `sum_units_sum_walshTransform_diag_sq`
-/

public section

namespace Papers.arxiv_1709_03765

/-! ### 1. Relative and Absolute Trace over $\mathbb{F}_{2^n}$ -/

section Trace

/-- The relative trace map $\mathrm{Tr}_r^k(x) = \sum_{i = 0}^{\lfloor k/r \rfloor - 1} x^{2^{ir}}$
on a commutative semiring. -/
@[expose] def relTrace {F : Type*} [CommSemiring F] (r k : ℕ) (x : F) : F :=
  ∑ i ∈ Finset.range (k / r), x ^ (2 ^ (i * r))

/-- Definitional unfolding of `relTrace`. -/
theorem relTrace_def {F : Type*} [CommSemiring F] (r k : ℕ) (x : F) :
    relTrace r k x = ∑ i ∈ Finset.range (k / r), x ^ (2 ^ (i * r)) :=
  rfl

/-- The absolute trace map $\mathrm{tr}_n(x) = \mathrm{Tr}_1^n(x) = \sum_{i = 0}^{n - 1} x^{2^i}$
on a commutative semiring. -/
@[expose] def absTrace {F : Type*} [CommSemiring F] (n : ℕ) (x : F) : F :=
  relTrace 1 n x

/-- Definitional unfolding of `absTrace`. -/
theorem absTrace_def {F : Type*} [CommSemiring F] (n : ℕ) (x : F) :
    absTrace n x = ∑ i ∈ Finset.range n, x ^ (2 ^ i) := by
  simp [absTrace, relTrace]

/-- For a finite field `F` of cardinality `2 ^ n`, the canonical embedding of
`Algebra.trace (ZMod 2) F x` into `F` equals `absTrace n x`. -/
theorem algebraMap_trace_eq_absTrace {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {n : ℕ} (hn : Fintype.card F = 2 ^ n) (x : F) :
    algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F x) = absTrace n x := by
  have hcard : Nat.card F = Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) F :=
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F)
  rw [Nat.card_eq_fintype_card, hn, Nat.card_zmod] at hcard
  have hfin : Module.finrank (ZMod 2) F = n :=
    Nat.pow_right_injective (by decide : 1 < 2) hcard.symm
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hfin, Nat.card_zmod, absTrace_def]

end Trace

/-! ### 2. Additive Character on $\mathbb{Z}/2\mathbb{Z}$ and Trace Orthogonality -/

section Character

/-- The additive sign character $(-1)^{b.\mathrm{val}} \in \mathbb{Z}$ for `b : ZMod 2`. -/
@[expose] def zmodTwoSign (b : ZMod 2) : ℤ :=
  (-1 : ℤ) ^ b.val

/-- Definitional unfolding of `zmodTwoSign`. -/
theorem zmodTwoSign_def (b : ZMod 2) : zmodTwoSign b = (-1 : ℤ) ^ b.val :=
  rfl

/-- At `0 : ZMod 2`, `zmodTwoSign 0 = 1`. -/
@[simp]
theorem zmodTwoSign_zero : zmodTwoSign 0 = 1 :=
  rfl

/-- At `1 : ZMod 2`, `zmodTwoSign 1 = -1`. -/
@[simp]
theorem zmodTwoSign_one : zmodTwoSign 1 = -1 :=
  rfl

/-- `zmodTwoSign` converts addition in `ZMod 2` to integer multiplication. -/
@[simp]
theorem zmodTwoSign_add (a b : ZMod 2) :
    zmodTwoSign (a + b) = zmodTwoSign a * zmodTwoSign b := by
  fin_cases a <;> fin_cases b <;> rfl

/-- The square of `zmodTwoSign b` is always `1`. -/
@[simp]
theorem zmodTwoSign_sq (b : ZMod 2) : zmodTwoSign b ^ 2 = 1 := by
  fin_cases b <;> rfl

private lemma prod_zmodTwoSign {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    ∏ i ∈ s, zmodTwoSign (f i) = zmodTwoSign (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, zmodTwoSign_add, ih]

/-- Character orthogonality for the absolute trace on a field `E` of cardinality `2 ^ n`:
$\sum_{v \in E} (-1)^{\mathrm{tr}(vy)}$ equals $2^n$ if $y = 0$ and $0$ otherwise. -/
theorem sum_zmodTwoSign_trace_mul_eq_ite {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod 2) E] {n : ℕ} (hn : Fintype.card E = 2 ^ n) (y : E) :
    ∑ v : E, zmodTwoSign (Algebra.trace (ZMod 2) E (v * y)) =
      if y = 0 then (2 ^ n : ℤ) else 0 := by
  split_ifs with hy
  · subst hy; simp [hn]
  · obtain ⟨w, hw⟩ := Algebra.trace_surjective (ZMod 2) E 1
    let v₀ : E := w * y⁻¹
    have hv₀ : Algebra.trace (ZMod 2) E (v₀ * y) = 1 := by
      simp [v₀, mul_assoc, inv_mul_cancel₀ hy, hw]
    have hshift :
        ∑ v : E, zmodTwoSign (Algebra.trace (ZMod 2) E (v * y)) =
          ∑ v : E, zmodTwoSign (Algebra.trace (ZMod 2) E ((v + v₀) * y)) :=
      (Fintype.sum_equiv (Equiv.addRight v₀) _ _ (fun _ ↦ rfl)).symm
    have hneg :
        ∑ v : E, zmodTwoSign (Algebra.trace (ZMod 2) E ((v + v₀) * y)) =
          -(∑ v : E, zmodTwoSign (Algebra.trace (ZMod 2) E (v * y))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [add_mul, map_add, hv₀, zmodTwoSign_add, zmodTwoSign_one, mul_neg_one]
    linarith

private lemma sum_zmodTwoSign_trace_right_mul_eq_ite {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [Algebra (ZMod 2) E] {n : ℕ} (hn : Fintype.card E = 2 ^ n) (y : E) :
    ∑ v : E, zmodTwoSign (Algebra.trace (ZMod 2) E (y * v)) =
      if y = 0 then (2 ^ n : ℤ) else 0 := by
  simpa [mul_comm] using sum_zmodTwoSign_trace_mul_eq_ite hn y

end Character

/-! ### 3. Walsh Transform and Parseval's Identity -/

section Walsh

/-- The Walsh transform
$W_F(u, v) = \sum_{x \in E} (-1)^{\mathrm{tr}_K(v F(x)) + \mathrm{tr}_E(u x)}$
of a vectorial Boolean function `F : E → K` at `(u, v) : E × K`. -/
@[expose] noncomputable def walshTransform {E K : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 2) E] [Field K] [Algebra (ZMod 2) K] (F : E → K) (u : E) (v : K) : ℤ :=
  ∑ x : E,
    zmodTwoSign (Algebra.trace (ZMod 2) K (v * F x) + Algebra.trace (ZMod 2) E (u * x))

/-- Definitional unfolding of `walshTransform`. -/
theorem walshTransform_def {E K : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]
    [Field K] [Algebra (ZMod 2) K] (F : E → K) (u : E) (v : K) :
    walshTransform F u v =
      ∑ x : E,
        zmodTwoSign
          (Algebra.trace (ZMod 2) K (v * F x) + Algebra.trace (ZMod 2) E (u * x)) :=
  rfl

/-- At `(0, 0)`, the Walsh transform of any map `F : E → K` equals `|E| = 2 ^ n`. -/
@[simp]
theorem walshTransform_zero_zero {E K : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 2) E] [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} (hn : Fintype.card E = 2 ^ n) (F : E → K) :
    walshTransform F 0 0 = (2 ^ n : ℤ) := by
  simp [walshTransform_def, hn]

/-- If `F : E → E` is bijective and `v ≠ 0`, then `walshTransform F 0 v = 0`. -/
theorem walshTransform_zero_eq_zero_of_bijective {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 2) E] {F : E → E} (hF : Function.Bijective F) {v : E} (hv : v ≠ 0) :
    walshTransform F 0 v = 0 := by
  classical
  have hcard : Fintype.card E = 2 ^ Module.finrank (ZMod 2) E := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E)
    simpa [Nat.card_eq_fintype_card, Nat.card_zmod] using h
  rw [walshTransform_def]
  simp only [zero_mul, map_zero, add_zero]
  rw [Fintype.sum_bijective F hF _ (fun y ↦ zmodTwoSign (Algebra.trace (ZMod 2) E (v * y)))
    (fun _ ↦ rfl), sum_zmodTwoSign_trace_right_mul_eq_ite hcard v]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hv

/-- Parseval's identity for a component function: for every `v : K`,
$\sum_{u \in E} W_F(u, v)^2 = 2^{2n}$ when `|E| = 2^n`. -/
theorem sum_walshTransform_sq {E K : Type*} [Field E] [Fintype E] [CharP E 2]
    [Algebra (ZMod 2) E] [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} (hn : Fintype.card E = 2 ^ n) (F : E → K) (v : K) :
    ∑ u : E, walshTransform F u v ^ 2 = (2 ^ (2 * n) : ℤ) := by
  classical
  have hExpand :
      ∑ u : E, walshTransform F u v ^ 2 =
        ∑ x : E, ∑ y : E,
          zmodTwoSign (Algebra.trace (ZMod 2) K (v * F x) + Algebra.trace (ZMod 2) K (v * F y)) *
            ∑ u : E, zmodTwoSign (Algebra.trace (ZMod 2) E (u * (x + y))) := by
    simp only [walshTransform_def, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← zmodTwoSign_add, ← zmodTwoSign_add, mul_add, map_add]
    congr 1; ring
  rw [hExpand]
  have hInner :
      ∑ x : E, ∑ y : E,
          zmodTwoSign (Algebra.trace (ZMod 2) K (v * F x) + Algebra.trace (ZMod 2) K (v * F y)) *
            ∑ u : E, zmodTwoSign (Algebra.trace (ZMod 2) E (u * (x + y))) =
        ∑ _x : E, (2 ^ n : ℤ) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hy : ∀ y : E,
        zmodTwoSign (Algebra.trace (ZMod 2) K (v * F x) + Algebra.trace (ZMod 2) K (v * F y)) *
          ∑ u : E, zmodTwoSign (Algebra.trace (ZMod 2) E (u * (x + y))) =
        if y = x then (2 ^ n : ℤ) else 0 := by
      intro y
      rw [sum_zmodTwoSign_trace_mul_eq_ite hn (x + y)]
      by_cases hxy : y = x
      · subst hxy; simp [CharTwo.add_self_eq_zero]
      · have hne : x + y ≠ 0 := fun h0 ↦ hxy (CharTwo.add_eq_zero.mp h0).symm
        simp [hxy, hne]
    simp_rw [hy]; simp
  rw [hInner, Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← pow_add, ← two_mul]

end Walsh

/-! ### 4. Linear Equation Solution Counts and $j$-th Moment Identities -/

section Moments

/-- Number of solutions `x : E` to `F x + b * x + a = 0`. -/
@[expose] def linearEqSolCount {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (F : E → E) (a b : E) : ℕ :=
  (Finset.univ.filter (fun x : E ↦ F x + b * x + a = 0)).card

/-- Definitional unfolding of `linearEqSolCount`. -/
theorem linearEqSolCount_def {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (F : E → E) (a b : E) :
    linearEqSolCount F a b = (Finset.univ.filter (fun x : E ↦ F x + b * x + a = 0)).card :=
  rfl

/-- In characteristic `2`, `linearEqSolCount F a b` equals the cardinality of
`{x | F x + b * x = a}`. -/
theorem linearEqSolCount_eq_ncard {E : Type*} [Field E] [Fintype E] [DecidableEq E] [CharP E 2]
    (F : E → E) (a b : E) :
    linearEqSolCount F a b = {x : E | F x + b * x = a}.ncard := by
  rw [linearEqSolCount_def, ← Set.ncard_coe_finset]
  congr 1; ext x
  simp [CharTwo.add_eq_zero]

/-- Character sum identity for the solution count of `F x + b * x + a = 0`. -/
theorem two_pow_mul_linearEqSolCount_eq_sum {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod 2) E] {n : ℕ} (hn : Fintype.card E = 2 ^ n) (F : E → E) (a b : E) :
    (2 ^ n : ℤ) * (linearEqSolCount F a b : ℤ) =
      ∑ x : E, ∑ v : E,
        zmodTwoSign (Algebra.trace (ZMod 2) E (v * (F x + b * x + a))) := by
  have hInner :
      ∑ x : E, ∑ v : E, zmodTwoSign (Algebra.trace (ZMod 2) E (v * (F x + b * x + a))) =
        ∑ x : E, if F x + b * x + a = 0 then (2 ^ n : ℤ) else 0 :=
    Finset.sum_congr rfl fun x _ ↦ sum_zmodTwoSign_trace_mul_eq_ite hn (F x + b * x + a)
  rw [hInner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, linearEqSolCount_def]

private lemma prod_walshTransform_eq_sum {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 2) E] (F : E → E) (b : E) {j : ℕ} (v : Fin j → E) :
    ∏ i : Fin j, walshTransform F (b * v i) (v i) =
      ∑ x : Fin j → E,
        zmodTwoSign (∑ i : Fin j,
          (Algebra.trace (ZMod 2) E (v i * F (x i)) +
            Algebra.trace (ZMod 2) E ((b * v i) * x i))) := by
  simp only [walshTransform_def]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun x _ ↦ prod_zmodTwoSign Finset.univ _

/-- General $j$-th moment identity ($j \ge 1$) relating the $j$-th power sum of solution counts
of $F(x) + bx + a = 0$ over $(a, b) \in E \times E^\times$ to products of diagonal Walsh
coefficients indexed by zero-sum $j$-tuples `(v₁, ..., vⱼ)`. -/
theorem sum_linearEqSolCount_pow_eq {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod 2) E] {n : ℕ} (hn : Fintype.card E = 2 ^ n) (F : E → E)
    {j : ℕ} (hj : 1 ≤ j) :
    (2 ^ ((j - 1) * n) : ℤ) *
        ∑ b ∈ Finset.univ.erase (0 : E), ∑ a : E, (linearEqSolCount F a b : ℤ) ^ j =
      ∑ b ∈ Finset.univ.erase (0 : E),
        ∑ v ∈ Finset.univ.filter (fun v : Fin j → E ↦ ∑ i : Fin j, v i = 0),
          ∏ i : Fin j, walshTransform F (b * v i) (v i) := by
  have h2n : (2 ^ n : ℤ) ≠ 0 := by positivity
  apply mul_left_cancel₀ h2n
  have hexp : n + (j - 1) * n = j * n := by
    have hj1 : j - 1 + 1 = j := Nat.sub_add_cancel hj
    calc n + (j - 1) * n = (j - 1 + 1) * n := by ring
      _ = j * n := by rw [hj1]
  have hL :
      (2 ^ n : ℤ) *
          ((2 ^ ((j - 1) * n) : ℤ) *
            ∑ b ∈ Finset.univ.erase (0 : E), ∑ a : E, (linearEqSolCount F a b : ℤ) ^ j) =
        ∑ b ∈ Finset.univ.erase (0 : E), ∑ a : E,
          ((2 ^ n : ℤ) * (linearEqSolCount F a b : ℤ)) ^ j := by
    rw [← mul_assoc, ← pow_add, hexp, pow_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ (mul_pow _ _ j).symm
  rw [hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hInner :
      ∑ a : E, ((2 ^ n : ℤ) * (linearEqSolCount F a b : ℤ)) ^ j =
        ∑ x : Fin j → E, ∑ v : Fin j → E,
          zmodTwoSign (∑ i : Fin j,
            (Algebra.trace (ZMod 2) E (v i * F (x i)) +
              Algebra.trace (ZMod 2) E ((b * v i) * x i))) *
          ∑ a : E, zmodTwoSign (Algebra.trace (ZMod 2) E ((∑ i : Fin j, v i) * a)) := by
    have hExpand :
        ∑ a : E, ((2 ^ n : ℤ) * (linearEqSolCount F a b : ℤ)) ^ j =
          ∑ a : E, ∑ x : Fin j → E, ∑ v : Fin j → E,
            zmodTwoSign (∑ i : Fin j,
              (Algebra.trace (ZMod 2) E (v i * F (x i)) +
                Algebra.trace (ZMod 2) E ((b * v i) * x i))) *
            zmodTwoSign (Algebra.trace (ZMod 2) E ((∑ i : Fin j, v i) * a)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [two_pow_mul_linearEqSolCount_eq_sum hn F a b, Fintype.sum_pow]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [prod_zmodTwoSign, ← zmodTwoSign_add]
      congr 1
      rw [Finset.sum_mul, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← map_add, ← map_add]; congr 1; ring
    rw [hExpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hInner, Finset.sum_comm]
  have hRHS :
      ∑ v ∈ Finset.univ.filter (fun v : Fin j → E ↦ ∑ i : Fin j, v i = 0),
          ∏ i : Fin j, walshTransform F (b * v i) (v i) =
        ∑ v : Fin j → E,
          if ∑ i : Fin j, v i = 0 then
            ∑ x : Fin j → E,
              zmodTwoSign (∑ i : Fin j,
                (Algebra.trace (ZMod 2) E (v i * F (x i)) +
                  Algebra.trace (ZMod 2) E ((b * v i) * x i)))
          else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs
    · exact prod_walshTransform_eq_sum F b v
    · rfl
  rw [hRHS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [sum_zmodTwoSign_trace_right_mul_eq_ite hn (∑ i : Fin j, v i)]
  split_ifs with hv <;> simp [Finset.mul_sum, mul_comm]

/-- First-moment specialization ($j = 1$): the sum of `linearEqSolCount F a b` over all
`b ≠ 0` and `a : E` is `(2 ^ n - 1) * 2 ^ n`. -/
theorem sum_linearEqSolCount_one {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod 2) E] {n : ℕ} (hn : Fintype.card E = 2 ^ n) (F : E → E) :
    ∑ b ∈ Finset.univ.erase (0 : E), ∑ a : E, (linearEqSolCount F a b : ℤ) =
      ((2 ^ n : ℤ) - 1) * 2 ^ n := by
  have h1 := sum_linearEqSolCount_pow_eq hn F (j := 1) le_rfl
  simp only [Nat.sub_self, zero_mul, pow_zero, one_mul, pow_one, Fin.sum_univ_one,
    Fin.prod_univ_one] at h1
  rw [h1]
  have hFilt :
      Finset.univ.filter (fun v : Fin 1 → E ↦ v 0 = 0) = {(0 : Fin 1 → E)} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩
    funext i; fin_cases i; exact hv
  have hCard : ((Finset.univ.erase (0 : E)).card : ℤ) = (2 ^ n : ℤ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : E)), Finset.card_univ, hn,
      Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  simp only [hFilt, Finset.sum_singleton, Pi.zero_apply, mul_zero,
    walshTransform_zero_zero hn F, Finset.sum_const, nsmul_eq_mul, hCard]

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] [CharP E 2] [Algebra (ZMod 2) E]

/-- Second-moment specialization ($j = 2$): `2 ^ n` times the sum of `linearEqSolCount F a b ^ 2`
over `b ≠ 0` and `a : E` equals `∑ b ≠ 0, ∑ v, walshTransform F (b * v) v ^ 2`. -/
theorem two_pow_mul_sum_linearEqSolCount_sq {n : ℕ} (hn : Fintype.card E = 2 ^ n) (F : E → E) :
    (2 ^ n : ℤ) *
        ∑ b ∈ Finset.univ.erase (0 : E), ∑ a : E, (linearEqSolCount F a b : ℤ) ^ 2 =
      ∑ b ∈ Finset.univ.erase (0 : E), ∑ v : E, walshTransform F (b * v) v ^ 2 := by
  have h2 := sum_linearEqSolCount_pow_eq hn F (j := 2) (by decide)
  simp only [Nat.reduceSub, one_mul] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  refine Finset.sum_bij (fun (v : Fin 2 → E) _ ↦ v 0) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro v₁ hv₁ v₂ hv₂ h0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_two] at hv₁ hv₂
    have hv1 : v₁ 1 = v₁ 0 := (CharTwo.add_eq_zero.mp hv₁).symm
    have hv2 : v₂ 1 = v₂ 0 := (CharTwo.add_eq_zero.mp hv₂).symm
    funext i; fin_cases i
    · exact h0
    · exact hv1.trans (h0.trans hv2.symm)
  · intro x _
    refine ⟨fun _ ↦ x, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_two]
    exact CharTwo.add_self_eq_zero x
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_two] at hv
    have hv1 : v 1 = v 0 := (CharTwo.add_eq_zero.mp hv).symm
    simp [Fin.prod_univ_two, hv1, sq]

/-- Third-moment specialization ($j = 3$): `2 ^ (2 * n)` times the sum of
`linearEqSolCount F a b ^ 3` over `b ≠ 0` and `a : E` equals
`∑ b ≠ 0, ∑ v₁, ∑ v₂, W_F(b * v₁, v₁) * W_F(b * v₂, v₂) * W_F(b * (v₁ + v₂), v₁ + v₂)`. -/
theorem two_pow_mul_sum_linearEqSolCount_cube {n : ℕ} (hn : Fintype.card E = 2 ^ n) (F : E → E) :
    (2 ^ (2 * n) : ℤ) *
        ∑ b ∈ Finset.univ.erase (0 : E), ∑ a : E, (linearEqSolCount F a b : ℤ) ^ 3 =
      ∑ b ∈ Finset.univ.erase (0 : E), ∑ v₁ : E, ∑ v₂ : E,
        walshTransform F (b * v₁) v₁ * walshTransform F (b * v₂) v₂ *
          walshTransform F (b * (v₁ + v₂)) (v₁ + v₂) := by
  have h3 := sum_linearEqSolCount_pow_eq hn F (j := 3) (by decide)
  simp only [Nat.reduceSub] at h3
  rw [h3]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_bij (fun (v : Fin 3 → E) _ ↦ (v 0, v 1)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro v₁ hv₁ v₂ hv₂ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_three] at hv₁ hv₂
    have h0 : v₁ 0 = v₂ 0 := (Prod.mk.inj hp).1
    have h1 : v₁ 1 = v₂ 1 := (Prod.mk.inj hp).2
    have hv1 : v₁ 2 = v₁ 0 + v₁ 1 := (CharTwo.add_eq_zero.mp hv₁).symm
    have hv2 : v₂ 2 = v₂ 0 + v₂ 1 := (CharTwo.add_eq_zero.mp hv₂).symm
    funext i; fin_cases i
    · exact h0
    · exact h1
    · change v₁ 2 = v₂ 2; rw [hv1, hv2, h0, h1]
  · intro ⟨v₁, v₂⟩ _
    refine ⟨![v₁, v₂, v₁ + v₂], ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_three]
    change v₁ + v₂ + (v₁ + v₂) = 0
    exact CharTwo.add_self_eq_zero _
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_three] at hv
    have hv2 : v 2 = v 0 + v 1 := (CharTwo.add_eq_zero.mp hv).symm
    rw [Fin.prod_univ_three, hv2]

/-! ### 5. Diagonal Parseval Identity -/

/-- Diagonal Parseval identity:
$\sum_{b \in E^\times} \sum_{v \in E} W_F(bv, v)^2 =
(2^n - 1) 2^{2n + 1} - \sum_{v \in E^\times} W_F(0, v)^2$. -/
theorem sum_units_sum_walshTransform_diag_sq {n : ℕ} (hn : Fintype.card E = 2 ^ n) (F : E → E) :
    ∑ b ∈ Finset.univ.erase (0 : E), ∑ v : E, walshTransform F (b * v) v ^ 2 =
      ((2 ^ n : ℤ) - 1) * 2 ^ (2 * n + 1) -
        ∑ v ∈ Finset.univ.erase (0 : E), walshTransform F 0 v ^ 2 := by
  have hCard : ((Finset.univ.erase (0 : E)).card : ℤ) = (2 ^ n : ℤ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : E)), Finset.card_univ, hn,
      Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hSplit :
      ∑ b ∈ Finset.univ.erase (0 : E), ∑ v : E, walshTransform F (b * v) v ^ 2 =
        (∑ b ∈ Finset.univ.erase (0 : E), walshTransform F 0 0 ^ 2) +
          ∑ v ∈ Finset.univ.erase (0 : E),
            ∑ b ∈ Finset.univ.erase (0 : E), walshTransform F (b * v) v ^ 2 := by
    have h0 :
        ∑ b ∈ Finset.univ.erase (0 : E), ∑ v : E, walshTransform F (b * v) v ^ 2 =
          ∑ b ∈ Finset.univ.erase (0 : E),
            (walshTransform F 0 0 ^ 2 +
              ∑ v ∈ Finset.univ.erase (0 : E), walshTransform F (b * v) v ^ 2) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : E)), mul_zero]
    rw [h0, Finset.sum_add_distrib, Finset.sum_comm]
  have hZeroTerm :
      ∑ b ∈ Finset.univ.erase (0 : E), walshTransform F 0 0 ^ 2 =
        ((2 ^ n : ℤ) - 1) * 2 ^ (2 * n) := by
    rw [Finset.sum_const, nsmul_eq_mul, hCard, walshTransform_zero_zero hn F, ← pow_mul']
  have hNonzeroTerm :
      ∑ v ∈ Finset.univ.erase (0 : E),
          ∑ b ∈ Finset.univ.erase (0 : E), walshTransform F (b * v) v ^ 2 =
        ((2 ^ n : ℤ) - 1) * 2 ^ (2 * n) -
          ∑ v ∈ Finset.univ.erase (0 : E), walshTransform F 0 v ^ 2 := by
    have hEach : ∀ v ∈ Finset.univ.erase (0 : E),
        ∑ b ∈ Finset.univ.erase (0 : E), walshTransform F (b * v) v ^ 2 =
          (2 ^ (2 * n) : ℤ) - walshTransform F 0 v ^ 2 := by
      intro v hv
      have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
      have hPerm :
          ∑ b ∈ Finset.univ.erase (0 : E), walshTransform F (b * v) v ^ 2 =
            ∑ u ∈ Finset.univ.erase (0 : E), walshTransform F u v ^ 2 := by
        refine Finset.sum_bij (fun b _ ↦ b * v)
          (fun b hb ↦ Finset.mem_erase.mpr
            ⟨mul_ne_zero (Finset.mem_erase.mp hb).1 hv0, Finset.mem_univ _⟩)
          (fun _ _ _ _ hb ↦ mul_right_cancel₀ hv0 hb) ?_ (fun _ _ ↦ rfl)
        intro u hu
        refine ⟨u * v⁻¹, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · exact mul_ne_zero (Finset.mem_erase.mp hu).1 (inv_ne_zero hv0)
        · rw [mul_assoc, inv_mul_cancel₀ hv0, mul_one]
      rw [hPerm]
      have hPars := sum_walshTransform_sq hn F v
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : E))] at hPars
      linarith
    rw [Finset.sum_congr rfl hEach, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hCard]
  rw [hSplit, hZeroTerm, hNonzeroTerm, pow_succ]
  ring

end Moments

end Papers.arxiv_1709_03765
