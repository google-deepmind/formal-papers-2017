module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J J H Bashingwa, A H Kara, "A basis of
   hierarchy of generalized symmetries and their conservation laws for the (3+1)-dimensional
   diffusion equation", arXiv:1712.02117v1, https://arxiv.org/abs/1712.02117. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dimension Combinatorics and Grassmannian Minor Basis

This module formalizes the combinatorial enumeration of two-row semistandard Young tableaux
of shape `(n, n)` with entries in `{0, 1, 2, 3, 4}`, the binomial and telescoping identities
counting independent generalized symmetries of the `(3+1)`-dimensional diffusion equation, and
the `K`-linear independence of semistandard `2 × 2` minor monomials both in the generic
`2 × 5` matrix coordinates and on the affine `[I₂ | Q]` Grassmannian chart.

## Main declarations

* `PluckerPair`, `SSYT2`: `2 × 2` column pairs `p.1 < p.2` in `Fin 5` (lexicographically
  ordered) and two-row semistandard Young tableaux `Fin n → PluckerPair`.
* `card_monotone_fin`, `card_monotone_fin5`, `card_ssyt2`, `mul_card_ssyt2`, `card_ssyt2_eq_poly`:
  exact Lindström–Gessel–Viennot / two-path reflection enumeration showing
  `Fintype.card (SSYT2 n) = (n + 4).choose 4 ^ 2 - (n + 5).choose 4 * (n + 3).choose 4`
  and `Fintype.card (SSYT2 n) = (n + 4) * (n + 3) ^ 2 * (n + 2) ^ 2 * (n + 1) / 144`.
* `sameOrderDeps_eq`, `mixedOrderDeps_eq`, `basisCount_telescoping`,
  `basisCount_eq_poly`, `basisCount_eq_card_ssyt2`, `basisCount_values`: binomial dependency
  identities, telescoping hockey-stick reduction, and explicit counts for orders `1` through `6`.
* `genericMinor`, `ssytGenericProd`, `linearIndependent_ssytGenericProd`: diagonal leading-term
  linear independence of standard minor monomials in `MvPolynomial (Fin 2 × Fin 5) K` over any
  commutative ring `K`.
* `affEntry`, `affineMinor`, `ssytAffineProd`, `linearIndependent_ssytAffineProd`: linear
  independence on the affine `[I₂ | Q]` Grassmannian chart `MvPolynomial (Fin 6) K` over any
  commutative integral domain `K`.

## Source correspondence

* Bashingwa & Kara (`arXiv:1712.02117v1`), Section 2.5 (dependency formulas, telescoping sum,
  polynomial basis dimension `N(n)`, and explicit counts for `n = 1, 2, 3, 4` and orders
  `2..6`), together with the standard monomial basis of the coordinate ring of `Gr(2, 5)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1712_02117

/-! ### 1. Plücker pairs and two-row semistandard Young tableaux -/

/-- A `2 × 2` column index pair `(a, b)` in `Fin 5 × Fin 5` with `a < b`. -/
@[expose] def PluckerPair : Type := { p : Fin 5 × Fin 5 // p.1 < p.2 }

theorem pluckerPair_def : PluckerPair = { p : Fin 5 × Fin 5 // p.1 < p.2 } := by rfl

instance : Fintype PluckerPair :=
  inferInstanceAs (Fintype { p : Fin 5 × Fin 5 // p.1 < p.2 })

instance : DecidableEq PluckerPair :=
  inferInstanceAs (DecidableEq { p : Fin 5 × Fin 5 // p.1 < p.2 })

instance : LinearOrder PluckerPair :=
  let toL : PluckerPair → Fin 5 ×ₗ Fin 5 := fun p ↦ toLex p.1
  have hinj : Function.Injective toL := fun _ _ h ↦ Subtype.ext (ofLex.injective h)
  @LinearOrder.lift PluckerPair (Fin 5 ×ₗ Fin 5) _
    ⟨fun x y ↦ if toL x ≤ toL y then y else x⟩
    ⟨fun x y ↦ if toL x ≤ toL y then x else y⟩
    toL hinj
    (fun _ _ ↦ (apply_ite toL _ _ _).trans (max_def _ _).symm)
    (fun _ _ ↦ (apply_ite toL _ _ _).trans (min_def _ _).symm)

@[ext]
theorem PluckerPair.ext {p q : PluckerPair} (h1 : p.1.1 = q.1.1) (h2 : p.1.2 = q.1.2) :
    p = q :=
  Subtype.ext (Prod.ext h1 h2)

@[simp]
theorem pluckerPair_lt (p : PluckerPair) : p.1.1 < p.1.2 :=
  p.2

theorem pluckerPair_le_iff {p q : PluckerPair} :
    p ≤ q ↔ p.1.1 < q.1.1 ∨ p.1.1 = q.1.1 ∧ p.1.2 ≤ q.1.2 :=
  Prod.Lex.toLex_le_toLex

theorem pluckerPair_lt_iff {p q : PluckerPair} :
    p < q ↔ p.1.1 < q.1.1 ∨ p.1.1 = q.1.1 ∧ p.1.2 < q.1.2 :=
  Prod.Lex.toLex_lt_toLex

/-- Total number of `2 × 2` Plücker column pairs in `Fin 5` is `10`. -/
theorem card_pluckerPair : Fintype.card PluckerPair = 10 := by decide

/-- A two-row semistandard Young tableau of rectangular shape `(n, n)` with entries in
`Fin 5`, represented columnwise by `n` Plücker pairs whose top and bottom rows are weakly
increasing. -/
@[expose] def SSYT2 (n : ℕ) : Type :=
  { f : Fin n → PluckerPair //
    Monotone (fun i ↦ (f i).1.1) ∧ Monotone (fun i ↦ (f i).1.2) }

theorem ssyt2_def (n : ℕ) :
    SSYT2 n = { f : Fin n → PluckerPair //
      Monotone (fun i ↦ (f i).1.1) ∧ Monotone (fun i ↦ (f i).1.2) } := by rfl

instance (n : ℕ) : Fintype (SSYT2 n) :=
  inferInstanceAs (Fintype
    { f : Fin n → PluckerPair // Monotone (fun i ↦ (f i).1.1) ∧ Monotone (fun i ↦ (f i).1.2) })

instance (n : ℕ) : DecidableEq (SSYT2 n) :=
  inferInstanceAs (DecidableEq
    { f : Fin n → PluckerPair // Monotone (fun i ↦ (f i).1.1) ∧ Monotone (fun i ↦ (f i).1.2) })

@[ext]
theorem SSYT2.ext {n : ℕ} {T₁ T₂ : SSYT2 n} (h : ∀ i, T₁.1 i = T₂.1 i) : T₁ = T₂ :=
  Subtype.ext (funext h)

/-- Top-row entries of `T : SSYT2 n` are weakly increasing. -/
theorem ssyt2_monotone_fst {n : ℕ} (T : SSYT2 n) : Monotone (fun i ↦ (T.1 i).1.1) := T.2.1

/-- Bottom-row entries of `T : SSYT2 n` are weakly increasing. -/
theorem ssyt2_monotone_snd {n : ℕ} (T : SSYT2 n) : Monotone (fun i ↦ (T.1 i).1.2) := T.2.2

/-- Each column `i` of `T : SSYT2 n` strictly increases from top to bottom. -/
theorem ssyt2_lt_column {n : ℕ} (T : SSYT2 n) (i : Fin n) : (T.1 i).1.1 < (T.1 i).1.2 :=
  (T.1 i).2

/-- Columns of `T : SSYT2 n` are weakly increasing in lexicographic order. -/
theorem ssyt2_monotone {n : ℕ} (T : SSYT2 n) : Monotone T.1 := by
  intro i j hij
  rw [pluckerPair_le_iff]
  rcases lt_or_eq_of_le (T.2.1 hij) with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, T.2.2 hij⟩

/-! ### 2. Exact LGV / two-path reflection enumeration of `SSYT2 n` -/

private def monoConsZero {m n : ℕ} :
    { g : Fin n → Fin (m + 2) // Monotone g } ≃
      { f : { f : Fin (n + 1) → Fin (m + 2) // Monotone f } // f.1 0 = 0 } where
  toFun g := ⟨⟨Fin.cons 0 g.1, by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp
    · simp
    · exact absurd hij (not_le_of_gt (Fin.succ_pos _))
    · exact g.2 (Fin.succ_le_succ_iff.mp hij)⟩, rfl⟩
  invFun f := ⟨Fin.tail f.1.1, fun i j hij ↦ f.1.2 (by simpa using hij)⟩
  left_inv g := Subtype.ext (funext fun i ↦ by simp)
  right_inv f := Subtype.ext (Subtype.ext (funext fun i ↦ by
    cases i using Fin.cases with
    | zero => simpa using f.2.symm
    | succ j => rfl))

private def monoSucc {m n : ℕ} :
    { h : Fin (n + 1) → Fin (m + 1) // Monotone h } ≃
      { f : { f : Fin (n + 1) → Fin (m + 2) // Monotone f } // f.1 0 ≠ 0 } where
  toFun h := ⟨⟨fun i ↦ (h.1 i).succ, fun i j hij ↦ Fin.succ_le_succ_iff.mpr (h.2 hij)⟩,
    Fin.succ_ne_zero _⟩
  invFun f := ⟨fun i ↦ (f.1.1 i).pred (by
    intro hi
    have h0 := f.1.2 (Fin.zero_le i)
    rw [hi, Fin.le_zero_iff] at h0
    exact f.2 h0), fun i j hij ↦ by
      rw [← Fin.succ_le_succ_iff, Fin.succ_pred, Fin.succ_pred]
      exact f.1.2 hij⟩
  left_inv h := by ext i; simp
  right_inv f := by ext i; simp

private theorem card_monotone_fin_aux :
    ∀ k m n : ℕ, m + n = k →
      Fintype.card { f : Fin n → Fin (m + 1) // Monotone f } = (m + n).choose n
  | _, 0, n, _ => by
    let _ : Unique { f : Fin n → Fin 1 // Monotone f } :=
      ⟨⟨⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩⟩, fun f ↦ Subtype.ext (funext fun _ ↦ Fin.eq_zero _)⟩
    simp
  | _, m + 1, 0, _ => by
    let _ : Unique { f : Fin 0 → Fin (m + 2) // Monotone f } :=
      ⟨⟨⟨Fin.elim0, fun i ↦ i.elim0⟩⟩, fun f ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩
    simp
  | k + 1, m + 1, n + 1, hk => by
    have hsplit :
        Fintype.card { f : Fin (n + 1) → Fin (m + 2) // Monotone f } =
          Fintype.card { f : { f : Fin (n + 1) → Fin (m + 2) // Monotone f } // f.1 0 = 0 } +
            Fintype.card
              { f : { f : Fin (n + 1) → Fin (m + 2) // Monotone f } // f.1 0 ≠ 0 } := by
      rw [← Fintype.card_sum]
      exact Fintype.card_congr (Equiv.sumCompl _).symm
    have h1 := Fintype.card_congr (monoConsZero (m := m) (n := n))
    have h2 := Fintype.card_congr (monoSucc (m := m) (n := n))
    have ih1 := card_monotone_fin_aux k (m + 1) n (by lia)
    have ih2 := card_monotone_fin_aux k m (n + 1) (by lia)
    rw [hsplit, ← h1, ← h2, ih1, ih2]
    rw [show m + 1 + (n + 1) = (m + 1 + n) + 1 by lia, Nat.choose_succ_succ]
    rw [show m + (n + 1) = m + 1 + n by lia, add_comm]

/-- The number of weakly increasing sequences `Fin n → Fin (m + 1)` is `(m + n).choose n`. -/
theorem card_monotone_fin (m n : ℕ) :
    Fintype.card { f : Fin n → Fin (m + 1) // Monotone f } = (m + n).choose n :=
  card_monotone_fin_aux (m + n) m n rfl

/-- The number of weakly increasing sequences `Fin n → Fin 5` is `(n + 4).choose 4`. -/
theorem card_monotone_fin5 (n : ℕ) :
    Fintype.card { f : Fin n → Fin 5 // Monotone f } = (n + 4).choose 4 := by
  rw [card_monotone_fin 4 n, add_comm 4 n, Nat.choose_symm_add]

private abbrev MonoSeq5 (n : ℕ) := { f : Fin n → Fin 5 // Monotone f }

private abbrev MonoPair (n : ℕ) := MonoSeq5 n × MonoSeq5 n

private def ssyt2EquivGoodPair (n : ℕ) :
    SSYT2 n ≃ { ab : MonoPair n // ∀ i : Fin n, ab.1.1 i < ab.2.1 i } where
  toFun T := ⟨(⟨fun i ↦ (T.1 i).1.1, T.2.1⟩, ⟨fun i ↦ (T.1 i).1.2, T.2.2⟩),
    fun i ↦ (T.1 i).2⟩
  invFun ab := ⟨fun i ↦ ⟨(ab.1.1.1 i, ab.1.2.1 i), ab.2 i⟩, ab.1.1.2, ab.1.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev BadMonoPair (m : ℕ) :=
  { ab : MonoPair (m + 1) // ∃ i : Fin (m + 1), ab.2.1 i ≤ ab.1.1 i }

private def badSwitchSet {m : ℕ} (ab : BadMonoPair m) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun i ↦ ab.1.2.1 i ≤ ab.1.1.1 i

private lemma badSwitchSet_nonempty {m : ℕ} (ab : BadMonoPair m) :
    (badSwitchSet ab).Nonempty :=
  let ⟨i, hi⟩ := ab.2
  ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

private def badSwitchIdx {m : ℕ} (ab : BadMonoPair m) : ℕ :=
  ((badSwitchSet ab).min' (badSwitchSet_nonempty ab)).1

private lemma badSwitchIdx_le {m : ℕ} (ab : BadMonoPair m) : badSwitchIdx ab ≤ m :=
  Nat.lt_succ_iff.mp ((badSwitchSet ab).min' (badSwitchSet_nonempty ab)).2

private lemma badSwitchIdx_spec {m : ℕ} (ab : BadMonoPair m) :
    ab.1.2.1 ⟨badSwitchIdx ab, Nat.lt_succ_of_le (badSwitchIdx_le ab)⟩ ≤
      ab.1.1.1 ⟨badSwitchIdx ab, Nat.lt_succ_of_le (badSwitchIdx_le ab)⟩ :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (badSwitchSet_nonempty ab))).2

private lemma badSwitchIdx_min {m : ℕ} (ab : BadMonoPair m) {j : ℕ} (hj : j < badSwitchIdx ab) :
    ab.1.1.1 ⟨j, by have := badSwitchIdx_le ab; lia⟩ <
      ab.1.2.1 ⟨j, by have := badSwitchIdx_le ab; lia⟩ := by
  by_contra hnot
  have hmem : ⟨j, by have := badSwitchIdx_le ab; lia⟩ ∈ badSwitchSet ab :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hnot⟩
  exact not_lt_of_ge (Finset.min'_le _ _ hmem) (Fin.mk_lt_mk.mpr hj)

private def badToCross {m : ℕ} (ab : BadMonoPair m) : MonoSeq5 (m + 2) × MonoSeq5 m :=
  let k := badSwitchIdx ab
  let hk : k ≤ m := badSwitchIdx_le ab
  let u : Fin (m + 2) → Fin 5 := fun i ↦
    if hi : i.1 ≤ k then ab.1.2.1 ⟨i.1, by lia⟩ else ab.1.1.1 ⟨i.1 - 1, by lia⟩
  let v : Fin m → Fin 5 := fun i ↦
    if hi : i.1 < k then ab.1.1.1 ⟨i.1, by lia⟩ else ab.1.2.1 ⟨i.1 + 1, by lia⟩
  have hu : Monotone u := fun i j hij ↦ by
    dsimp only [u]
    split_ifs with hi hj hj
    · exact ab.1.2.2 hij
    · exact (ab.1.2.2 (Fin.mk_le_mk.mpr hi)).trans
        ((badSwitchIdx_spec ab).trans (ab.1.1.2 (Fin.mk_le_mk.mpr (by lia))))
    · exfalso; exact hi (le_trans (Fin.le_iff_val_le_val.mp hij) hj)
    · exact ab.1.1.2 (Fin.mk_le_mk.mpr (by lia))
  have hv : Monotone v := fun i j hij ↦ by
    dsimp only [v]
    split_ifs with hi hj hj
    · exact ab.1.1.2 (Fin.mk_le_mk.mpr hij)
    · exact le_of_lt (lt_of_lt_of_le (badSwitchIdx_min ab hi)
        (ab.1.2.2 (Fin.mk_le_mk.mpr (by lia))))
    · exfalso; exact hi (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hij) hj)
    · exact ab.1.2.2 (Fin.mk_le_mk.mpr (by lia))
  (⟨u, hu⟩, ⟨v, hv⟩)

private lemma badToCross_fst_apply {m : ℕ} (ab : BadMonoPair m) (i : Fin (m + 2)) :
    (badToCross ab).1.1 i =
      if hi : i.1 ≤ badSwitchIdx ab then ab.1.2.1 ⟨i.1, by have := badSwitchIdx_le ab; lia⟩
      else ab.1.1.1 ⟨i.1 - 1, by lia⟩ :=
  by rfl

private lemma badToCross_snd_apply {m : ℕ} (ab : BadMonoPair m) (i : Fin m) :
    (badToCross ab).2.1 i =
      if _hi : i.1 < badSwitchIdx ab then ab.1.1.1 ⟨i.1, by have := badSwitchIdx_le ab; lia⟩
      else ab.1.2.1 ⟨i.1 + 1, by lia⟩ :=
  by rfl

private def crossSwitchSet {m : ℕ} (uv : MonoSeq5 (m + 2) × MonoSeq5 m) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ uv.1.1 ⟨j.1, by lia⟩ ≤ uv.2.1 j

private def crossSwitchIdx {m : ℕ} (uv : MonoSeq5 (m + 2) × MonoSeq5 m) : ℕ :=
  if h : (crossSwitchSet uv).Nonempty then ((crossSwitchSet uv).min' h).1 else m

private lemma crossSwitchIdx_le {m : ℕ} (uv : MonoSeq5 (m + 2) × MonoSeq5 m) :
    crossSwitchIdx uv ≤ m := by
  dsimp only [crossSwitchIdx]
  split_ifs with h
  · exact le_of_lt ((crossSwitchSet uv).min' h).2
  · exact le_rfl

private lemma crossSwitchIdx_min {m : ℕ} (uv : MonoSeq5 (m + 2) × MonoSeq5 m)
    {j : ℕ} (hj : j < crossSwitchIdx uv) :
    uv.2.1 ⟨j, lt_of_lt_of_le hj (crossSwitchIdx_le uv)⟩ <
      uv.1.1 ⟨j, by have := crossSwitchIdx_le uv; lia⟩ := by
  have hjm : j < m := lt_of_lt_of_le hj (crossSwitchIdx_le uv)
  dsimp only [crossSwitchIdx] at hj
  split_ifs at hj with h
  · by_contra hnot
    have hmem : ⟨j, hjm⟩ ∈ crossSwitchSet uv :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hnot⟩
    exact not_lt_of_ge (Finset.min'_le _ _ hmem) (Fin.mk_lt_mk.mpr hj)
  · by_contra hnot
    exact h ⟨⟨j, hjm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hnot⟩⟩

private lemma crossSwitchIdx_spec {m : ℕ} (uv : MonoSeq5 (m + 2) × MonoSeq5 m)
    (hk : crossSwitchIdx uv < m) :
    uv.1.1 ⟨crossSwitchIdx uv, by lia⟩ ≤ uv.2.1 ⟨crossSwitchIdx uv, hk⟩ := by
  dsimp only [crossSwitchIdx] at hk ⊢
  revert hk
  split_ifs with h
  · intro _
    exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · intro hk
    exact absurd hk (lt_irrefl m)

private def crossToBad {m : ℕ} (uv : MonoSeq5 (m + 2) × MonoSeq5 m) : BadMonoPair m :=
  let k := crossSwitchIdx uv
  let hk : k ≤ m := crossSwitchIdx_le uv
  let a : Fin (m + 1) → Fin 5 := fun i ↦
    if hi : i.1 < k then uv.2.1 ⟨i.1, by lia⟩ else uv.1.1 ⟨i.1 + 1, by lia⟩
  let b : Fin (m + 1) → Fin 5 := fun i ↦
    if hi : i.1 ≤ k then uv.1.1 ⟨i.1, by lia⟩ else uv.2.1 ⟨i.1 - 1, by lia⟩
  have ha : Monotone a := fun i j hij ↦ by
    dsimp only [a]
    split_ifs with hi hj hj
    · exact uv.2.2 (Fin.mk_le_mk.mpr hij)
    · exact le_of_lt (lt_of_lt_of_le (crossSwitchIdx_min uv hi)
        (uv.1.2 (Fin.mk_le_mk.mpr (by lia))))
    · exfalso; exact hi (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hij) hj)
    · exact uv.1.2 (Fin.mk_le_mk.mpr (by lia))
  have hb : Monotone b := fun i j hij ↦ by
    dsimp only [b]
    split_ifs with hi hj hj
    · exact uv.1.2 (Fin.mk_le_mk.mpr hij)
    · have hkm : k < m := by lia
      exact (uv.1.2 (Fin.mk_le_mk.mpr hi)).trans
        ((crossSwitchIdx_spec uv hkm).trans (uv.2.2 (Fin.mk_le_mk.mpr (by lia))))
    · exfalso; exact hi (le_trans (Fin.le_iff_val_le_val.mp hij) hj)
    · exact uv.2.2 (Fin.mk_le_mk.mpr (by lia))
  have hbad : ∃ i : Fin (m + 1), b i ≤ a i := by
    refine ⟨⟨k, Nat.lt_succ_of_le hk⟩, ?_⟩
    dsimp only [a, b]
    rw [dite_eq_left le_rfl, dite_eq_right (lt_irrefl k)]
    exact uv.1.2 (Fin.mk_le_mk.mpr (Nat.le_succ k))
  ⟨(⟨a, ha⟩, ⟨b, hb⟩), hbad⟩

private lemma crossToBad_fst_apply {m : ℕ} (uv : MonoSeq5 (m + 2) × MonoSeq5 m)
    (i : Fin (m + 1)) :
    (crossToBad uv).1.1.1 i =
      if hi : i.1 < crossSwitchIdx uv then uv.2.1 ⟨i.1, by have := crossSwitchIdx_le uv; lia⟩
      else uv.1.1 ⟨i.1 + 1, by lia⟩ :=
  by rfl

private lemma crossToBad_snd_apply {m : ℕ} (uv : MonoSeq5 (m + 2) × MonoSeq5 m)
    (i : Fin (m + 1)) :
    (crossToBad uv).1.2.1 i =
      if hi : i.1 ≤ crossSwitchIdx uv then uv.1.1 ⟨i.1, by have := crossSwitchIdx_le uv; lia⟩
      else uv.2.1 ⟨i.1 - 1, by have := crossSwitchIdx_le uv; lia⟩ :=
  by rfl

private def badMonoPairEquiv (m : ℕ) : BadMonoPair m ≃ MonoSeq5 (m + 2) × MonoSeq5 m where
  toFun := badToCross
  invFun := crossToBad
  left_inv ab := by
    have hidx : crossSwitchIdx (badToCross ab) = badSwitchIdx ab := by
      set k := badSwitchIdx ab
      have hk : k ≤ m := badSwitchIdx_le ab
      have hmem_ge : ∀ j ∈ crossSwitchSet (badToCross ab), k ≤ j.1 := fun j hj ↦ by
        by_contra hlt
        rw [not_le] at hlt
        simp only [crossSwitchSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [badToCross_fst_apply, badToCross_snd_apply,
          dite_eq_left (le_of_lt hlt), dite_eq_left hlt] at hj
        exact not_lt_of_ge hj (badSwitchIdx_min ab hlt)
      have hk_mem : ∀ hkm : k < m, ⟨k, hkm⟩ ∈ crossSwitchSet (badToCross ab) := fun hkm ↦ by
        simp only [crossSwitchSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [badToCross_fst_apply, badToCross_snd_apply,
          dite_eq_left le_rfl, dite_eq_right (lt_irrefl k)]
        exact ab.1.2.2 (Fin.mk_le_mk.mpr (Nat.le_succ k))
      dsimp only [crossSwitchIdx]
      split_ifs with h
      · have hle := hmem_ge _ (Finset.min'_mem _ h)
        have hkm : k < m := lt_of_le_of_lt hle ((crossSwitchSet (badToCross ab)).min' h).2
        exact le_antisymm (Fin.mk_le_mk.mp (Finset.min'_le _ _ (hk_mem hkm))) hle
      · by_contra hne
        exact h ⟨⟨k, lt_of_le_of_ne hk (Ne.symm hne)⟩, hk_mem (lt_of_le_of_ne hk (Ne.symm hne))⟩
    refine Subtype.ext (Prod.ext (Subtype.ext (funext fun i ↦ ?_))
      (Subtype.ext (funext fun i ↦ ?_)))
    · change (crossToBad (badToCross ab)).1.1.1 i = ab.1.1.1 i
      rw [crossToBad_fst_apply]
      by_cases hi : i.1 < badSwitchIdx ab
      · rw [dite_eq_left (hidx ▸ hi), badToCross_snd_apply, dite_eq_left hi]
      · rw [dite_eq_right (hidx ▸ hi), badToCross_fst_apply,
          dite_eq_right (show ¬ i.1 + 1 ≤ badSwitchIdx ab by lia)]
        simp
    · change (crossToBad (badToCross ab)).1.2.1 i = ab.1.2.1 i
      rw [crossToBad_snd_apply]
      by_cases hi : i.1 ≤ badSwitchIdx ab
      · rw [dite_eq_left (hidx ▸ hi), badToCross_fst_apply, dite_eq_left hi]
      · rw [dite_eq_right (hidx ▸ hi), badToCross_snd_apply,
          dite_eq_right (show ¬ i.1 - 1 < badSwitchIdx ab by lia)]
        have hpos : 1 ≤ i.1 := by omega
        exact congrArg ab.1.2.1 (Fin.ext (Nat.sub_add_cancel hpos))
  right_inv uv := by
    have hidx : badSwitchIdx (crossToBad uv) = crossSwitchIdx uv := by
      set k := crossSwitchIdx uv
      have hkmem : ⟨k, Nat.lt_succ_of_le (crossSwitchIdx_le uv)⟩ ∈
          badSwitchSet (crossToBad uv) := by
        simp only [badSwitchSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [crossToBad_snd_apply, crossToBad_fst_apply,
          dite_eq_left le_rfl, dite_eq_right (lt_irrefl k)]
        exact uv.1.2 (Fin.mk_le_mk.mpr (Nat.le_succ k))
      refine le_antisymm (Fin.mk_le_mk.mp (Finset.min'_le _ _ hkmem)) ?_
      by_contra hlt
      rw [not_le] at hlt
      have hspec := badSwitchIdx_spec (crossToBad uv)
      rw [crossToBad_snd_apply, crossToBad_fst_apply,
        dite_eq_left (le_of_lt hlt), dite_eq_left hlt] at hspec
      exact not_lt_of_ge hspec (crossSwitchIdx_min uv hlt)
    refine Prod.ext (Subtype.ext (funext fun i ↦ ?_)) (Subtype.ext (funext fun i ↦ ?_))
    · change (badToCross (crossToBad uv)).1.1 i = uv.1.1 i
      rw [badToCross_fst_apply]
      by_cases hi : i.1 ≤ crossSwitchIdx uv
      · rw [dite_eq_left (hidx ▸ hi), crossToBad_snd_apply, dite_eq_left hi]
      · rw [dite_eq_right (hidx ▸ hi), crossToBad_fst_apply,
          dite_eq_right (show ¬ i.1 - 1 < crossSwitchIdx uv by lia)]
        have hpos : 1 ≤ i.1 := by omega
        exact congrArg uv.1.1 (Fin.ext (Nat.sub_add_cancel hpos))
    · change (badToCross (crossToBad uv)).2.1 i = uv.2.1 i
      rw [badToCross_snd_apply]
      by_cases hi : i.1 < crossSwitchIdx uv
      · rw [dite_eq_left (hidx ▸ hi), crossToBad_fst_apply, dite_eq_left hi]
      · rw [dite_eq_right (hidx ▸ hi), crossToBad_snd_apply,
          dite_eq_right (show ¬ i.1 + 1 ≤ crossSwitchIdx uv by lia)]
        simp

/-- Exact LGV / reflection formula for the number of `2 × n` semistandard Young tableaux with
entries in `Fin 5`. -/
theorem card_ssyt2 (n : ℕ) :
    Fintype.card (SSYT2 n) = (n + 4).choose 4 ^ 2 - (n + 5).choose 4 * (n + 3).choose 4 := by
  cases n with
  | zero =>
    let _ : Unique (SSYT2 0) :=
      ⟨⟨⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩, fun T ↦ SSYT2.ext fun i ↦ i.elim0⟩
    simp
  | succ m =>
    classical
    have hsum :
        Fintype.card { ab : MonoPair (m + 1) // ∀ i, ab.1.1 i < ab.2.1 i } +
          Fintype.card (BadMonoPair m) = Fintype.card (MonoPair (m + 1)) := by
      have hbad_eq :
          { ab : MonoPair (m + 1) // ¬ ∀ i, ab.1.1 i < ab.2.1 i } ≃ BadMonoPair m :=
        Equiv.subtypeEquivRight fun ab ↦ by push Not; rfl
      rw [← Fintype.card_congr hbad_eq, ← Fintype.card_sum]
      exact Fintype.card_congr (Equiv.sumCompl _)
    have hgood := Fintype.card_congr (ssyt2EquivGoodPair (m + 1))
    have hbad := Fintype.card_congr (badMonoPairEquiv m)
    rw [Fintype.card_prod, card_monotone_fin5 (m + 2), card_monotone_fin5 m] at hbad
    rw [Fintype.card_prod, card_monotone_fin5 (m + 1), ← sq] at hsum
    rw [← hgood, hbad] at hsum
    exact Nat.eq_sub_of_add_eq hsum

/-- Polynomial factorization identity `144 * |SSYT2 n| = (n+4)(n+3)^2(n+2)^2(n+1)`. -/
theorem mul_card_ssyt2 (n : ℕ) :
    144 * Fintype.card (SSYT2 n) =
      (n + 4) * (n + 3) ^ 2 * (n + 2) ^ 2 * (n + 1) := by
  rw [card_ssyt2]
  have h4 : ∀ m : ℕ, 24 * (m + 4).choose 4 = (m + 4) * (m + 3) * (m + 2) * (m + 1) := by
    intro m
    have hd := Nat.descFactorial_eq_factorial_mul_choose (m + 4) 4
    rw [show Nat.factorial 4 = 24 by decide] at hd
    rw [← hd]
    simp [Nat.descFactorial_succ]; ring
  have hle : (n + 5).choose 4 * (n + 3).choose 4 ≤ (n + 4).choose 4 ^ 2 := by
    have h576 : 576 * ((n + 5).choose 4 * (n + 3).choose 4) ≤ 576 * (n + 4).choose 4 ^ 2 := by
      have hA : 24 * (n + 5).choose 4 = (n + 5) * (n + 4) * (n + 3) * (n + 2) := by
        simpa [add_assoc] using h4 (n + 1)
      have hB : 24 * (n + 3).choose 4 = (n + 3) * (n + 2) * (n + 1) * n := by
        cases n with
        | zero => simp
        | succ k => simpa [add_assoc] using h4 k
      have hC := h4 n
      have lhs_eq :
          576 * ((n + 5).choose 4 * (n + 3).choose 4) =
            (24 * (n + 5).choose 4) * (24 * (n + 3).choose 4) := by ring
      have rhs_eq : 576 * (n + 4).choose 4 ^ 2 = (24 * (n + 4).choose 4) ^ 2 := by ring
      rw [lhs_eq, rhs_eq, hA, hB, hC]
      rw [← Int.ofNat_le]
      push_cast
      have hdiff : ((n : ℤ) + 4) ^ 2 * (n + 3) ^ 2 * (n + 2) ^ 2 * (n + 1) ^ 2 -
          (((n : ℤ) + 5) * (n + 4) * (n + 3) * (n + 2)) *
            (((n : ℤ) + 3) * (n + 2) * (n + 1) * n) =
          4 * ((n : ℤ) + 4) * (n + 3) ^ 2 * (n + 2) ^ 2 * (n + 1) := by ring
      have hpos : (0 : ℤ) ≤ 4 * ((n : ℤ) + 4) * (n + 3) ^ 2 * (n + 2) ^ 2 * (n + 1) := by
        positivity
      linarith
    exact Nat.le_of_mul_le_mul_left h576 (by decide)
  have h576 : 4 * (144 * ((n + 4).choose 4 ^ 2 - (n + 5).choose 4 * (n + 3).choose 4)) =
      4 * ((n + 4) * (n + 3) ^ 2 * (n + 2) ^ 2 * (n + 1)) := by
    zify [hle]
    have hA : (24 * ((n + 5).choose 4 : ℤ)) =
        ((n : ℤ) + 5) * (n + 4) * (n + 3) * (n + 2) := by
      exact_mod_cast (by simpa [add_assoc] using h4 (n + 1))
    have hB : (24 * ((n + 3).choose 4 : ℤ)) =
        ((n : ℤ) + 3) * (n + 2) * (n + 1) * n := by
      cases n with
      | zero => simp
      | succ k => exact_mod_cast (by simpa [add_assoc] using h4 k)
    have hC : (24 * ((n + 4).choose 4 : ℤ)) =
        ((n : ℤ) + 4) * (n + 3) * (n + 2) * (n + 1) := by
      exact_mod_cast h4 n
    calc
      4 * (144 * (((n + 4).choose 4 : ℤ) ^ 2 - (n + 5).choose 4 * (n + 3).choose 4))
        = (24 * ((n + 4).choose 4 : ℤ)) ^ 2 -
            (24 * ((n + 5).choose 4 : ℤ)) * (24 * ((n + 3).choose 4 : ℤ)) := by ring
      _ = (((n : ℤ) + 4) * (n + 3) * (n + 2) * (n + 1)) ^ 2 -
            (((n : ℤ) + 5) * (n + 4) * (n + 3) * (n + 2)) *
              (((n : ℤ) + 3) * (n + 2) * (n + 1) * n) := by rw [hA, hB, hC]
      _ = 4 * (((n : ℤ) + 4) * (n + 3) ^ 2 * (n + 2) ^ 2 * (n + 1)) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by decide) h576

/-- Closed-form polynomial formula for `Fintype.card (SSYT2 n)`. -/
theorem card_ssyt2_eq_poly (n : ℕ) :
    Fintype.card (SSYT2 n) =
      (n + 4) * (n + 3) ^ 2 * (n + 2) ^ 2 * (n + 1) / 144 := by
  rw [← mul_card_ssyt2 n, Nat.mul_div_right _ (by decide)]

/-- Explicit values of `Fintype.card (SSYT2 n)` for `n = 0, 1, 2, 3, 4`. -/
theorem card_ssyt2_small :
    Fintype.card (SSYT2 0) = 1 ∧
      Fintype.card (SSYT2 1) = 10 ∧
      Fintype.card (SSYT2 2) = 50 ∧
      Fintype.card (SSYT2 3) = 175 ∧
      Fintype.card (SSYT2 4) = 490 := by
  simp only [card_ssyt2_eq_poly]
  norm_num

/-! ### 3. Binomial dependency identities and telescoping basis count -/

/-- Integer-indexed binomial coefficient returning `0` on negative bottom indices, avoiding
`ℕ`-subtraction truncation when expressing shifted dependency counts. -/
def intChoose (n : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k then (n.choose k.toNat : ℤ) else 0

@[simp]
theorem intChoose_ofNat (n k : ℕ) : intChoose n (k : ℤ) = (n.choose k : ℤ) := by
  simp [intChoose]

@[simp]
theorem intChoose_neg {n : ℕ} {k : ℤ} (hk : k < 0) : intChoose n k = 0 := by
  simp [intChoose, not_le.mpr hk]

private lemma choose_symm_sub {k a b : ℕ} (hk : b ≤ k) :
    ((k + a).choose (k - b) : ℤ) = ((k + a).choose (a + b) : ℤ) := by
  have h1 : k - b ≤ k + a := by lia
  have h2 : k + a - (k - b) = a + b := by lia
  rw [← Nat.choose_symm h1, h2]

private lemma choose_symm_self (k a : ℕ) :
    ((k + a).choose k : ℤ) = ((k + a).choose a : ℤ) := by
  rw [add_comm k a, Nat.choose_symm_add]

private lemma choose_expand_1 (n j : ℕ) :
    ((n + 1).choose (j + 1) : ℤ) = (n.choose j : ℤ) + (n.choose (j + 1) : ℤ) := by
  exact_mod_cast Nat.choose_succ_succ n j

private lemma choose_expand_2 (n j : ℕ) :
    ((n + 2).choose (j + 2) : ℤ) =
      (n.choose j : ℤ) + 2 * (n.choose (j + 1) : ℤ) + (n.choose (j + 2) : ℤ) := by
  rw [show n + 2 = (n + 1) + 1 by ring, show j + 2 = (j + 1) + 1 by ring]
  rw [choose_expand_1, choose_expand_1, choose_expand_1]
  ring

private lemma choose_expand_3 (n j : ℕ) :
    ((n + 3).choose (j + 3) : ℤ) =
      (n.choose j : ℤ) + 3 * (n.choose (j + 1) : ℤ) +
        3 * (n.choose (j + 2) : ℤ) + (n.choose (j + 3) : ℤ) := by
  rw [show n + 3 = (n + 2) + 1 by ring, show j + 3 = (j + 2) + 1 by ring]
  rw [choose_expand_1, choose_expand_2, choose_expand_2]
  ring

private lemma choose_expand_4 (n j : ℕ) :
    ((n + 4).choose (j + 4) : ℤ) =
      (n.choose j : ℤ) + 4 * (n.choose (j + 1) : ℤ) + 6 * (n.choose (j + 2) : ℤ) +
        4 * (n.choose (j + 3) : ℤ) + (n.choose (j + 4) : ℤ) := by
  rw [show n + 4 = (n + 3) + 1 by ring, show j + 4 = (j + 3) + 1 by ring]
  rw [choose_expand_1, choose_expand_3, choose_expand_3]
  ring

/-- Equality between the intermediate and polynomial binomial forms of the same-order
dependency count for all `k ≥ 1`. -/
theorem sameOrderDeps_mid_eq_right (k : ℕ) (hk : 1 ≤ k) :
    ((k + 7).choose (k - 1) : ℤ) + (k + 6).choose (k - 1) -
        3 * (k + 5).choose (k - 1) + (k + 4).choose (k - 1) =
      (k + 8).choose k - 4 * (k + 6).choose k + 4 * (k + 5).choose k - (k + 4).choose k := by
  rw [choose_symm_sub (a := 7) hk, choose_symm_sub (a := 6) hk,
    choose_symm_sub (a := 5) hk, choose_symm_sub (a := 4) hk]
  rw [choose_symm_self k 8, choose_symm_self k 6, choose_symm_self k 5, choose_symm_self k 4]
  set n := k + 4
  rw [show k + 7 = n + 3 by lia, show k + 6 = n + 2 by lia, show k + 5 = n + 1 by lia,
    show k + 8 = n + 4 by lia]
  rw [choose_expand_3 n 5, choose_expand_2 n 5, choose_expand_1 n 5]
  rw [choose_expand_4 n 4, choose_expand_2 n 4, choose_expand_1 n 4]
  ring

/-- Equality between the left and intermediate binomial forms of the same-order dependency
count for `k ≥ 4`. -/
theorem sameOrderDeps_left_eq_mid (k : ℕ) (hk : 4 ≤ k) :
    2 * ((k + 6).choose (k - 2) : ℤ) - (k + 4).choose (k - 4) =
      (k + 7).choose (k - 1) + (k + 6).choose (k - 1) -
        3 * (k + 5).choose (k - 1) + (k + 4).choose (k - 1) := by
  have hk1 : 1 ≤ k := by lia
  have hk2 : 2 ≤ k := by lia
  rw [choose_symm_sub (a := 6) hk2, choose_symm_sub (a := 4) hk]
  rw [choose_symm_sub (a := 7) hk1, choose_symm_sub (a := 6) hk1,
    choose_symm_sub (a := 5) hk1, choose_symm_sub (a := 4) hk1]
  set n := k + 4
  rw [show k + 6 = n + 2 by lia, show k + 7 = n + 3 by lia, show k + 5 = n + 1 by lia]
  rw [choose_expand_2 n 6, choose_expand_3 n 5, choose_expand_2 n 5, choose_expand_1 n 5]
  ring

/-- Full three-way same-order dependency binomial identity for `k ≥ 4`. -/
theorem sameOrderDeps_eq (k : ℕ) (hk : 4 ≤ k) :
    2 * ((k + 6).choose (k - 2) : ℤ) - (k + 4).choose (k - 4) =
        (k + 7).choose (k - 1) + (k + 6).choose (k - 1) -
          3 * (k + 5).choose (k - 1) + (k + 4).choose (k - 1) ∧
      ((k + 7).choose (k - 1) : ℤ) + (k + 6).choose (k - 1) -
          3 * (k + 5).choose (k - 1) + (k + 4).choose (k - 1) =
        (k + 8).choose k - 4 * (k + 6).choose k + 4 * (k + 5).choose k - (k + 4).choose k :=
  ⟨sameOrderDeps_left_eq_mid k hk, sameOrderDeps_mid_eq_right k (by lia)⟩

/-- Truncation-free same-order dependency identity over `ℤ` for all `k : ℕ`. -/
theorem sameOrderDeps_intChoose (k : ℕ) :
    2 * intChoose (k + 6) ((k : ℤ) - 2) - intChoose (k + 4) ((k : ℤ) - 4) =
        intChoose (k + 7) ((k : ℤ) - 1) + intChoose (k + 6) ((k : ℤ) - 1) -
          3 * intChoose (k + 5) ((k : ℤ) - 1) + intChoose (k + 4) ((k : ℤ) - 1) ∧
      intChoose (k + 7) ((k : ℤ) - 1) + intChoose (k + 6) ((k : ℤ) - 1) -
          3 * intChoose (k + 5) ((k : ℤ) - 1) + intChoose (k + 4) ((k : ℤ) - 1) =
        (k + 8).choose k - 4 * (k + 6).choose k + 4 * (k + 5).choose k - (k + 4).choose k := by
  rcases Nat.lt_or_ge k 4 with hk | hk
  · rcases k with _ | _ | _ | _ | k
    · decide
    · decide
    · decide
    · decide
    · omega
  · rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
      show (k : ℤ) - 2 = ((k - 2 : ℕ) : ℤ) by omega,
      show (k : ℤ) - 4 = ((k - 4 : ℕ) : ℤ) by omega]
    simp only [intChoose_ofNat]
    exact sameOrderDeps_eq k hk

/-- Explicit same-order dependency counts `2, 18, 89, 321, 945` for `k = 2, 3, 4, 5, 6`. -/
theorem sameOrderDeps_values :
    let poly : ℕ → ℤ := fun k ↦
      (k + 8).choose k - 4 * (k + 6).choose k + 4 * (k + 5).choose k - (k + 4).choose k
    poly 2 = 2 ∧ poly 3 = 18 ∧ poly 4 = 89 ∧ poly 5 = 321 ∧ poly 6 = 945 ∧
      2 * ((2 + 6).choose (2 - 2) : ℤ) = 2 ∧
      2 * ((3 + 6).choose (3 - 2) : ℤ) = 18 ∧
      2 * ((4 + 6).choose (4 - 2) : ℤ) - (4 + 4).choose (4 - 4) = 89 ∧
      2 * ((5 + 6).choose (5 - 2) : ℤ) - (5 + 4).choose (5 - 4) = 321 ∧
      2 * ((6 + 6).choose (6 - 2) : ℤ) - (6 + 4).choose (6 - 4) = 945 := by
  decide

/-- Equality between the intermediate and polynomial binomial forms of the mixed-order
dependency count for all `k ≥ 1`. -/
theorem mixedOrderDeps_mid_eq_right (k : ℕ) (hk : 1 ≤ k) :
    4 * ((k + 5).choose (k - 1) : ℤ) - (k + 4).choose (k - 1) =
      4 * (k + 6).choose k - 5 * (k + 5).choose k + (k + 4).choose k := by
  rw [choose_symm_sub (a := 5) hk, choose_symm_sub (a := 4) hk]
  rw [choose_symm_self k 6, choose_symm_self k 5, choose_symm_self k 4]
  set n := k + 4
  rw [show k + 5 = n + 1 by lia, show k + 6 = n + 2 by lia]
  rw [choose_expand_1 n 5, choose_expand_2 n 4, choose_expand_1 n 4]
  ring

/-- Equality between the left and intermediate binomial forms of the mixed-order dependency
count for `k ≥ 4`. -/
theorem mixedOrderDeps_left_eq_mid (k : ℕ) (hk : 4 ≤ k) :
    3 * ((k + 7).choose (k - 1) : ℤ) - 5 * (k + 6).choose (k - 2) +
        (k + 5).choose (k - 3) + (k + 4).choose (k - 4) =
      4 * (k + 5).choose (k - 1) - (k + 4).choose (k - 1) := by
  have hk1 : 1 ≤ k := by lia
  have hk2 : 2 ≤ k := by lia
  have hk3 : 3 ≤ k := by lia
  rw [choose_symm_sub (a := 7) hk1, choose_symm_sub (a := 6) hk2,
    choose_symm_sub (a := 5) hk3, choose_symm_sub (a := 4) hk]
  rw [choose_symm_sub (a := 5) hk1, choose_symm_sub (a := 4) hk1]
  set n := k + 4
  rw [show k + 7 = n + 3 by lia, show k + 6 = n + 2 by lia, show k + 5 = n + 1 by lia]
  rw [choose_expand_3 n 5, choose_expand_2 n 6, choose_expand_1 n 7, choose_expand_1 n 5]
  ring

/-- Full three-way mixed-order dependency binomial identity for `k ≥ 4`. -/
theorem mixedOrderDeps_eq (k : ℕ) (hk : 4 ≤ k) :
    3 * ((k + 7).choose (k - 1) : ℤ) - 5 * (k + 6).choose (k - 2) +
          (k + 5).choose (k - 3) + (k + 4).choose (k - 4) =
        4 * (k + 5).choose (k - 1) - (k + 4).choose (k - 1) ∧
      4 * ((k + 5).choose (k - 1) : ℤ) - (k + 4).choose (k - 1) =
        4 * (k + 6).choose k - 5 * (k + 5).choose k + (k + 4).choose k :=
  ⟨mixedOrderDeps_left_eq_mid k hk, mixedOrderDeps_mid_eq_right k (by lia)⟩

/-- Truncation-free mixed-order dependency identity over `ℤ` for all `k ≥ 1`. -/
theorem mixedOrderDeps_intChoose (k : ℕ) (hk : 1 ≤ k) :
    3 * intChoose (k + 7) ((k : ℤ) - 1) - 5 * intChoose (k + 6) ((k : ℤ) - 2) +
          intChoose (k + 5) ((k : ℤ) - 3) + intChoose (k + 4) ((k : ℤ) - 4) =
        4 * intChoose (k + 5) ((k : ℤ) - 1) - intChoose (k + 4) ((k : ℤ) - 1) ∧
      4 * intChoose (k + 5) ((k : ℤ) - 1) - intChoose (k + 4) ((k : ℤ) - 1) =
        4 * (k + 6).choose k - 5 * (k + 5).choose k + (k + 4).choose k := by
  rcases Nat.lt_or_ge k 4 with hk4 | hk4
  · rcases k with _ | _ | _ | _ | k
    · omega
    · decide
    · decide
    · decide
    · omega
  · rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
      show (k : ℤ) - 2 = ((k - 2 : ℕ) : ℤ) by omega,
      show (k : ℤ) - 3 = ((k - 3 : ℕ) : ℤ) by omega,
      show (k : ℤ) - 4 = ((k - 4 : ℕ) : ℤ) by omega]
    simp only [intChoose_ofNat]
    exact mixedOrderDeps_eq k hk4

/-- Explicit mixed-order dependency counts `3, 22, 91, 280, 714` (corresponding to orders
`2..6`, i.e., `k = 1..5` in the shifted polynomial, including `k = 2, 3` small-order checks). -/
theorem mixedOrderDeps_small_values :
    let mid : ℕ → ℤ := fun k ↦ 4 * ((k + 5).choose (k - 1) : ℤ) - (k + 4).choose (k - 1)
    let poly : ℕ → ℤ := fun k ↦ 4 * (k + 6).choose k - 5 * (k + 5).choose k + (k + 4).choose k
    mid 1 = 3 ∧ poly 1 = 3 ∧
      mid 2 = 22 ∧ poly 2 = 22 ∧
      mid 3 = 91 ∧ poly 3 = 91 ∧
      mid 4 = 280 ∧ poly 4 = 280 ∧
      mid 5 = 714 ∧ poly 5 = 714 ∧
      3 * ((1 + 7).choose (1 - 1) : ℤ) = 3 ∧
      3 * ((2 + 7).choose (2 - 1) : ℤ) - 5 * (2 + 6).choose (2 - 2) = 22 ∧
      3 * ((3 + 7).choose (3 - 1) : ℤ) - 5 * (3 + 6).choose (3 - 2) +
        (3 + 5).choose (3 - 3) = 91 := by
  decide

private lemma hockeyStick_add_choose (n r : ℕ) :
    (∑ k ∈ Finset.range (n + 1), ((k + r).choose k : ℤ)) = ((n + r + 1).choose (r + 1) : ℤ) := by
  have hnat : ∑ k ∈ Finset.range (n + 1), (k + r).choose k = (n + r + 1).choose (r + 1) := by
    calc
      ∑ k ∈ Finset.range (n + 1), (k + r).choose k
        = ∑ k ∈ Finset.range (n + 1), (k + r).choose r := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [add_comm k r, Nat.choose_symm_add]
      _ = (n + r + 1).choose (r + 1) := Nat.sum_range_add_choose n r
  exact_mod_cast hnat

private lemma hockeyStick_pred_choose {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (∑ k ∈ Finset.range n, ((k + r).choose k : ℤ)) = ((n + r).choose (r + 1) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 1 + r = m + r + 1 by ring]
  exact hockeyStick_add_choose m r

/-- Telescoping identity for the basis dimension `N(n)` (`n ≥ 1`): subtracting the mixed-order
and same-order dependency sums from the total combinations with repetition reduces via the
hockey-stick identity to `5 * (n + 5).choose (n - 1) + (n + 4).choose n`. -/
theorem basisCount_telescoping (n : ℕ) (hn : 1 ≤ n) :
    ((∑ k ∈ Finset.range (n + 1), ((k + 8).choose k : ℤ)) -
          ∑ k ∈ Finset.range n,
            (4 * (k + 6).choose k - 5 * (k + 5).choose k + (k + 4).choose k : ℤ) -
          ∑ k ∈ Finset.range (n + 1),
            ((k + 8).choose k - 4 * (k + 6).choose k +
              4 * (k + 5).choose k - (k + 4).choose k : ℤ) =
        - ∑ k ∈ Finset.range n,
            (4 * (k + 6).choose k - 5 * (k + 5).choose k + (k + 4).choose k : ℤ) -
          ∑ k ∈ Finset.range (n + 1),
            (-4 * (k + 6).choose k + 4 * (k + 5).choose k - (k + 4).choose k : ℤ)) ∧
      (- ∑ k ∈ Finset.range n,
            (4 * (k + 6).choose k - 5 * (k + 5).choose k + (k + 4).choose k : ℤ) -
          ∑ k ∈ Finset.range (n + 1),
            (-4 * (k + 6).choose k + 4 * (k + 5).choose k - (k + 4).choose k : ℤ) =
        -4 * (n + 6).choose 7 + 5 * (n + 5).choose 6 - (n + 4).choose 5 +
          4 * (n + 7).choose 7 - 4 * (n + 6).choose 6 + (n + 5).choose 5) ∧
      (-4 * ((n + 6).choose 7 : ℤ) + 5 * (n + 5).choose 6 - (n + 4).choose 5 +
          4 * (n + 7).choose 7 - 4 * (n + 6).choose 6 + (n + 5).choose 5 =
        5 * (n + 5).choose (n - 1) + (n + 4).choose n) := by
  have hstep1 :
      (∑ k ∈ Finset.range (n + 1), ((k + 8).choose k : ℤ)) -
          ∑ k ∈ Finset.range n,
            (4 * (k + 6).choose k - 5 * (k + 5).choose k + (k + 4).choose k : ℤ) -
          ∑ k ∈ Finset.range (n + 1),
            ((k + 8).choose k - 4 * (k + 6).choose k +
              4 * (k + 5).choose k - (k + 4).choose k : ℤ) =
        - ∑ k ∈ Finset.range n,
            (4 * (k + 6).choose k - 5 * (k + 5).choose k + (k + 4).choose k : ℤ) -
          ∑ k ∈ Finset.range (n + 1),
            (-4 * (k + 6).choose k + 4 * (k + 5).choose k - (k + 4).choose k : ℤ) := by
    have hsplit :
        ∑ k ∈ Finset.range (n + 1),
          ((k + 8).choose k - 4 * (k + 6).choose k +
            4 * (k + 5).choose k - (k + 4).choose k : ℤ) =
          (∑ k ∈ Finset.range (n + 1), ((k + 8).choose k : ℤ)) +
            ∑ k ∈ Finset.range (n + 1),
              (-4 * (k + 6).choose k + 4 * (k + 5).choose k - (k + 4).choose k : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsplit]
    ring
  have hstep2 :
      - ∑ k ∈ Finset.range n,
          (4 * (k + 6).choose k - 5 * (k + 5).choose k + (k + 4).choose k : ℤ) -
        ∑ k ∈ Finset.range (n + 1),
          (-4 * (k + 6).choose k + 4 * (k + 5).choose k - (k + 4).choose k : ℤ) =
        -4 * (n + 6).choose 7 + 5 * (n + 5).choose 6 - (n + 4).choose 5 +
          4 * (n + 7).choose 7 - 4 * (n + 6).choose 6 + (n + 5).choose 5 := by
    have hs1 :
        ∑ k ∈ Finset.range n,
          (4 * (k + 6).choose k - 5 * (k + 5).choose k + (k + 4).choose k : ℤ) =
          4 * (∑ k ∈ Finset.range n, ((k + 6).choose k : ℤ)) -
            5 * (∑ k ∈ Finset.range n, ((k + 5).choose k : ℤ)) +
            ∑ k ∈ Finset.range n, ((k + 4).choose k : ℤ) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hs2 :
        ∑ k ∈ Finset.range (n + 1),
          (-4 * (k + 6).choose k + 4 * (k + 5).choose k - (k + 4).choose k : ℤ) =
          (-4) * (∑ k ∈ Finset.range (n + 1), ((k + 6).choose k : ℤ)) +
            4 * (∑ k ∈ Finset.range (n + 1), ((k + 5).choose k : ℤ)) -
            ∑ k ∈ Finset.range (n + 1), ((k + 4).choose k : ℤ) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hs1, hs2]
    rw [hockeyStick_pred_choose hn 6, hockeyStick_pred_choose hn 5,
      hockeyStick_pred_choose hn 4, hockeyStick_add_choose n 6,
      hockeyStick_add_choose n 5, hockeyStick_add_choose n 4]
    ring
  have hstep3 :
      -4 * ((n + 6).choose 7 : ℤ) + 5 * (n + 5).choose 6 - (n + 4).choose 5 +
          4 * (n + 7).choose 7 - 4 * (n + 6).choose 6 + (n + 5).choose 5 =
        5 * (n + 5).choose (n - 1) + (n + 4).choose n := by
    rw [choose_symm_sub (a := 5) hn, choose_symm_self n 4]
    have hp1 : ((n + 7).choose 7 : ℤ) = ((n + 6).choose 6 : ℤ) + ((n + 6).choose 7 : ℤ) :=
      choose_expand_1 (n + 6) 6
    have hp2 : ((n + 5).choose 5 : ℤ) = ((n + 4).choose 4 : ℤ) + ((n + 4).choose 5 : ℤ) :=
      choose_expand_1 (n + 4) 4
    rw [hp1, hp2]
    ring
  exact ⟨hstep1, hstep2, hstep3⟩

/-- Polynomial equality `5 * (n + 5).choose (n - 1) + (n + 4).choose n =
(n + 4) * (n + 3)^2 * (n + 2)^2 * (n + 1) / 144` for `n ≥ 1`. -/
theorem basisCount_eq_poly (n : ℕ) (hn : 1 ≤ n) :
    5 * (n + 5).choose (n - 1) + (n + 4).choose n =
      (n + 4) * (n + 3) ^ 2 * (n + 2) ^ 2 * (n + 1) / 144 := by
  have hsym1 : (n + 5).choose (n - 1) = (n + 5).choose 6 := by
    have h1 : n - 1 ≤ n + 5 := by lia
    have h2 : n + 5 - (n - 1) = 6 := by lia
    rw [← Nat.choose_symm h1, h2]
  have hsym2 : (n + 4).choose n = (n + 4).choose 4 := by
    rw [add_comm n 4, Nat.choose_symm_add]
  rw [hsym1, hsym2]
  have hd6 := Nat.descFactorial_eq_factorial_mul_choose (n + 5) 6
  have hd4 := Nat.descFactorial_eq_factorial_mul_choose (n + 4) 4
  rw [show Nat.factorial 6 = 720 by decide] at hd6
  rw [show Nat.factorial 4 = 24 by decide] at hd4
  have hmul6 : 720 * (n + 5).choose 6 =
      (n + 5) * (n + 4) * (n + 3) * (n + 2) * (n + 1) * n := by
    rw [← hd6]
    simp [Nat.descFactorial_succ]; ring
  have hmul4 : 24 * (n + 4).choose 4 = (n + 4) * (n + 3) * (n + 2) * (n + 1) := by
    rw [← hd4]
    simp [Nat.descFactorial_succ]; ring
  have h144 : 144 * (5 * (n + 5).choose 6 + (n + 4).choose 4) =
      (n + 4) * (n + 3) ^ 2 * (n + 2) ^ 2 * (n + 1) := by
    calc
      144 * (5 * (n + 5).choose 6 + (n + 4).choose 4)
        = 720 * (n + 5).choose 6 + 6 * (24 * (n + 4).choose 4) := by ring
      _ = (n + 5) * (n + 4) * (n + 3) * (n + 2) * (n + 1) * n +
            6 * ((n + 4) * (n + 3) * (n + 2) * (n + 1)) := by rw [hmul6, hmul4]
      _ = (n + 4) * (n + 3) ^ 2 * (n + 2) ^ 2 * (n + 1) := by ring
  rw [← h144, Nat.mul_div_right _ (by decide)]

/-- The dependency-count basis formula equals `Fintype.card (SSYT2 n)` for all `n ≥ 1`. -/
theorem basisCount_eq_card_ssyt2 (n : ℕ) (hn : 1 ≤ n) :
    5 * (n + 5).choose (n - 1) + (n + 4).choose n = Fintype.card (SSYT2 n) := by
  rw [basisCount_eq_poly n hn, card_ssyt2_eq_poly n]

/-- Explicit values of `N(n)` for `n = 1, 2, 3, 4`: `10, 50, 175, 490`. -/
theorem basisCount_values :
    (5 * (1 + 5).choose (1 - 1) + (1 + 4).choose 1 = 10) ∧
      (5 * (2 + 5).choose (2 - 1) + (2 + 4).choose 2 = 50) ∧
      (5 * (3 + 5).choose (3 - 1) + (3 + 4).choose 3 = 175) ∧
      (5 * (4 + 5).choose (4 - 1) + (4 + 4).choose 4 = 490) := by
  decide

/-! ### 4. Generic `2 × 5` minor polynomial independence and `[I₂ | Q]` chart -/

noncomputable section

open MvPolynomial

/-- The `2 × 2` minor `x_{0,a} x_{1,b} - x_{0,b} x_{1,a}` in `MvPolynomial (Fin 2 × Fin 5) K`
for a Plücker pair `p = (a, b)` with `a < b`. -/
def genericMinor {K : Type*} [CommRing K] (p : PluckerPair) :
    MvPolynomial (Fin 2 × Fin 5) K :=
  X (0, p.1.1) * X (1, p.1.2) - X (0, p.1.2) * X (1, p.1.1)

theorem genericMinor_def {K : Type*} [CommRing K] (p : PluckerPair) :
    genericMinor (K := K) p = X (0, p.1.1) * X (1, p.1.2) - X (0, p.1.2) * X (1, p.1.1) :=
  by rfl

/-- The standard monomial product `∏ i, genericMinor (T.1 i)` associated with a two-row
semistandard Young tableau `T : SSYT2 n`. -/
def ssytGenericProd {K : Type*} [CommRing K] {n : ℕ} (T : SSYT2 n) :
    MvPolynomial (Fin 2 × Fin 5) K :=
  ∏ i : Fin n, genericMinor (T.1 i)

theorem ssytGenericProd_def {K : Type*} [CommRing K] {n : ℕ} (T : SSYT2 n) :
    ssytGenericProd (K := K) T = ∏ i : Fin n, genericMinor (T.1 i) :=
  by rfl

private def diagExp (p : PluckerPair) : (Fin 2 × Fin 5) →₀ ℕ :=
  Finsupp.single (0, p.1.1) 1 + Finsupp.single (1, p.1.2) 1

private def offExp (p : PluckerPair) : (Fin 2 × Fin 5) →₀ ℕ :=
  Finsupp.single (0, p.1.2) 1 + Finsupp.single (1, p.1.1) 1

/-- The diagonal exponent vector `∑ i, (e_{(0, a_i)} + e_{(1, b_i)})` of `T : SSYT2 n`. -/
def diagMonomial {n : ℕ} (T : SSYT2 n) : (Fin 2 × Fin 5) →₀ ℕ :=
  ∑ i : Fin n, (Finsupp.single (0, (T.1 i).1.1) 1 + Finsupp.single (1, (T.1 i).1.2) 1)

theorem diagMonomial_def {n : ℕ} (T : SSYT2 n) :
    diagMonomial T =
      ∑ i : Fin n, (Finsupp.single (0, (T.1 i).1.1) 1 + Finsupp.single (1, (T.1 i).1.2) 1) :=
  by rfl

/-- Column-decreasing weight `∑_{(r,c)} (if r = 0 then 5 - c.val else 0) * m (r, c)`. -/
def monomialWeight (m : (Fin 2 × Fin 5) →₀ ℕ) : ℕ :=
  m.sum (fun rc e ↦ (if rc.1 = 0 then 5 - rc.2.1 else 0) * e)

theorem monomialWeight_def (m : (Fin 2 × Fin 5) →₀ ℕ) :
    monomialWeight m = m.sum (fun rc e ↦ (if rc.1 = 0 then 5 - rc.2.1 else 0) * e) :=
  by rfl

private lemma monomialWeight_add (m₁ m₂ : (Fin 2 × Fin 5) →₀ ℕ) :
    monomialWeight (m₁ + m₂) = monomialWeight m₁ + monomialWeight m₂ := by
  classical
  simp only [monomialWeight]
  exact Finsupp.sum_add_index' (fun _ ↦ Nat.mul_zero _) (fun _ _ _ ↦ Nat.mul_add _ _ _)

private lemma monomialWeight_single (rc : Fin 2 × Fin 5) (e : ℕ) :
    monomialWeight (Finsupp.single rc e) = (if rc.1 = 0 then 5 - rc.2.1 else 0) * e := by
  simp [monomialWeight]

private lemma offExp_weight_lt_diagExp (p : PluckerPair) :
    monomialWeight (offExp p) < monomialWeight (diagExp p) := by
  simp only [offExp, diagExp, monomialWeight_add, monomialWeight_single, ↓reduceIte,
    one_ne_zero, mul_one, add_zero]
  have hlt : p.1.1.1 < p.1.2.1 := p.2
  have hb : p.1.2.1 < 5 := p.1.2.2
  omega

private lemma monotone_eq_of_count_eq {n : ℕ} {f g : Fin n → Fin 5}
    (hf : Monotone f) (hg : Monotone g)
    (hcnt : ∀ c : Fin 5,
      (Finset.univ.filter fun i : Fin n ↦ f i = c).card =
        (Finset.univ.filter fun i : Fin n ↦ g i = c).card) :
    f = g := by
  have hle : ∀ (h : Fin n → Fin 5), Monotone h → ∀ i (c : Fin 5),
      h i ≤ c ↔ i.1 < (Finset.univ.filter fun j : Fin n ↦ h j ≤ c).card := by
    intro h hh i c
    constructor
    · intro hic
      have hsub : (Finset.univ.filter fun j : Fin n ↦ j ≤ i) ⊆
          (Finset.univ.filter fun j : Fin n ↦ h j ≤ c) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, (hh hj.2).trans hic⟩
      have hcard := Finset.card_le_card hsub
      have hinit : (Finset.univ.filter fun j : Fin n ↦ j ≤ i).card = i.1 + 1 := by
        rw [show (Finset.univ.filter fun j : Fin n ↦ j ≤ i) = Finset.Iic i from by ext; simp]
        rw [Fin.card_Iic]
      lia
    · intro hlt
      by_contra hnot
      have hci : c < h i := lt_of_not_ge hnot
      have hsub : (Finset.univ.filter fun j : Fin n ↦ h j ≤ c) ⊆
          (Finset.univ.filter fun j : Fin n ↦ j < i) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hji
        exact not_lt_of_ge ((hh (not_lt.mp hji)).trans hj.2) hci
      have hcard := Finset.card_le_card hsub
      have hinit : (Finset.univ.filter fun j : Fin n ↦ j < i).card = i.1 := by
        rw [show (Finset.univ.filter fun j : Fin n ↦ j < i) = Finset.Iio i from by ext; simp]
        rw [Fin.card_Iio]
      lia
  have hcum : ∀ c : Fin 5,
      (Finset.univ.filter fun j : Fin n ↦ f j ≤ c).card =
        (Finset.univ.filter fun j : Fin n ↦ g j ≤ c).card := by
    intro c
    have hpart : ∀ h : Fin n → Fin 5,
        (Finset.univ.filter fun j : Fin n ↦ h j ≤ c).card =
          ∑ x ∈ Finset.Iic c, (Finset.univ.filter fun j : Fin n ↦ h j = x).card := by
      intro h
      rw [← Finset.card_biUnion]
      · congr 1; ext j; simp
      · intro x _ y _ hxy
        exact Finset.disjoint_left.mpr fun j hj1 hj2 ↦ hxy (by simp_all)
    rw [hpart f, hpart g]
    exact Finset.sum_congr rfl fun x _ ↦ hcnt x
  apply funext
  intro i
  refine le_antisymm ?_ ?_
  · rw [hle f hf i (g i), hcum (g i), ← hle g hg i (g i)]
  · rw [hle g hg i (f i), ← hcum (f i), ← hle f hf i (f i)]

/-- Different tableaux in `SSYT2 n` have distinct diagonal monomials `diagMonomial`. -/
theorem diagMonomial_injective (n : ℕ) : Function.Injective (diagMonomial (n := n)) := by
  intro T₁ T₂ heq
  have hcount : ∀ r : Fin 2, ∀ c : Fin 5,
      (Finset.univ.filter fun i : Fin n ↦
        (if r = 0 then (T₁.1 i).1.1 else (T₁.1 i).1.2) = c).card =
        (Finset.univ.filter fun i : Fin n ↦
          (if r = 0 then (T₂.1 i).1.1 else (T₂.1 i).1.2) = c).card := by
    intro r c
    have heval : (diagMonomial T₁) (r, c) = (diagMonomial T₂) (r, c) :=
      congr_arg (fun m ↦ m (r, c)) heq
    have hsum : ∀ T : SSYT2 n, (diagMonomial T) (r, c) =
        (Finset.univ.filter fun i : Fin n ↦
          (if r = 0 then (T.1 i).1.1 else (T.1 i).1.2) = c).card := by
      intro T
      rw [diagMonomial_def, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      fin_cases r <;> simp [Finsupp.single_apply, Prod.ext_iff, eq_comm]
    rwa [hsum T₁, hsum T₂] at heval
  have hrow0 := monotone_eq_of_count_eq T₁.2.1 T₂.2.1 (by simpa using hcount 0)
  have hrow1 := monotone_eq_of_count_eq T₁.2.2 T₂.2.2 (by simpa using hcount 1)
  ext i
  · exact congr_arg Fin.val (congr_fun hrow0 i)
  · exact congr_arg Fin.val (congr_fun hrow1 i)

private def IsWeightedLead {K : Type*} [CommRing K]
    (p : MvPolynomial (Fin 2 × Fin 5) K) (d : (Fin 2 × Fin 5) →₀ ℕ) : Prop :=
  p.coeff d = 1 ∧ ∀ m, p.coeff m ≠ 0 → m ≠ d → monomialWeight m < monomialWeight d

private lemma isWeightedLead_one {K : Type*} [CommRing K] :
    IsWeightedLead (1 : MvPolynomial (Fin 2 × Fin 5) K) 0 := by
  refine ⟨by simp, fun m hm hne ↦ ?_⟩
  exfalso
  rw [coeff_one] at hm
  split_ifs at hm with h0
  · exact hne h0.symm
  · exact hm rfl

private lemma isWeightedLead_genericMinor {K : Type*} [CommRing K]
    (p : PluckerPair) : IsWeightedLead (genericMinor (K := K) p) (diagExp p) := by
  have hwt := offExp_weight_lt_diagExp p
  have hne : offExp p ≠ diagExp p := fun h ↦ by rw [h] at hwt; exact lt_irrefl _ hwt
  have hgm : genericMinor (K := K) p = monomial (diagExp p) 1 - monomial (offExp p) 1 := by
    simp only [genericMinor_def, diagExp, offExp, X, monomial_mul_monomial, mul_one]
  rw [hgm]
  refine ⟨?_, fun m hm hmd ↦ ?_⟩
  · simp [coeff_monomial, hne]
  · simp only [coeff_sub, coeff_monomial] at hm
    by_cases h2 : offExp p = m
    · rw [← h2]; exact hwt
    · simp [hmd.symm, h2] at hm

private lemma isWeightedLead_mul {K : Type*} [CommRing K]
    {p q : MvPolynomial (Fin 2 × Fin 5) K} {d₁ d₂ : (Fin 2 × Fin 5) →₀ ℕ}
    (hp : IsWeightedLead p d₁) (hq : IsWeightedLead q d₂) :
    IsWeightedLead (p * q) (d₁ + d₂) := by
  have hle_p : ∀ m, p.coeff m ≠ 0 → monomialWeight m ≤ monomialWeight d₁ := fun m hm ↦ by
    by_cases h : m = d₁
    · rw [h]
    · exact le_of_lt (hp.2 m hm h)
  have hle_q : ∀ m, q.coeff m ≠ 0 → monomialWeight m ≤ monomialWeight d₂ := fun m hm ↦ by
    by_cases h : m = d₂
    · rw [h]
    · exact le_of_lt (hq.2 m hm h)
  constructor
  · rw [coeff_mul]
    rw [Finset.sum_eq_single (d₁, d₂)
      (fun x hx hne ↦ by
        rcases x with ⟨a, b⟩
        rw [Finset.mem_antidiagonal] at hx
        by_cases hpz : p.coeff a = 0
        · rw [hpz, zero_mul]
        · by_cases hqz : q.coeff b = 0
          · rw [hqz, mul_zero]
          · exfalso
            have hwa := hle_p a hpz
            have hwb := hle_q b hqz
            have hsum : monomialWeight a + monomialWeight b =
                monomialWeight d₁ + monomialWeight d₂ := by
              rw [← monomialWeight_add, hx, monomialWeight_add]
            have ha_eq : a = d₁ := by
              by_contra hna
              exact absurd hsum (Nat.ne_of_lt (Nat.add_lt_add_of_lt_of_le (hp.2 a hpz hna) hwb))
            have hb_eq : b = d₂ := by
              by_contra hnb
              exact absurd hsum (Nat.ne_of_lt (Nat.add_lt_add_of_le_of_lt hwa (hq.2 b hqz hnb)))
            exact hne (Prod.ext ha_eq hb_eq))
      (fun hmem ↦ absurd (Finset.mem_antidiagonal.mpr rfl) hmem)]
    rw [hp.1, hq.1, mul_one]
  · intro m hm hne
    rw [coeff_mul] at hm
    obtain ⟨⟨a, b⟩, hab, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [Finset.mem_antidiagonal] at hab
    have hpz : p.coeff a ≠ 0 := left_ne_zero_of_mul hnz
    have hqz : q.coeff b ≠ 0 := right_ne_zero_of_mul hnz
    rw [← hab, monomialWeight_add, monomialWeight_add]
    by_cases ha : a = d₁
    · have hb : b ≠ d₂ := fun hb' ↦ hne (by rw [← hab, ha, hb'])
      rw [ha]; exact Nat.add_lt_add_left (hq.2 b hqz hb) _
    · exact Nat.add_lt_add_of_lt_of_le (hp.2 a hpz ha) (hle_q b hqz)

private lemma isWeightedLead_ssytGenericProd {K : Type*} [CommRing K]
    {n : ℕ} (T : SSYT2 n) :
    IsWeightedLead (ssytGenericProd (K := K) T) (diagMonomial T) := by
  rw [ssytGenericProd_def, diagMonomial_def]
  have hind : ∀ s : Finset (Fin n),
      IsWeightedLead (∏ i ∈ s, genericMinor (K := K) (T.1 i))
        (∑ i ∈ s, diagExp (T.1 i)) := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simpa using isWeightedLead_one
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact isWeightedLead_mul (isWeightedLead_genericMinor (T.1 i)) ih
  simpa [diagExp] using hind Finset.univ

/-- Coefficient of `diagMonomial T` in `ssytGenericProd T` is `1`. -/
theorem coeff_diagMonomial_ssytGenericProd {K : Type*} [CommRing K] {n : ℕ} (T : SSYT2 n) :
    (ssytGenericProd (K := K) T).coeff (diagMonomial T) = 1 :=
  (isWeightedLead_ssytGenericProd T).1

/-- Every other monomial appearing in `ssytGenericProd T` has strictly smaller weight than
`diagMonomial T`. -/
theorem weight_lt_diagMonomial_of_mem_support {K : Type*} [CommRing K] {n : ℕ} (T : SSYT2 n)
    {m : (Fin 2 × Fin 5) →₀ ℕ} (hm : (ssytGenericProd (K := K) T).coeff m ≠ 0)
    (hne : m ≠ diagMonomial T) :
    monomialWeight m < monomialWeight (diagMonomial T) :=
  (isWeightedLead_ssytGenericProd T).2 m hm hne

/-- The standard minor products `ssytGenericProd T` (`T : SSYT2 n`) are `K`-linearly
independent in `MvPolynomial (Fin 2 × Fin 5) K` over any commutative ring `K`. -/
theorem linearIndependent_ssytGenericProd {K : Type*} [CommRing K] (n : ℕ) :
    LinearIndependent K (ssytGenericProd (K := K) (n := n)) := by
  nontriviality K
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  by_contra hne
  push Not at hne
  let S : Finset (SSYT2 n) := Finset.univ.filter (fun T ↦ c T ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨T, hT⟩ := hne
    exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩⟩
  obtain ⟨T₀, hT₀, hmax⟩ := Finset.exists_max_image S (fun T ↦ monomialWeight (diagMonomial T)) hS
  have hc₀ : c T₀ ≠ 0 := (Finset.mem_filter.mp hT₀).2
  have hcoeff :
      (∑ T : SSYT2 n, c T • ssytGenericProd (K := K) T).coeff (diagMonomial T₀) = 0 := by
    rw [hsum]; simp
  rw [coeff_sum] at hcoeff
  have hterm : ∀ T : SSYT2 n, T ≠ T₀ →
      (c T • ssytGenericProd (K := K) T).coeff (diagMonomial T₀) = 0 := fun T hTT₀ ↦ by
    rw [coeff_smul, smul_eq_mul]
    by_cases hcT : c T = 0
    · rw [hcT, zero_mul]
    · have hTS : T ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ T, hcT⟩
      have hwt := hmax T hTS
      have hdiag_ne : diagMonomial T₀ ≠ diagMonomial T :=
        fun heq ↦ hTT₀ (diagMonomial_injective n heq).symm
      have hcoeff0 : (ssytGenericProd (K := K) T).coeff (diagMonomial T₀) = 0 := by
        by_contra hnz
        exact not_lt_of_ge hwt (weight_lt_diagMonomial_of_mem_support T hnz hdiag_ne)
      rw [hcoeff0, mul_zero]
  rw [Finset.sum_eq_single T₀ (fun T _ hTT₀ ↦ hterm T hTT₀)
    (fun h ↦ absurd (Finset.mem_univ T₀) h)] at hcoeff
  rw [coeff_smul, smul_eq_mul, coeff_diagMonomial_ssytGenericProd, mul_one] at hcoeff
  exact hc₀ hcoeff

/-- Entries of the affine `[I₂ | Q]` matrix `[[1, 0, q₁, q₂, q₃], [0, 1, p₁, p₂, p₃]]` in
`MvPolynomial (Fin 6) K`, where `0..2` represent `q₁..q₃` and `3..5` represent `p₁..p₃`. -/
def affEntry {K : Type*} [CommRing K] (r : Fin 2) (c : Fin 5) : MvPolynomial (Fin 6) K :=
  match r, c with
  | 0, 0 => 1
  | 0, 1 => 0
  | 0, 2 => X 0
  | 0, 3 => X 1
  | 0, 4 => X 2
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, 2 => X 3
  | 1, 3 => X 4
  | 1, 4 => X 5

/-- The `2 × 2` minor of the affine `[I₂ | Q]` matrix indexed by `p : PluckerPair`. -/
def affineMinor {K : Type*} [CommRing K] (p : PluckerPair) : MvPolynomial (Fin 6) K :=
  affEntry 0 p.1.1 * affEntry 1 p.1.2 - affEntry 0 p.1.2 * affEntry 1 p.1.1

theorem affineMinor_def {K : Type*} [CommRing K] (p : PluckerPair) :
    affineMinor (K := K) p =
      affEntry 0 p.1.1 * affEntry 1 p.1.2 - affEntry 0 p.1.2 * affEntry 1 p.1.1 :=
  by rfl

/-- Explicit values of `affineMinor` on all `10` Plücker pairs in `[I₂ | Q]`. -/
theorem affineMinor_apply {K : Type*} [CommRing K] :
    (affineMinor (K := K) (⟨(0, 1), by decide⟩ : PluckerPair) = 1) ∧
      (affineMinor (K := K) (⟨(0, 2), by decide⟩ : PluckerPair) = X 3) ∧
      (affineMinor (K := K) (⟨(0, 3), by decide⟩ : PluckerPair) = X 4) ∧
      (affineMinor (K := K) (⟨(0, 4), by decide⟩ : PluckerPair) = X 5) ∧
      (affineMinor (K := K) (⟨(1, 2), by decide⟩ : PluckerPair) = -X 0) ∧
      (affineMinor (K := K) (⟨(1, 3), by decide⟩ : PluckerPair) = -X 1) ∧
      (affineMinor (K := K) (⟨(1, 4), by decide⟩ : PluckerPair) = -X 2) ∧
      (affineMinor (K := K) (⟨(2, 3), by decide⟩ : PluckerPair) = X 0 * X 4 - X 1 * X 3) ∧
      (affineMinor (K := K) (⟨(2, 4), by decide⟩ : PluckerPair) = X 0 * X 5 - X 2 * X 3) ∧
      (affineMinor (K := K) (⟨(3, 4), by decide⟩ : PluckerPair) = X 1 * X 5 - X 2 * X 4) := by
  dsimp only [affineMinor, affEntry, PluckerPair]; simp

/-- Product of affine `[I₂ | Q]` minors `∏ i, affineMinor (T.1 i)` associated with
`T : SSYT2 n`. -/
def ssytAffineProd {K : Type*} [CommRing K] {n : ℕ} (T : SSYT2 n) : MvPolynomial (Fin 6) K :=
  ∏ i : Fin n, affineMinor (T.1 i)

theorem ssytAffineProd_def {K : Type*} [CommRing K] {n : ℕ} (T : SSYT2 n) :
    ssytAffineProd (K := K) T = ∏ i : Fin n, affineMinor (T.1 i) :=
  by rfl

private def monDeg {σ : Type*} (m : σ →₀ ℕ) : ℕ :=
  m.sum (fun _ k ↦ k)

private lemma monDeg_add {σ : Type*} (m₁ m₂ : σ →₀ ℕ) :
    monDeg (m₁ + m₂) = monDeg m₁ + monDeg m₂ := by
  classical
  simp only [monDeg]
  exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma monDeg_le_totalDegree {σ K : Type*} [CommRing K] {p : MvPolynomial σ K}
    {m : σ →₀ ℕ} (hm : m ∈ p.support) : monDeg m ≤ p.totalDegree :=
  Finset.le_sup (f := fun s ↦ Finsupp.sum s fun _ e ↦ e) hm

private def liftTerm {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (d : ℕ) (z : A) (u : Fin 6 → A) (m : Fin 6 →₀ ℕ) (c : K) : A :=
  if monDeg m ≤ d then c • (z ^ (d - monDeg m) * ∏ i : Fin 6, u i ^ m i) else 0

private def liftHomog {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (d : ℕ) (z : A) (u : Fin 6 → A) (p : MvPolynomial (Fin 6) K) : A :=
  ∑ m ∈ p.support, liftTerm d z u m (p.coeff m)

private lemma liftHomog_eq_sum_of_subset {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (d : ℕ) (z : A) (u : Fin 6 → A) {p : MvPolynomial (Fin 6) K}
    {S : Finset (Fin 6 →₀ ℕ)} (hsub : p.support ⊆ S) :
    liftHomog d z u p = ∑ m ∈ S, liftTerm d z u m (p.coeff m) := by
  refine Finset.sum_subset hsub fun m _ hmem ↦ ?_
  rw [notMem_support_iff.mp hmem]; simp [liftTerm]

private lemma liftHomog_add {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (d : ℕ) (z : A) (u : Fin 6 → A) (p q : MvPolynomial (Fin 6) K) :
    liftHomog d z u (p + q) = liftHomog d z u p + liftHomog d z u q := by
  classical
  rw [liftHomog_eq_sum_of_subset d z u (support_add (p := p) (q := q)),
    liftHomog_eq_sum_of_subset d z u Finset.subset_union_left,
    liftHomog_eq_sum_of_subset d z u Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [liftTerm]
  rw [DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) m]
  split_ifs <;> simp [add_smul]

private lemma liftHomog_smul {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (d : ℕ) (z : A) (u : Fin 6 → A) (r : K) (p : MvPolynomial (Fin 6) K) :
    liftHomog d z u (r • p) = r • liftHomog d z u p := by
  rw [liftHomog_eq_sum_of_subset d z u (support_smul (a := r) (f := p)),
    liftHomog, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [liftTerm]
  rw [coeff_smul, smul_eq_mul]
  split_ifs <;> simp [smul_smul]

private lemma liftHomog_sum {K A ι : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (d : ℕ) (z : A) (u : Fin 6 → A) (s : Finset ι) (f : ι → MvPolynomial (Fin 6) K) :
    liftHomog d z u (∑ i ∈ s, f i) = ∑ i ∈ s, liftHomog d z u (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [liftHomog]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, liftHomog_add, ih]

private lemma liftHomog_sub {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (d : ℕ) (z : A) (u : Fin 6 → A) (p q : MvPolynomial (Fin 6) K) :
    liftHomog d z u (p - q) = liftHomog d z u p - liftHomog d z u q := by
  rw [sub_eq_add_neg, liftHomog_add, ← neg_one_smul K q, liftHomog_smul, neg_one_smul,
    ← sub_eq_add_neg]

private lemma liftHomog_zero {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (d : ℕ) (z : A) (u : Fin 6 → A) : liftHomog (K := K) d z u 0 = 0 := by
  simp [liftHomog]

private lemma liftHomog_monomial {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {d : ℕ} (z : A) (u : Fin 6 → A) {m : Fin 6 →₀ ℕ} (hm : monDeg m ≤ d) (c : K) :
    liftHomog d z u (monomial m c) =
      c • (z ^ (d - monDeg m) * ∏ i : Fin 6, u i ^ m i) := by
  classical
  rw [liftHomog_eq_sum_of_subset d z u support_monomial_subset, Finset.sum_singleton]
  simp [liftTerm, hm]

private lemma liftHomog_mul {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {d₁ d₂ : ℕ} (z : A) (u : Fin 6 → A) {p q : MvPolynomial (Fin 6) K}
    (hp : p.totalDegree ≤ d₁) (hq : q.totalDegree ≤ d₂) :
    liftHomog (d₁ + d₂) z u (p * q) = liftHomog d₁ z u p * liftHomog d₂ z u q := by
  classical
  conv_lhs => rw [as_sum p, as_sum q, Finset.sum_mul]
  rw [liftHomog_sum]
  conv_rhs => rw [as_sum p, as_sum q, liftHomog_sum, liftHomog_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mul_sum, liftHomog_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m' hm' ↦ ?_
  have hdm : monDeg m ≤ d₁ := (monDeg_le_totalDegree hm).trans hp
  have hdm' : monDeg m' ≤ d₂ := (monDeg_le_totalDegree hm').trans hq
  rw [monomial_mul_monomial, liftHomog_monomial _ _ (by rw [monDeg_add]; lia)]
  rw [liftHomog_monomial _ _ hdm, liftHomog_monomial _ _ hdm']
  have hpow : d₁ + d₂ - monDeg (m + m') = (d₁ - monDeg m) + (d₂ - monDeg m') := by
    rw [monDeg_add]; lia
  rw [hpow, pow_add]
  have hprod : (∏ i : Fin 6, u i ^ (m + m') i) =
      (∏ i : Fin 6, u i ^ m i) * (∏ i : Fin 6, u i ^ m' i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [pow_add]
  rw [hprod, smul_mul_smul_comm]
  congr 1; ring

private lemma totalDegree_affEntry_le {K : Type*} [CommRing K] (r : Fin 2) (c : Fin 5) :
    (affEntry (K := K) r c).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial K with _ | _
  · simp [Subsingleton.elim (affEntry (K := K) r c) 0]
  · fin_cases r <;> fin_cases c <;> simp [affEntry]

private lemma totalDegree_affineMinor_le {K : Type*} [CommRing K] (p : PluckerPair) :
    (affineMinor (K := K) p).totalDegree ≤ 2 := by
  rw [affineMinor_def]
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_affEntry_le _ _)
      (totalDegree_affEntry_le _ _))
  · exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_affEntry_le _ _)
      (totalDegree_affEntry_le _ _))

private def delta01 {K : Type*} [CommRing K] : MvPolynomial (Fin 2 × Fin 5) K :=
  X (0, 0) * X (1, 1) - X (0, 1) * X (1, 0)

private def adjVars {K : Type*} [CommRing K] : Fin 6 → MvPolynomial (Fin 2 × Fin 5) K
  | 0 => X (1, 1) * X (0, 2) - X (0, 1) * X (1, 2)
  | 1 => X (1, 1) * X (0, 3) - X (0, 1) * X (1, 3)
  | 2 => X (1, 1) * X (0, 4) - X (0, 1) * X (1, 4)
  | 3 => X (0, 0) * X (1, 2) - X (1, 0) * X (0, 2)
  | 4 => X (0, 0) * X (1, 3) - X (1, 0) * X (0, 3)
  | 5 => X (0, 0) * X (1, 4) - X (1, 0) * X (0, 4)

private def adjMatrixProd {K : Type*} [CommRing K] (r : Fin 2) (c : Fin 5) :
    MvPolynomial (Fin 2 × Fin 5) K :=
  if r.1 = 0 then X (1, 1) * X (0, c) - X (0, 1) * X (1, c)
  else X (0, 0) * X (1, c) - X (1, 0) * X (0, c)

private lemma liftHomog_one {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (z : A) (u : Fin 6 → A) : liftHomog (K := K) 1 z u 1 = z := by
  have h1 : (1 : MvPolynomial (Fin 6) K) = monomial 0 1 := rfl
  rw [h1, liftHomog_monomial _ _ (by simp [monDeg])]
  simp [monDeg]

private lemma liftHomog_X {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (z : A) (u : Fin 6 → A) (k : Fin 6) : liftHomog (K := K) 1 z u (X k) = u k := by
  have hX : (X k : MvPolynomial (Fin 6) K) = monomial (Finsupp.single k 1) 1 := rfl
  have hdeg : monDeg (Finsupp.single k 1) = 1 := by simp [monDeg]
  rw [hX, liftHomog_monomial _ _ (le_of_eq hdeg), hdeg]
  simp only [Nat.sub_self, pow_zero, one_mul, one_smul]
  rw [Finset.prod_eq_single k (fun i _ hi ↦ by simp [Finsupp.single_eq_of_ne hi])
    (fun h ↦ absurd (Finset.mem_univ k) h)]
  simp

private lemma liftHomog_affEntry {K : Type*} [CommRing K] (r : Fin 2) (c : Fin 5) :
    liftHomog (K := K) 1 (delta01 (K := K)) (adjVars (K := K)) (affEntry r c) =
      adjMatrixProd r c := by
  fin_cases r <;> fin_cases c <;>
    simp [affEntry, liftHomog_zero, liftHomog_one, liftHomog_X, adjVars,
      adjMatrixProd, delta01] <;>
    ring

private lemma liftHomog_affineMinor {K : Type*} [CommRing K] (p : PluckerPair) :
    liftHomog (K := K) 2 (delta01 (K := K)) (adjVars (K := K)) (affineMinor p) =
      delta01 * genericMinor p := by
  change liftHomog (K := K) (1 + 1) (delta01 (K := K)) (adjVars (K := K))
    (affEntry 0 p.1.1 * affEntry 1 p.1.2 - affEntry 0 p.1.2 * affEntry 1 p.1.1) = _
  rw [liftHomog_sub,
    liftHomog_mul _ _ (totalDegree_affEntry_le _ _) (totalDegree_affEntry_le _ _),
    liftHomog_mul _ _ (totalDegree_affEntry_le _ _) (totalDegree_affEntry_le _ _),
    liftHomog_affEntry, liftHomog_affEntry, liftHomog_affEntry, liftHomog_affEntry]
  simp [adjMatrixProd, delta01, genericMinor_def]; ring

private lemma liftHomog_ssytAffineProd {K : Type*} [CommRing K] {n : ℕ} (T : SSYT2 n) :
    liftHomog (K := K) (2 * n) (delta01 (K := K)) (adjVars (K := K)) (ssytAffineProd T) =
      delta01 ^ n * ssytGenericProd T := by
  rw [ssytAffineProd_def, ssytGenericProd_def]
  have hind : ∀ s : Finset (Fin n),
      (∏ i ∈ s, affineMinor (K := K) (T.1 i)).totalDegree ≤ 2 * s.card ∧
        liftHomog (K := K) (2 * s.card) (delta01 (K := K)) (adjVars (K := K))
          (∏ i ∈ s, affineMinor (T.1 i)) =
          delta01 ^ s.card * ∏ i ∈ s, genericMinor (T.1 i) := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, mul_zero, pow_zero, one_mul]
      refine ⟨by simp, ?_⟩
      have h1 : (1 : MvPolynomial (Fin 6) K) = monomial 0 1 := rfl
      rw [h1, liftHomog_monomial _ _ (by simp [monDeg])]
      simp [monDeg]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      have hdeg : (affineMinor (K := K) (T.1 i) * ∏ j ∈ s, affineMinor (T.1 j)).totalDegree ≤
          2 * (s.card + 1) := by
        refine (totalDegree_mul _ _).trans ?_
        have h1 := totalDegree_affineMinor_le (K := K) (T.1 i)
        have h2 := ih.1
        lia
      refine ⟨hdeg, ?_⟩
      rw [show 2 * (s.card + 1) = 2 + 2 * s.card by ring]
      rw [liftHomog_mul _ _ (totalDegree_affineMinor_le _) ih.1, liftHomog_affineMinor, ih.2]
      rw [pow_succ']; ring
  simpa [Fintype.card_fin] using (hind Finset.univ).2

private lemma delta01_ne_zero {K : Type*} [CommRing K] [Nontrivial K] :
    (delta01 : MvPolynomial (Fin 2 × Fin 5) K) ≠ 0 := by
  have hgm : (delta01 : MvPolynomial (Fin 2 × Fin 5) K) =
      genericMinor (⟨(0, 1), by decide⟩ : PluckerPair) := rfl
  intro h
  have hcoeff :=
    (isWeightedLead_genericMinor (K := K) (⟨(0, 1), by decide⟩ : PluckerPair)).1
  rw [← hgm, h] at hcoeff
  exact zero_ne_one hcoeff

/-- The affine `[I₂ | Q]` minor products `ssytAffineProd T` (`T : SSYT2 n`) are `K`-linearly
independent in `MvPolynomial (Fin 6) K` over any commutative integral domain `K`. -/
theorem linearIndependent_ssytAffineProd {K : Type*} [CommRing K] [IsDomain K] (n : ℕ) :
    LinearIndependent K (ssytAffineProd (K := K) (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  have hhom : liftHomog (K := K) (2 * n) (delta01 (K := K)) (adjVars (K := K))
      (∑ T : SSYT2 n, c T • ssytAffineProd T) = 0 := by
    rw [hsum, liftHomog_zero]
  rw [liftHomog_sum] at hhom
  have hrewrite :
      (∑ T : SSYT2 n, liftHomog (K := K) (2 * n) (delta01 (K := K)) (adjVars (K := K))
        (c T • ssytAffineProd T)) =
        delta01 ^ n * ∑ T : SSYT2 n, c T • ssytGenericProd (K := K) T := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [liftHomog_smul, liftHomog_ssytAffineProd, mul_smul_comm]
  rw [hrewrite] at hhom
  have hpow : (delta01 : MvPolynomial (Fin 2 × Fin 5) K) ^ n ≠ 0 :=
    pow_ne_zero n delta01_ne_zero
  have hgen : ∑ T : SSYT2 n, c T • ssytGenericProd (K := K) T = 0 :=
    (mul_eq_zero.mp hhom).resolve_left hpow
  exact (Fintype.linearIndependent_iff.mp (linearIndependent_ssytGenericProd n)) c hgen

end

end Papers.arxiv_1712_02117
