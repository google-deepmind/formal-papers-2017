module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rene Ndoundam, Stephane Gael R. Ekodeck, "A
   Novel Approach of Pseudorandomly sorted list-based Steganography", arXiv:1703.02451,
   https://arxiv.org/abs/1703.02451. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.GroupTheory.Perm.Fin

/-!
# Myrvold–Ruskey Permutation Unranking and Ranking (`arXiv:1703.02451`, Section 3)

This module formalizes the permutation unranking and ranking algorithms of Myrvold and Ruskey
(2001) presented in Section 3 (`main.tex`, lines 93–139), together
with their exact mutual invertibility and explicit bijection `Fin (n!) ≃ Equiv.Perm (Fin n)`.

## Main definitions

- `unrankLoop` / `unrankPerm`: exact transposition loop of `unrank(n, r, π)` (`main.tex:121-126`).
- `rankArrayLoop`: literal two-array `(π, π⁻¹)` implementation of `rank(n, π, π⁻¹)`
  (`main.tex:132-138`).
- `rankLoop` / `rankPerm`: permutation-group formulation of `rank(n, π, π⁻¹)`.
- `myrvoldRuskeyEquiv`: explicit bijection `Fin (Nat.factorial n) ≃ Equiv.Perm (Fin n)`.

## Main results

- `card_perm_fin`: `Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n` (`main.tex:95`).
- `rankArrayLoop_eq_rankLoop`: the literal two-array `(π, π⁻¹)` algorithm agrees identically with
  `rankLoop` whenever `inv = π⁻¹`.
- `rankPerm_lt_factorial`: `rankPerm n π < Nat.factorial n`.
- `rankPerm_unrankPerm` & `unrankPerm_rankPerm`: `rankPerm` and `unrankPerm` are mutual inverses
  between `{0, ..., n! - 1}` and `Equiv.Perm (Fin n)` (`main.tex:109, 118`).
-/

public section

namespace Papers.arxiv_1703_02451

/-- Section 3.1 (`main.tex:95`): the number of permutations of `n` elements is `n!`. -/
theorem card_perm_fin (n : ℕ) : Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
  rw [Fintype.card_perm, Fintype.card_fin]

/-- Recursive loop of Myrvold–Ruskey `unrank(k, r, π)` (`main.tex:121-126`): when `k > 0`, swaps
entries `π[k - 1]` and `π[r % k]` (right-multiplication by `Equiv.swap`) and recurses on
`(k - 1, r / k)`. -/
@[expose]
def unrankLoop (n : ℕ) : (k : ℕ) → k ≤ n → ℕ → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)
  | 0, _, _, π => π
  | k + 1, hk, r, π =>
    let iLast : Fin n := ⟨k, by omega⟩
    let iMod : Fin n := ⟨r % (k + 1), lt_of_lt_of_le (Nat.mod_lt r (Nat.succ_pos k)) hk⟩
    unrankLoop n k (Nat.le_of_succ_le hk) (r / (k + 1)) (π * Equiv.swap iLast iMod)

/-- Myrvold–Ruskey unranking function (`main.tex:119-126`): initializes `π` to the identity
permutation `1` and executes `unrankLoop n n (le_refl n) r 1`. -/
@[expose]
def unrankPerm (n r : ℕ) : Equiv.Perm (Fin n) :=
  unrankLoop n n (le_refl n) r 1

/-- Number of transpositions executed by `unrankLoop` for parameter `k` (linear in `k`). -/
@[expose]
def unrankSwapCount : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + unrankSwapCount k

/-- `unrankPerm n r` executes exactly `n` swaps (linear time in `n`, `main.tex:109`). -/
theorem unrankSwapCount_eq (n : ℕ) : unrankSwapCount n = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [unrankSwapCount, ih, Nat.add_comm]

/-- Literal two-array `(π, π⁻¹)` implementation of Myrvold–Ruskey `rank(k, π, π⁻¹)`
(`main.tex:132-138`): modifies both `π` and `inv` via the two swaps `swap(π[k-1], π[inv[k-1]])`
and `swap(inv[s], inv[k-1])`. -/
@[expose]
def rankArrayLoop (n : ℕ) : (k : ℕ) → k ≤ n → (Fin n → Fin n) → (Fin n → Fin n) → ℕ
  | 0, _, _, _ => 0
  | 1, _, _, _ => 0
  | k + 2, hk, π, inv =>
    let iLast : Fin n := ⟨k + 1, by omega⟩
    let s : Fin n := π iLast
    let π' : Fin n → Fin n := π ∘ Equiv.swap iLast (inv iLast)
    let inv' : Fin n → Fin n := inv ∘ Equiv.swap s iLast
    s.val + (k + 2) * rankArrayLoop n (k + 1) (Nat.le_of_succ_le hk) π' inv'

/-- Permutation-group formulation of Myrvold–Ruskey `rank(k, π, π⁻¹)` (`main.tex:132-138`). -/
@[expose]
def rankLoop (n : ℕ) : (k : ℕ) → k ≤ n → Equiv.Perm (Fin n) → ℕ
  | 0, _, _ => 0
  | k + 1, hk, π =>
    let iLast : Fin n := ⟨k, by omega⟩
    let s : Fin n := π iLast
    let π' : Equiv.Perm (Fin n) := π * Equiv.swap iLast (π⁻¹ iLast)
    s.val + (k + 1) * rankLoop n k (Nat.le_of_succ_le hk) π'

/-- Myrvold–Ruskey ranking function (`main.tex:128-138`): computes the rank in `{0, ..., n! - 1}`
of a permutation `π : Equiv.Perm (Fin n)`. -/
@[expose]
def rankPerm (n : ℕ) (π : Equiv.Perm (Fin n)) : ℕ :=
  rankLoop n n (le_refl n) π

/-- Key algebraic identity linking the two array swaps in `rank` (`main.tex:135-136`): swapping
`inv[s]` and `inv[k - 1]` updates `inv` to the exact inverse of `π * swap(k - 1, π⁻¹(k - 1))`. -/
theorem inv_mul_swap_inv_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (iLast : Fin n) :
    (π * Equiv.swap iLast (π⁻¹ iLast))⁻¹ = π⁻¹ * Equiv.swap (π iLast) iLast := by
  ext y
  simp only [mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply]
  by_cases h1 : y = π iLast
  · subst h1
    simp
  · by_cases h2 : y = iLast
    · subst h2
      simp
    · have h1' : π⁻¹ y ≠ iLast := by
        intro hEq
        apply h1
        have := congrArg π hEq
        simpa using this
      have h2' : π⁻¹ y ≠ π⁻¹ iLast := fun hEq ↦ h2 (π⁻¹.injective hEq)
      rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- A permutation fixing all indices `≥ k` maps indices `< k` to indices `< k`. -/
private theorem perm_apply_lt_of_fixes_ge {n k : ℕ} {π : Equiv.Perm (Fin n)}
    (hfix : ∀ x : Fin n, k ≤ x.val → π x = x) {i : Fin n} (hi : i.val < k) :
    (π i).val < k := by
  by_contra hge
  have hge' : k ≤ (π i).val := Nat.le_of_not_lt hge
  have hEq : π (π i) = π i := hfix (π i) hge'
  have hiEq : π i = i := π.injective hEq
  rw [hiEq] at hge'
  omega

/-- If `π` fixes all indices `≥ k + 1`, then `π * swap(k, π⁻¹ k)` fixes all indices `≥ k`. -/
private theorem rankStep_fixes_ge {n k : ℕ} (hk : k + 1 ≤ n) {π : Equiv.Perm (Fin n)}
    (hfix : ∀ x : Fin n, k + 1 ≤ x.val → π x = x) :
    ∀ x : Fin n, k ≤ x.val →
      (π * Equiv.swap (⟨k, by omega⟩ : Fin n) (π⁻¹ ⟨k, by omega⟩)) x = x := by
  intro x hx
  set iLast : Fin n := ⟨k, by omega⟩
  have hinv_fix : ∀ y : Fin n, k + 1 ≤ y.val → π⁻¹ y = y := fun y hy ↦ by
    apply π.injective
    simpa using (hfix y hy).symm
  have hinv_lt : (π⁻¹ iLast).val < k + 1 :=
    perm_apply_lt_of_fixes_ge hinv_fix (show iLast.val < k + 1 by simp [iLast])
  by_cases hxk : x = iLast
  · rw [hxk]
    simp [Equiv.Perm.mul_apply]
  · have hxgt : k + 1 ≤ x.val := by
      have hne : x.val ≠ k := fun h ↦ hxk (Fin.ext h)
      omega
    have hxne_inv : x ≠ π⁻¹ iLast := by
      intro hEq
      rw [hEq] at hxgt
      omega
    simp only [Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hxk hxne_inv]
    exact hfix x hxgt

/-- The literal two-array `(π, π⁻¹)` algorithm `rankArrayLoop` (`main.tex:132-138`) agrees
identically with `rankLoop` on every permutation fixing indices `≥ k`. -/
theorem rankArrayLoop_eq_rankLoop (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (π : Equiv.Perm (Fin n)),
      (∀ x : Fin n, k ≤ x.val → π x = x) →
      rankArrayLoop n k hk π ⇑(π⁻¹) = rankLoop n k hk π
  | 0, _, _, _ => rfl
  | 1, hk, π, hfix => by
    have h0 : (π ⟨0, by omega⟩).val < 1 :=
      perm_apply_lt_of_fixes_ge hfix (show (⟨0, by omega⟩ : Fin n).val < 1 by simp)
    have hz : (π ⟨0, by omega⟩).val = 0 := by omega
    simp [rankArrayLoop, rankLoop, hz]
  | k + 2, hk, π, hfix => by
    set iLast : Fin n := ⟨k + 1, by omega⟩
    set π' : Equiv.Perm (Fin n) := π * Equiv.swap iLast (π⁻¹ iLast)
    have hfix' : ∀ x : Fin n, k + 1 ≤ x.val → π' x = x :=
      rankStep_fixes_ge hk hfix
    have hfun : (⇑π ∘ Equiv.swap iLast (π⁻¹ iLast) : Fin n → Fin n) = (⇑π' : Fin n → Fin n) := rfl
    have hinv :
        (⇑(π⁻¹) ∘ Equiv.swap (π iLast) iLast : Fin n → Fin n) = (⇑(π'⁻¹) : Fin n → Fin n) := by
      rw [inv_mul_swap_inv_apply π iLast]
      rfl
    simp only [rankArrayLoop, rankLoop]
    change (π iLast).val + (k + 2) *
        rankArrayLoop n (k + 1) (Nat.le_of_succ_le hk)
          (⇑π ∘ Equiv.swap iLast (π⁻¹ iLast)) (⇑(π⁻¹) ∘ Equiv.swap (π iLast) iLast) =
      (π iLast).val + (k + 2) * rankLoop n (k + 1) (Nat.le_of_succ_le hk) π'
    rw [hfun, hinv, rankArrayLoop_eq_rankLoop n (k + 1) (Nat.le_of_succ_le hk) π' hfix']

/-- For `π : Equiv.Perm (Fin n)`, calling `rankArrayLoop n n (le_refl n) π ⇑(π⁻¹)` equals
`rankPerm n π`. -/
theorem rankArrayLoop_top_eq_rankPerm (n : ℕ) (π : Equiv.Perm (Fin n)) :
    rankArrayLoop n n (le_refl n) π ⇑(π⁻¹) = rankPerm n π :=
  rankArrayLoop_eq_rankLoop n n (le_refl n) π (fun x hx ↦ absurd hx (not_le_of_gt x.isLt))

private theorem unrankLoop_mul_left (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (r : ℕ) (π : Equiv.Perm (Fin n)),
      unrankLoop n k hk r π = π * unrankLoop n k hk r 1
  | 0, _, _, π => by simp [unrankLoop]
  | k + 1, hk, r, π => by
    simp only [unrankLoop, one_mul]
    rw [unrankLoop_mul_left n k (Nat.le_of_succ_le hk),
      unrankLoop_mul_left n k (Nat.le_of_succ_le hk) (r / (k + 1)) (Equiv.swap _ _),
      mul_assoc]

private theorem unrankLoop_fixes_ge (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (r : ℕ) (x : Fin n),
      k ≤ x.val → unrankLoop n k hk r 1 x = x
  | 0, _, _, x, _ => rfl
  | k + 1, hk, r, x, hx => by
    have hmul := unrankLoop_mul_left n k (Nat.le_of_succ_le hk) (r / (k + 1))
      (Equiv.swap (⟨k, by omega⟩ : Fin n)
        ⟨r % (k + 1), lt_of_lt_of_le (Nat.mod_lt r (Nat.succ_pos k)) hk⟩)
    simp only [unrankLoop, one_mul]
    rw [hmul, Equiv.Perm.mul_apply]
    have hrec := unrankLoop_fixes_ge n k (Nat.le_of_succ_le hk) (r / (k + 1)) x (by omega)
    rw [hrec]
    have hne1 : x ≠ ⟨k, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hmod : r % (k + 1) < k + 1 := Nat.mod_lt r (Nat.succ_pos k)
    have hne2 : x ≠ ⟨r % (k + 1), lt_of_lt_of_le hmod hk⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    exact Equiv.swap_apply_of_ne_of_ne hne1 hne2

private theorem rankLoop_lt_factorial (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (π : Equiv.Perm (Fin n)),
      (∀ x : Fin n, k ≤ x.val → π x = x) →
      rankLoop n k hk π < Nat.factorial k
  | 0, _, _, _ => by simp [rankLoop]
  | k + 1, hk, π, hfix => by
    simp only [rankLoop]
    set iLast : Fin n := ⟨k, by omega⟩
    set π' : Equiv.Perm (Fin n) := π * Equiv.swap iLast (π⁻¹ iLast)
    have hs : (π iLast).val < k + 1 :=
      perm_apply_lt_of_fixes_ge hfix (show iLast.val < k + 1 by simp [iLast])
    have hfix' : ∀ x : Fin n, k ≤ x.val → π' x = x := rankStep_fixes_ge hk hfix
    have hrec : rankLoop n k (Nat.le_of_succ_le hk) π' < Nat.factorial k :=
      rankLoop_lt_factorial n k (Nat.le_of_succ_le hk) π' hfix'
    rw [Nat.factorial_succ]
    have hmul : (k + 1) * (rankLoop n k (Nat.le_of_succ_le hk) π' + 1) ≤
        (k + 1) * Nat.factorial k :=
      Nat.mul_le_mul_left (k + 1) hrec
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

/-- Every permutation `π : Equiv.Perm (Fin n)` has rank strictly less than `n!`. -/
theorem rankPerm_lt_factorial (n : ℕ) (π : Equiv.Perm (Fin n)) :
    rankPerm n π < Nat.factorial n :=
  rankLoop_lt_factorial n n (le_refl n) π (fun x hx ↦ absurd hx (not_le_of_gt x.isLt))

private theorem swap_mul_cancel_step {n : ℕ} (iLast iMod : Fin n) (σ : Equiv.Perm (Fin n))
    (hσ : σ iLast = iLast) :
    (Equiv.swap iLast iMod * σ) *
      Equiv.swap iLast ((Equiv.swap iLast iMod * σ)⁻¹ iLast) = σ := by
  refine Equiv.ext fun x ↦ ?_
  have hinv : (Equiv.swap iLast iMod * σ)⁻¹ iLast = σ⁻¹ iMod := by
    simp [mul_inv_rev, Equiv.Perm.mul_apply]
  rw [hinv]
  simp only [Equiv.Perm.mul_apply]
  by_cases hx1 : x = iLast
  · subst hx1
    simp [hσ]
  · by_cases hx2 : x = σ⁻¹ iMod
    · subst hx2
      simp [hσ]
    · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      have h1 : σ x ≠ iLast := fun h ↦ hx1 (σ.injective (h.trans hσ.symm))
      have h2 : σ x ≠ iMod := fun h ↦ hx2 (by simp [← h])
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem rankLoop_unrankLoop (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (r : ℕ), r < Nat.factorial k →
      rankLoop n k hk (unrankLoop n k hk r 1) = r
  | 0, _, r, hr => by
    simp only [Nat.factorial_zero] at hr
    simp [rankLoop]
    omega
  | k + 1, hk, r, hr => by
    set iLast : Fin n := ⟨k, by omega⟩
    set iMod : Fin n := ⟨r % (k + 1), lt_of_lt_of_le (Nat.mod_lt r (Nat.succ_pos k)) hk⟩
    set σ : Equiv.Perm (Fin n) := unrankLoop n k (Nat.le_of_succ_le hk) (r / (k + 1)) 1
    have hunrank : unrankLoop n (k + 1) hk r 1 = Equiv.swap iLast iMod * σ := by
      simp only [unrankLoop, one_mul]
      exact unrankLoop_mul_left n k (Nat.le_of_succ_le hk) (r / (k + 1)) (Equiv.swap iLast iMod)
    have hσLast : σ iLast = iLast :=
      unrankLoop_fixes_ge n k (Nat.le_of_succ_le hk) (r / (k + 1)) iLast (le_refl k)
    have hs : (Equiv.swap iLast iMod * σ) iLast = iMod := by
      simp [Equiv.Perm.mul_apply, hσLast]
    have hdiv : r / (k + 1) < Nat.factorial k := by
      rw [Nat.factorial_succ] at hr
      exact Nat.div_lt_of_lt_mul hr
    have hstep := swap_mul_cancel_step iLast iMod σ hσLast
    rw [hunrank]
    simp only [rankLoop]
    change ((Equiv.swap iLast iMod * σ) iLast).val +
        (k + 1) * rankLoop n k (Nat.le_of_succ_le hk)
          ((Equiv.swap iLast iMod * σ) *
            Equiv.swap iLast ((Equiv.swap iLast iMod * σ)⁻¹ iLast)) = r
    rw [hs, hstep, rankLoop_unrankLoop n k (Nat.le_of_succ_le hk) (r / (k + 1)) hdiv]
    change r % (k + 1) + (k + 1) * (r / (k + 1)) = r
    rw [Nat.mod_add_div]

/-- `rankPerm n` is a left inverse to `unrankPerm n` on `{0, ..., n! - 1}` (`main.tex:109, 118`). -/
theorem rankPerm_unrankPerm (n r : ℕ) (hr : r < Nat.factorial n) :
    rankPerm n (unrankPerm n r) = r :=
  rankLoop_unrankLoop n n (le_refl n) r hr

private theorem swap_mul_rankStep {n : ℕ} (iLast : Fin n) (π : Equiv.Perm (Fin n)) :
    Equiv.swap iLast (π iLast) * (π * Equiv.swap iLast (π⁻¹ iLast)) = π := by
  refine Equiv.ext fun x ↦ ?_
  simp only [Equiv.Perm.mul_apply]
  by_cases hx1 : x = iLast
  · subst hx1
    simp
  · by_cases hx2 : x = π⁻¹ iLast
    · subst hx2
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      have h1 : π x ≠ iLast := fun h ↦ hx2 (by simp [← h])
      have h2 : π x ≠ π iLast := fun h ↦ hx1 (π.injective h)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem unrankLoop_rankLoop (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (π : Equiv.Perm (Fin n)),
      (∀ x : Fin n, k ≤ x.val → π x = x) →
      unrankLoop n k hk (rankLoop n k hk π) 1 = π
  | 0, _, π, hfix =>
    Equiv.ext fun x ↦ (hfix x (Nat.zero_le _)).symm
  | k + 1, hk, π, hfix => by
    set iLast : Fin n := ⟨k, by omega⟩
    set s : Fin n := π iLast
    set π' : Equiv.Perm (Fin n) := π * Equiv.swap iLast (π⁻¹ iLast)
    set q : ℕ := rankLoop n k (Nat.le_of_succ_le hk) π'
    have hs : s.val < k + 1 :=
      perm_apply_lt_of_fixes_ge hfix (show iLast.val < k + 1 by simp [iLast])
    have hfix' : ∀ x : Fin n, k ≤ x.val → π' x = x := rankStep_fixes_ge hk hfix
    have hmod : (s.val + (k + 1) * q) % (k + 1) = s.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
    have hdiv : (s.val + (k + 1) * q) / (k + 1) = q := by
      rw [Nat.add_mul_div_left _ _ (Nat.succ_pos k), Nat.div_eq_of_lt hs, Nat.zero_add]
    have hr : rankLoop n (k + 1) hk π = s.val + (k + 1) * q := rfl
    rw [hr]
    simp only [unrankLoop, one_mul]
    rw [unrankLoop_mul_left n k (Nat.le_of_succ_le hk)]
    have hiMod :
        (⟨(s.val + (k + 1) * q) % (k + 1),
          lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos k)) hk⟩ : Fin n) = s := by
      ext
      exact hmod
    rw [hiMod, hdiv, unrankLoop_rankLoop n k (Nat.le_of_succ_le hk) π' hfix']
    exact swap_mul_rankStep iLast π

/-- `unrankPerm n` is a left inverse to `rankPerm n` on all permutations `π : Equiv.Perm (Fin n)`
(`main.tex:109, 118`). -/
theorem unrankPerm_rankPerm (n : ℕ) (π : Equiv.Perm (Fin n)) :
    unrankPerm n (rankPerm n π) = π :=
  unrankLoop_rankLoop n n (le_refl n) π (fun x hx ↦ absurd hx (not_le_of_gt x.isLt))

/-- Explicit Myrvold–Ruskey bijection between `Fin (n!)` and `Equiv.Perm (Fin n)`
(`main.tex:109, 118`). -/
def myrvoldRuskeyEquiv (n : ℕ) : Fin (Nat.factorial n) ≃ Equiv.Perm (Fin n) where
  toFun r := unrankPerm n r.val
  invFun π := ⟨rankPerm n π, rankPerm_lt_factorial n π⟩
  left_inv r := Fin.ext (rankPerm_unrankPerm n r.val r.isLt)
  right_inv π := unrankPerm_rankPerm n π

/-- Evaluation of `myrvoldRuskeyEquiv` in the forward (unranking) direction. -/
@[simp]
theorem myrvoldRuskeyEquiv_apply (n : ℕ) (r : Fin (Nat.factorial n)) :
    myrvoldRuskeyEquiv n r = unrankPerm n r.val := by
  rfl

/-- Evaluation of `myrvoldRuskeyEquiv.symm` in the inverse (ranking) direction. -/
@[simp]
theorem myrvoldRuskeyEquiv_symm_apply (n : ℕ) (π : Equiv.Perm (Fin n)) :
    (myrvoldRuskeyEquiv n).symm π = ⟨rankPerm n π, rankPerm_lt_factorial n π⟩ := by
  rfl

/-- Unranking `r₁` and `r₂` below `n!` yields equal permutations iff `r₁ = r₂`. -/
theorem unrankPerm_inj {n r₁ r₂ : ℕ} (hr₁ : r₁ < Nat.factorial n) (hr₂ : r₂ < Nat.factorial n)
    (hEq : unrankPerm n r₁ = unrankPerm n r₂) : r₁ = r₂ := by
  have h := congrArg (rankPerm n) hEq
  rwa [rankPerm_unrankPerm n r₁ hr₁, rankPerm_unrankPerm n r₂ hr₂] at h

end Papers.arxiv_1703_02451
